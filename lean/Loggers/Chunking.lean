import Loggers.Value

namespace Loggers.Chunking

/-- A scalar-aligned slice of a payload. Indices start at zero and the byte
count describes the original UTF-8 string, before any envelope or escaping. -/
structure Part where
  payloadId : String
  payloadKind : String
  partIndex : Nat
  partCount : Nat
  payloadBytes : Nat
  data : String
deriving Repr, BEq

instance : ToLogValue Part where
  toLogValue part := .obj #[
    ("payload_id", .str part.payloadId),
    ("payload_kind", .str part.payloadKind),
    ("part_index", .nat part.partIndex),
    ("part_count", .nat part.partCount),
    ("payload_bytes", .nat part.payloadBytes),
    ("data", .str part.data)
  ]

private def collect (data : String) (maxChunkBytes : Nat) (start : data.Pos)
    (parts : Array String) : Option (Array String) :=
  if start.remainingBytes ≤ maxChunkBytes then
    some (parts.push (String.extract start data.endPos))
  else
    -- The cutoff is inside the string. Rounding down skips at most three bytes.
    let stop := data.posLE ⟨start.offset.byteIdx + maxChunkBytes⟩
    if start < stop then
      collect data maxChunkBytes stop (parts.push (String.extract start stop))
    else
      none
termination_by start

/-- Split a payload into the longest successive UTF-8 prefixes fitting the byte
limit. A fitting payload (including empty input) gets one part. A zero limit or
a scalar wider than the limit fails the whole split. -/
def split? (payloadId payloadKind data : String) (maxChunkBytes : Nat := 512 * 1024) :
    Option (Array Part) := do
  guard (maxChunkBytes > 0)
  let payloadBytes := data.utf8ByteSize
  let parts ←
    if payloadBytes ≤ maxChunkBytes then some #[data]
    else collect data maxChunkBytes data.startPos #[]
  let partCount := parts.size
  return parts.mapIdx fun partIndex chunk =>
    { payloadId, payloadKind, partIndex, partCount, payloadBytes, data := chunk }

-- The accumulated strings cover the input exactly up to the next scalar boundary.
private def Covers (s : String) (n : Nat) (stop : s.Pos) (xs : Array String) : Prop :=
  String.join xs.toList = String.extract s.startPos stop ∧ ∀ x ∈ xs, x.utf8ByteSize ≤ n

private theorem Covers.push {s : String} {n : Nat} {a b : s.Pos} {xs : Array String}
    (h : Covers s n a xs) (hab : a ≤ b) (bound : b.offset.byteIdx ≤ a.offset.byteIdx + n) :
    Covers s n b (xs.push (String.extract a b)) := by
  constructor
  · simp only [Array.toList_push, String.join_append, h.1, String.join_cons,
      String.join_nil, String.append_empty]
    apply String.toByteArray_inj.mp
    simp only [String.toByteArray_append, String.toByteArray_extract]
    exact (ByteArray.extract_eq_extract_append_extract a.offset.byteIdx (by simp) hab).symm
  · intro x hx
    rcases Array.mem_push.mp hx with hx | rfl
    · exact h.2 x hx
    · rw [← String.size_toByteArray, String.toByteArray_extract, ByteArray.size_extract]
      omega

private theorem collect_covers {s : String} {n : Nat} {a : s.Pos} {xs ys : Array String}
    (h : Covers s n a xs) (he : collect s n a xs = some ys) : Covers s n s.endPos ys := by
  induction a, xs using collect.induct s n with
  | case1 a xs done =>
    rw [collect, ite_eq_left done] at he
    cases he
    apply h.push a.le_endPos
    simp only [String.Pos.remainingBytes_eq, String.offset_endPos, String.byteIdx_rawEndPos] at *
    omega
  | case2 a xs more stop lt ih =>
    rw [collect, ite_eq_right more, ite_eq_left lt] at he
    exact ih (h.push (Std.le_of_lt lt) (String.Pos.Raw.le_iff.mp String.offset_posLE_le)) he
  | case3 a xs more stop stuck =>
    rw [collect, ite_eq_right more, ite_eq_right stuck] at he
    contradiction

/-- A successful split reconstructs the original string and bounds every part in bytes. -/
theorem split?_spec {id kind data : String} {limit : Nat} {parts : Array Part}
    (h : split? id kind data limit = some parts) :
    String.join (parts.toList.map Part.data) = data ∧
      ∀ p ∈ parts, p.data.utf8ByteSize ≤ limit := by
  simp only [split?, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · rename_i fits
    cases h
    simp [fits]
  · obtain ⟨xs, hs, h⟩ := Option.bind_eq_some_iff.mp h
    have initial : Covers data limit data.startPos #[] := by
      simp [Covers, ← String.toByteArray_inj]
    obtain ⟨lossless, bounded⟩ := collect_covers initial hs
    cases h
    constructor
    · have erase (f : Nat → String → Part) (hf : ∀ i x, (f i x).data = x) :
          (xs.mapIdx f).map Part.data = xs := by
        apply Array.ext <;> simp [hf]
      rw [← Array.toList_map, erase _ (by intros; rfl), lossless]
      simp [← String.toByteArray_inj, ← String.size_toByteArray]
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp hp
      exact bounded xs[i] (by simp)

private theorem collect_isSome {s : String} {n : Nat} (hn : 4 ≤ n) (a : s.Pos)
    (xs : Array String) : (collect s n a xs).isSome := by
  induction a, xs using collect.induct s n with
  | case1 a xs done =>
    rw [collect, ite_eq_left done]
    rfl
  | case2 a xs more stop lt ih =>
    rwa [collect, ite_eq_right more, ite_eq_left lt]
  | case3 a xs more stop stuck =>
    have ha : a ≠ s.endPos := by
      rintro rfl
      simp [String.Pos.remainingBytes_eq] at more
    exfalso
    apply stuck
    apply Std.lt_of_lt_of_le (a.lt_next (h := ha))
    rw [String.le_posLE_iff, String.Pos.Raw.le_iff, String.Pos.byteIdx_offset_next]
    exact Nat.add_le_add_left (Nat.le_trans (a.get ha).utf8Size_le_four hn) _

/-- Four bytes suffice for every Unicode scalar, so splitting cannot fail at this limit or above. -/
theorem split?_isSome {id kind data : String} {limit : Nat} (h : 4 ≤ limit) :
    (split? id kind data limit).isSome := by
  have positive : limit > 0 := by omega
  simp only [split?, guard, ite_eq_left positive, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  split
  · rfl
  · obtain ⟨parts, hp⟩ := Option.isSome_iff_exists.mp (collect_isSome h data.startPos #[])
    rw [hp]
    rfl

end Loggers.Chunking
