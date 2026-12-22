import Errata.Assertions
import Errata.Runner
import Lean.Data.Json.Parser
import Loggers.Core
import Loggers.Format

open Loggers Errata

private def checkSplit (data : String) (limit : Nat) : TestM (Array String) := do
  let parts ← assertSome (Chunking.split? "p-1" "text" data limit)
  assertTrue (!parts.isEmpty)
  for (part, i) in parts.zipIdx do
    assertBEq "p-1" part.payloadId
    assertBEq "text" part.payloadKind
    assertBEq i part.partIndex
    assertBEq parts.size part.partCount
    assertBEq data.toUTF8.size part.payloadBytes
    assertTrue (part.data.toUTF8.size ≤ limit) "oversized part"
    assertTrue (data.isEmpty || !part.data.isEmpty) "spurious empty part"
    if let some next := parts[i + 1]? then
      let first ← assertSome next.data.startPos.get?
      assertTrue (part.data.utf8ByteSize + first.utf8Size > limit) "non-maximal part"
  let strings := parts.map (·.data)
  assertTrue ((String.join strings.toList).toUTF8 == data.toUTF8) "payload bytes changed"
  return strings

private def ascii (n : Nat) := String.ofList (List.replicate n 'x')

private def testLimits : Errata.Test := do
  assertBEq #[""] (← checkSplit "" 1)
  assertBEq #["abc"] (← checkSplit "abc" 3)
  assertBEq #["a", "b", "c"] (← checkSplit "abc" 1)
  assertBEq #["abc", "def", "g"] (← checkSplit "abcdefg" 3)
  assertNone (Chunking.split? "p" "text" "" 0)
  assertNone (Chunking.split? "p" "text" "x" 0)
  for s in ["é", "猫", "😀"] do
    for limit in [1:s.utf8ByteSize] do
      assertNone (Chunking.split? "p" "text" s limit)
      assertNone (Chunking.split? "p" "text" ("abcd" ++ s) limit)
    assertBEq #[s, s] (← checkSplit (s ++ s) s.utf8ByteSize)

private def testBoundaries : Errata.Test := do
  for scalar in ["é", "界", "🦊"] do
    let exact := ascii (8 - scalar.utf8ByteSize) ++ scalar
    assertBEq #[exact, "z"] (← checkSplit (exact ++ "z") 8)
    for offset in [:scalar.utf8ByteSize] do
      let leading := ascii (8 - offset)
      assertBEq #[leading, scalar ++ "z"] (← checkSplit (leading ++ scalar ++ "z") 8)
  let mixed := "abé界🦊c\n漢字λ😄\u0000e\u0301\r\n\"\\"
  for limit in [4:mixed.utf8ByteSize + 2] do
    discard (checkSplit mixed limit)
  let many := String.join (List.replicate 4096 "λ猫😀")
  assertBEq (3 * 4096) (← checkSplit many 4).size

private def testMetadata : Errata.Test := do
  let parts ← assertSome (Chunking.split? "p-2" "content" "a猫😀" 4)
  let #[first, last] := parts | fail "expected two parts"
  assertBEq
    (r#"{"payload_id":"p-2","payload_kind":"content","part_index":0,"part_count":2,"# ++
     r#""payload_bytes":8,"data":"a猫"}"#)
    (Format.renderLogValueJson (toLogValue first))
  assertBEq
    (r#"{"payload_id":"p-2","payload_kind":"content","part_index":1,"part_count":2,"# ++
     r#""payload_bytes":8,"data":"😀"}"#)
    (Format.renderLogValueJson (toLogValue last))

private def testEncodedBody : Errata.Test := do
  let body := Format.renderLogValueJson (.obj #[("text", .str "é猫😀\n\u0000\"\\")])
  let parts ← assertSome (Chunking.split? "p-3" "json" body 5)
  let mut restored := ""
  for part in parts do
    let encoded := Format.renderLogValueJson (toLogValue part)
    let .ok envelope := Lean.Json.parse encoded | fail "invalid part envelope"
    let .ok (.str chunk) := envelope.getObjVal? "data" | fail "missing part data"
    restored := restored ++ chunk
  assertBEq body restored

private def testDefault : Errata.Test := do
  let limit := 512 * 1024
  let leading := ascii (limit - 1)
  let fitting ← assertSome (Chunking.split? "p" "text" (leading ++ "x"))
  assertBEq 1 fitting.size
  let data := leading ++ "😀" ++ leading ++ "é"
  let parts ← assertSome (Chunking.split? "p" "text" data)
  assertBEq 3 parts.size
  assertBEq #[limit - 1, limit, 5] (parts.map (·.data.utf8ByteSize))
  assertTrue ((String.join (parts.toList.map (·.data))).toUTF8 == data.toUTF8)

def main (args : List String) : IO UInt32 :=
  Errata.runMain { run := "bazel test //lean/Test:chunking_test", runner := "chunking_test" }
    #[.of "lean-logger" "ChunkingTest" "limits" here% testLimits,
      .of "lean-logger" "ChunkingTest" "boundaries" here% testBoundaries,
      .of "lean-logger" "ChunkingTest" "metadata" here% testMetadata,
      .of "lean-logger" "ChunkingTest" "encodedBody" here% testEncodedBody,
      .of "lean-logger" "ChunkingTest" "default" here% testDefault] args
