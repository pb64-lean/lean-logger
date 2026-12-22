"""Shared, development-only Errata runner for the two Bazel test suites."""

load("@bazel_tools//tools/build_defs/repo:http.bzl", "http_archive")

def _test_deps(ctx):
    http_archive(
        name = "errata_cli",
        integrity = "sha256-pAmWpkgFgmjgxQtWJyljJBTUdCuDBgplfFIPRHXRLgE=",
        strip_prefix = "lean4-cli-c24fe6078c630e89b489bffe59b3e20ac30d12c8",
        urls = ["https://github.com/leanprover/lean4-cli/archive/c24fe6078c630e89b489bffe59b3e20ac30d12c8.tar.gz"],
        build_file_content = """
load("@rules_lean//lean:defs.bzl", "lean_library")

lean_library(
    name = "cli",
    testonly = True,
    srcs = ["Cli.lean", "Cli/Basic.lean", "Cli/Extensions.lean"],
    visibility = ["//visibility:public"],
)
""",
    )
    http_archive(
        name = "errata",
        integrity = "sha256-xVVOEhenBvOS234q8UodJ61sZJzzt5u7oZCKdtJMY8k=",
        strip_prefix = "verso-304b8561790c50222551c937ce02928df0d5b445/src/errata",
        urls = ["https://github.com/leanprover/verso/archive/304b8561790c50222551c937ce02928df0d5b445.tar.gz"],
        build_file_content = """
load("@rules_lean//lean:defs.bzl", "lean_library")

lean_library(
    name = "errata",
    testonly = True,
    srcs = [
        "Errata/Assertions.lean",
        "Errata/Context.lean",
        "Errata/FS.lean",
        "Errata/Here.lean",
        "Errata/IsTest.lean",
        "Errata/Report.lean",
        "Errata/Result.lean",
        "Errata/Runner.lean",
        "Errata/TestM.lean",
    ],
    visibility = ["//visibility:public"],
    deps = ["@errata_cli//:cli"],
)
""",
    )
    return ctx.extension_metadata(reproducible = True)

test_deps = module_extension(implementation = _test_deps)
