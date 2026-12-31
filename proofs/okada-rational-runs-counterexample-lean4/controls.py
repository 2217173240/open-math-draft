"""Integrity and dependency checks for the monolithic Lean replay.

This program reads proof text and Lean's own reports. It computes no
mathematical data and supplies no values to Lean.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys


ORIGINAL_BYTES = 77961
ORIGINAL_SHA = "304419ad433b8e105e9a37bd758e47d458b48ac59ff9892e0a2920f9f3e0150b"
ORIGINAL_LOG_SHA = "c1ccb9b92677eef5208931e5ed4af2542b7a17618d5def6d771508e59b1ddba7"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|opaque|partial|extern|"
    r"implemented_by|ofReduceBool|ofReduceNat|trustCompiler|elab|macro|run_tac|"
    r"initialize|add_decl|set_option\s+(?:linter|warningAsError))\b|"
    r"#(?:eval|reduce|check|exit|guard_msgs|run_cmd)\b"
)
DECL = re.compile(
    r"^(?:@\[simp\] )?(theorem|def|noncomputable def|structure|inductive|instance) (\w+)\b",
    re.M,
)
PRINT = re.compile(r"^#print axioms Okada\.(\w+)$", re.M)
REPORT = re.compile(
    r"'Okada\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])"
)
KEY = set("""
    height_prefix balance_prefix assigned_exists assigned_unique assigned_east
    slot_hit slot_injective fiber_full_iff spanning_iff_return return_node
    node_balances_iff_paid source_trace_iff top_owner east_transition north_transition
    run_represents encode_decode decode_encode chronological final_iff_source
    sourceOK_iff source_empty chronological_iff sourceCount_eq ctdColCount_eq
    runPower_lookup period_direction_eq ratCtdColCount_eq source_first_34
    sourceMinor_eq source_shifted_negative source_counterexample okada_conjecture_false
""".split())


def require(ok, issue):
    if not ok:
        raise ValueError(issue)


def inspect_source(raw):
    base, extra = raw[:ORIGINAL_BYTES], raw[ORIGINAL_BYTES:]
    require(sha256(base).hexdigest() == ORIGINAL_SHA, "Original prefix changed")
    require(base.count(b"\n") == 1284, "Unexpected prefix length")
    old, new = base.decode(), extra.decode()
    require(not FORBIDDEN.search(old + new), "Disallowed construct")
    require(not re.search(r"^\s*(?:import|set_option|attribute|variable\s*\[)", new, re.M),
            "Unexpected import, option, attribute or instance variable")
    original = [name for kind, name in DECL.findall(old) if kind == "theorem"]
    added = DECL.findall(new)
    require(len(original) == 65 and PRINT.findall(old) == original, "Original coverage changed")
    require(len(added) == 88 and sum(k == "theorem" for k, _ in added) == 50,
            "Repair declaration count changed")
    names = [name for _, name in added]
    require(KEY <= set(names), "Missing correspondence results")
    require(PRINT.findall(new) == names, "Incomplete or reordered repair print requests")
    expected = original + names
    require(len(expected) == len(set(expected)), "Duplicate report request")
    return expected


def inspect_log(raw, expected):
    lines = raw.splitlines(keepends=True)
    require(len(lines) == len(expected), "Extra or missing Lean output")
    require(sha256(b"".join(lines[:65])).hexdigest() == ORIGINAL_LOG_SHA,
            "The original 65 reports differ from the closed replay")
    tally = Counter()
    for i, (name, line) in enumerate(zip(expected, lines), 1):
        require(line.endswith(b"\n"), f"Unterminated line {i}")
        result = REPORT.fullmatch(line[:-1].decode())
        require(result and result[1] == name, f"Unexpected output at report {i} for {name}")
        deps = result[2].split(", ") if result[2] else []
        require(set(deps) <= ALLOWED and len(deps) == len(set(deps)),
                f"Forbidden or duplicated dependency at {name}")
        tally[tuple(sorted(deps))] += 1
    return tally


def negative_controls(source, log, expected):
    # Mutations are in memory only. Never edit the input file or the recorded replay.
    for problem, raw in [
        ("prefix change", b"!" + source[1:]),
        ("forbidden token", source + b"\naxiom untrusted : False\n"),
        ("extra import", source + b"\nimport Altered\n"),
        ("missing print", source.replace(b"#print axioms Okada.sourceOK_iff\n", b"")),
    ]:
        try:
            inspect_source(raw)
        except ValueError:
            continue
        raise ValueError("Failed source control for " + problem)
    lines = log.splitlines(keepends=True)
    bad = lines[-1].replace(b"propext", b"unauthorized")
    for problem, last in [
        ("omission", []),
        ("duplication", [lines[-2]]),
        ("diagnostic", [b"warning: unexpected output\n"]),
        ("dependency", [bad]),
        ("extra output", [lines[-1], lines[-1]]),
    ]:
        try:
            inspect_log(b"".join(lines[:-1] + last), expected)
        except ValueError:
            continue
        raise ValueError("Failed transcript control for " + problem)


def main():
    source = Path(__file__).with_name("Solution_Full.lean").read_bytes()
    expected = inspect_source(source)
    digest = sha256(source).hexdigest()
    if len(sys.argv) == 1:
        print(digest)
        return
    require(len(sys.argv) == 3 and sys.argv[2] == digest, "Source changed during replay")
    log = Path(sys.argv[1]).read_bytes()
    tally = inspect_log(log, expected)
    negative_controls(source, log, expected)
    print("Original prefix and all 65 original reports match their pinned SHA-256 digests.")
    print("Checked 115 theorems (65 original and 50 new) and 38 other new declarations.")
    print(f"Matched {len(expected)} ordered reports, zero diagnostics and no extra dependencies.")
    for deps, count in sorted(tally.items()):
        print(f"  {count:3d}  {', '.join(deps) or 'no axioms'}")
    print("Rejected all 4 source mutations and 5 transcript mutations in memory.")
    print("Lean log SHA-256", sha256(log).hexdigest())


if __name__ == "__main__":
    main()
