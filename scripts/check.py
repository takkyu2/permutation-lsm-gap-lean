"""Offline integrity, manifest, metadata, and exact rational checks (no Lean invocation)."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
AX = ["propext", "Classical.choice", "Quot.sound"]
APACHE_SHA = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
MAX_SOURCE_BYTES = 524_288_000
MAX_CHALLENGE_LINES = 1000
MAX_CHALLENGE_BYTES = 102_400


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def sha(p: Path) -> str:
    return sha256(p.read_bytes()).hexdigest()


def main() -> None:
    cfg = json.loads((ROOT / "comparator.json").read_text(encoding="utf-8"))
    meta = json.loads((ROOT / "formalization.yaml").read_text(encoding="utf-8"))
    names = cfg["theorem_names"]

    require(
        cfg
        == {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": meta["alignment"]["targets"],
            "permitted_axioms": AX,
        },
        "comparator.json differs from contract",
    )
    require("external_kernels" not in cfg, "external_kernels must not be in comparator.json")
    require(len(names) == len(set(names)) == 59, "expected 59 unique target names")

    st = meta["status"]
    require(st["sorry_count"] == 0 and st["sorry_in_definitions"] == 0, "status sorry count")
    require(st["axioms"] == AX, "status axioms")
    require([r["declaration"] for r in st["main_results"]] == names, "main_results order")
    require(
        all(
            r["file"] == "Solution.lean"
            and r["sorry_count"] == 0
            and r["comparator_config"] == "comparator.json"
            and set(r["axioms"]) <= set(AX)
            for r in st["main_results"]
        ),
        "main_results metadata",
    )

    require(sha(ROOT / "LICENSE") == APACHE_SHA, "LICENSE SHA-256 mismatch")

    lean_non_problem = sorted((ROOT / "Perm").glob("*.lean")) + [
        ROOT / "Solution.lean",
        ROOT / "Axioms.lean",
    ]
    registry = {str(p.relative_to(ROOT).with_suffix("")).replace("/", "."): p for p in lean_non_problem}
    reachable: set[str] = set()
    pending = ["Axioms"]
    while pending:
        mod = pending.pop()
        if mod in reachable or mod == "Mathlib":
            continue
        require(mod in registry, f"unexpected import {mod}")
        reachable.add(mod)
        text = registry[mod].read_text(encoding="utf-8")
        require(text.startswith("module\n") or text.startswith("module\r\n"), f"{mod} missing module header")
        require(
            not re.search(r"\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|extern|implemented_by)\b", text),
            f"forbidden token in {mod}",
        )
        pending.extend(re.findall(r"^(?:public )?import (\S+)", text, re.M))
    require(reachable == set(registry), f"unreachable modules: {sorted(set(registry) - reachable)}")

    ch_path = ROOT / "Challenge.lean"
    ch_text = ch_path.read_text(encoding="utf-8")
    ch_lines = len(ch_text.splitlines())
    ch_bytes = ch_path.stat().st_size
    require(ch_text.startswith("module\n"), "Challenge.lean missing module header")
    require(ch_lines <= MAX_CHALLENGE_LINES and ch_bytes <= MAX_CHALLENGE_BYTES, "Challenge.lean limits")
    require(
        ch_text.count("sorry") == ch_text.count(":= by sorry") == len(names)
        and "native_decide" not in ch_text,
        "Challenge.lean sorry slots",
    )
    queries = re.findall(r"^#print axioms (\S+)$", (ROOT / "Axioms.lean").read_text(encoding="utf-8"), re.M)
    require(queries == names, "Axioms.lean queries mismatch")

    tracked = lean_non_problem + [
        ROOT / f
        for f in ("Challenge.lean", "lean-toolchain", "lake-manifest.json", "lakefile.toml", "comparator.json", "LICENSE")
    ]
    expected_sources = [
        f"{len(reachable)} non-problem Lean modules, no proof holes or new axioms",
        f"{len(NAMES) if (NAMES := names) else 0} independent problem slots",
    ] + [f"{sha(p)}  {p.relative_to(ROOT)}" for p in sorted(tracked, key=lambda p: str(p.relative_to(ROOT)))]
    actual_sources = (ROOT / "checks/sources.txt").read_text(encoding="utf-8").splitlines()
    require(expected_sources == actual_sources, "checks/sources.txt mismatch")

    finite_out = subprocess.check_output(
        [sys.executable, "-B", str(ROOT / "scripts/finite.py")], text=True
    )
    require(finite_out == (ROOT / "checks/finite.txt").read_text(encoding="utf-8"), "checks/finite.txt mismatch")

    total_bytes = 0
    file_count = 0
    for p in sorted(ROOT.rglob("*")):
        rel = p.relative_to(ROOT)
        if any(part in {".git", ".lake", "__pycache__"} for part in rel.parts):
            continue
        if p.is_file():
            require(not p.is_symlink(), f"symlink not allowed: {rel}")
            total_bytes += p.stat().st_size
            file_count += 1
    require(total_bytes <= MAX_SOURCE_BYTES, "repository exceeds 500 MiB")

    # Verify zero Japanese or unsupported MathJax macros in markdown / YAML / Lean comments
    for p in [ROOT / "README.md", ROOT / "docs/Proof.md", ROOT / "docs/Verification.md", ROOT / "formalization.yaml"]:
        txt = p.read_text(encoding="utf-8")
        require(not re.search(r"[\u3000-\u9fff\uff00-\uffef]", txt), f"CJK character in {p.relative_to(ROOT)}")
        for bad in (r"\sb", r"\sp", r"\operatorname"):
            require(bad not in txt, f"unsupported MathJax macro {bad} in {p.relative_to(ROOT)}")

    print(
        f"PASS offline check: {len(names)} targets, {len(reachable) + 1} Lean modules "
        f"(Challenge.lean {ch_lines} lines / {ch_bytes} bytes), {file_count} files, {total_bytes} bytes."
    )


if __name__ == "__main__":
    main()
