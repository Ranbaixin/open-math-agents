#!/usr/bin/env bash
# From the root of a built Lake project, run lake env bash /path/to/verify.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
exec python3 -IBu - "$here" <<'PY'
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PACKAGE = Path(sys.argv[1])
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = ("Classification", "Estimates", "Bounds", "Growth")
FLAGS = ("-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def run(*args, script=None):
    result = subprocess.run(args, input=script, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.stdout:
        print(result.stdout.rstrip())
    result.check_returncode()
    return result.stdout.strip()


require("version 4.33.1," in run("lean", "--version"), "Expected Lean 4.33.1")
lib = Path(".lake/packages/mathlib")
if not (lib / "Mathlib.lean").is_file():
    lib = Path.cwd()
require((lib / "Mathlib.lean").is_file(), "Run from a Lake project with Mathlib installed")
require(run("git", "-C", lib, "rev-parse", "HEAD") == MATHLIB, "Wrong Mathlib revision")
names = []
with tempfile.TemporaryDirectory(prefix="mo139299-") as directory:
    os.chdir(directory)
    os.environ["LEAN_PATH"] = directory + os.pathsep + os.environ["LEAN_PATH"]
    for module in MODULES:
        f = Path(module + ".lean")
        f.write_bytes((PACKAGE / f).read_bytes())
        source = f.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide)\b", source),
                "Unexpected placeholder or axiom in " + module)
        names.extend("EqualMaximum." + n for n in re.findall(r"^theorem (\S+)", source, re.M))
        print("Compiling", module)
        run("lean", *FLAGS, "-o", module + ".olean", f)
        run("leanchecker", "--verbose", module)
    require(len(names) == len(set(names)) == 58, "Unexpected theorem inventory")
    checks = r"""import Growth
open Filter Real EqualMaximum
open scoped Topology

example (n m : ℕ) (x : Fin n → ℝ) : H x m =
    ∑ d ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag m, ∏ i, x i ^ d i := rfl
example (n m : ℕ) : Equal n m ↔
    ∃ t : ℝ, (∑ _i : Fin n, t ^ 2) = 1 ∧
      ∀ x : Fin n → ℝ, (∑ i, x i ^ 2) = 1 → H x m ≤ H (fun _ : Fin n => t) m := Iff.rfl
example (m : ℕ) : Equal 1 m := dimension_one m
example (k m : ℕ) (hk : 0 < k) :
    Equal (k + 1) m ↔ ∀ t ∈ tests (gap k m), 0 ≤ (gap k m).eval t := classification hk m
example (k m : ℕ) (hk : 0 < k) : Equal (k + 1) m ↔ m < firstLoss (k + 1) :=
  firstLoss_iff hk m
example : (∃! r : ℝ, 0 < r ∧ r < 1 / 2 ∧ exp (2 * (r - 1)) = r) ∧
    ∀ r : ℝ, (0 < r ∧ r < 1 / 2 ∧ exp (2 * (r - 1)) = r) →
    Tendsto (fun n : ℕ => (firstLoss n : ℝ) / √(n : ℝ)) atTop
      (𝓝 (1 / √(r * (1 - r)))) := sharp_constant
"""
    for name in names:
        checks += "#check " + name + "\n#print axioms " + name + "\n"
    report = run("lean", *FLAGS, "--stdin", script=checks)
    deps = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    free = re.findall(r"'([^']+)' does not depend on any axioms", report)
    require(sorted(free + [n for n, _ in deps]) == sorted(names), "Incomplete axiom audit")
    for name, axioms in deps:
        require(set(map(str.strip, axioms.split(","))) <= ALLOWED, "Unexpected axiom for " + name)
    print("Lean passed: four kernel replays, proposition checks and 58 axiom reports.")
    results = json.loads(run(sys.executable, "-IB", PACKAGE / "exact.py"))
    require(results["cutoffs"]["100"] == 26, "Unexpected degree in dimension 100")
    require(results["enclosure"]["C"] == ["2.485267512660", "2.485267512661"],
            "Unexpected enclosure for C")
    print("Exact arithmetic passed. The real-order extension in gamma.md is a paper proof.")
PY
