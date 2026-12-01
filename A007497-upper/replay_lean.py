"""Generate the orbit certificates and check the A007497 bound in Lean 4.33.1."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

SOURCE = Path(__file__).resolve().parent
STATEMENT_HASH = "dfff49e24be00140ad37a3968ecb301e2e63fcb9d9f4bfe417d06f97a7b7371d"
STATEMENT = "OMAStatements/S_oeis_a007497"
INTERFACE_HASH = "f9819b17f38f5de9e5b2c8e2768f9f8bdb0547ccfe57b06281aab4f3a8b0ab10"


def factor_list(factors):
    return "[" + ", ".join(f"⟨{p}, {e}, prime{p}⟩" for p, e in factors) + "]"


def write_module(directory, name, lines):
    path = directory / (name + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def prime_modules(directory, basis):
    rows = [json.loads(line) for line in (SOURCE / "primality.jsonl").read_text().splitlines()]
    small = sorted({p for p in basis if p < 10000} |
                   {p for _, _, factors in rows for p, _ in factors if p < 10000})
    chunks = [("SmallPrimes", [(p, None, []) for p in small])]
    for index in range(0, len(rows), 180):
        chunks.append((f"Primes{index // 180:02d}", rows[index:index + 180]))

    modules = []
    previous = "Arithmetic"
    for name, entries in chunks:
        lines = [f"import SigmaCert.{previous}", "namespace SigmaCert",
                 "set_option maxRecDepth 12000", "set_option maxHeartbeats 4000000"]
        for p, generator, factors in entries:
            if generator is None:
                lines.append(f"theorem prime{p} : Nat.Prime {p} := by norm_num")
            else:
                lines.extend([f"theorem prime{p} : Nat.Prime {p} :=",
                              f"  certifiedPrime {p} {generator} {factor_list(factors)} (by decide +kernel)"])
        name_in_package = "SigmaCert/" + name
        write_module(directory, name_in_package, lines + ["end SigmaCert"])
        modules.append(name_in_package)
        previous = name
    return modules


def orbit_rows(basis):
    value = 2
    for n in range(1, 1000):
        rest, following, factors = value, 1, []
        for p in basis:
            if rest == 1:
                break
            exponent = 0
            while rest % p == 0:
                rest //= p
                exponent += 1
            if exponent:
                factors.append((p, exponent))
                following *= (p**(exponent + 1) - 1) // (p - 1)
        if rest != 1:
            raise ValueError(f"The supplied basis does not factor orbit index {n}")
        binary_log = (n**2048).bit_length() - 1
        yield value, following, f"  ⟨{factor_list(factors)}, {binary_log}⟩"
        value = following


def orbit_modules(directory, basis, last_prime_module):
    rows = list(orbit_rows(basis))
    previous = last_prime_module.replace("/", ".")
    modules, bounds = [], []
    for number, start in enumerate(range(1, 1000, 32)):
        end = min(start + 32, 1000)
        initial, final = rows[start - 1][0], rows[end - 2][1]
        name = f"SigmaCert/Rows{number:02d}"
        initial_proof = "rfl" if number == 0 else f"orbitPart{number - 1}.1"
        lines = [f"import {previous}", "import SigmaCert.Remaining", "namespace SigmaCert",
                 "set_option maxRecDepth 24000", "set_option maxHeartbeats 12000000",
                 f"private def rows{number} : List Row := [",
                 ",\n".join(row[2] for row in rows[start - 1:end - 1]) + "]",
                 f"private theorem checked{number} : validRows rows{number} {start} {initial} {end} {final} = true := by decide +kernel",
                 f"theorem orbitPart{number} : OMA.S_oeis_a007497.a {end} = {final} ∧",
                 f"    ∀ n : ℕ, {start} ≤ n → n < {end} → 2 ≤ n → UpperAt n :=",
                 f"  validRows_sound rows{number} checked{number} {initial_proof}",
                 f"theorem otherPart{number} : ∀ n : ℕ, {start} ≤ n → n < {end} → OtherAt n :=",
                 f"  otherRows_sound rows{number} checked{number} (by decide +kernel) {initial_proof}",
                 "end SigmaCert"]
        write_module(directory, name, lines)
        modules.append(name)
        bounds.append((number, end))
        previous = name.replace("/", ".")

    final = rows[-1][1]
    exponent = (final**2048).bit_length()
    lines = [f"import {previous}", "namespace SigmaCert", "open Real OMA.S_oeis_a007497",
             "set_option maxRecDepth 24000", "set_option maxHeartbeats 2000000",
             "theorem finiteOrbit : (∀ n : ℕ, 2 ≤ n → n < 1000 → (a (n+1):ℝ)/a n < 2*log n) ∧",
             "    log (a 1000) ≤ 2058 := by", "  constructor", "  · intro n hn ht"]
    for number, end in bounds[:-1]:
        lines.extend([f"    by_cases h{number} : n < {end}",
                      f"    · exact orbitPart{number}.2 n (by omega) h{number} hn"])
    last_number = bounds[-1][0]
    lines.extend([f"    exact orbitPart{last_number}.2 n (by omega) ht hn",
                  f"  · rw [orbitPart{last_number}.1]",
                  f"    exact anchor_log {final} {exponent} (by decide) (by decide +kernel) (by decide)",
                  "#print axioms finiteOrbit",
                  "theorem finiteRemaining : (∀ n : ℕ, 2 ≤ n → n < 1000 → "
                  "(1/2:ℝ)*log n < (a (n+1):ℝ)/a n) ∧",
                  "    (∀ n : ℕ, 34 < n → n ≤ 1000 → 9 ∣ a n) := by",
                  "  have allCases (n : ℕ) (hn : 1 ≤ n) (ht : n < 1000) : OtherAt n := by"])
    for number, end in bounds[:-1]:
        lines.extend([f"    by_cases h{number} : n < {end}",
                      f"    · exact otherPart{number} n (by omega) h{number}"])
    lines.extend([f"    exact otherPart{last_number} n (by omega) ht",
                  "  refine ⟨fun n hn ht => (allCases n (by omega) ht).1 hn, ?_⟩",
                  "  intro n hn ht", "  by_cases h : n=1000", "  · subst n",
                  f"    rw [orbitPart{last_number}.1]", "    decide +kernel",
                  "  · exact (allCases n (by omega) (by omega)).2 hn",
                  "#print axioms finiteRemaining", "end SigmaCert"])
    name = "SigmaCert/VerifiedOrbit"
    write_module(directory, name, lines)
    return modules + [name]


def replay(project, statement, directory, interface, external):
    if any(directory.iterdir()):
        raise SystemExit("Use an empty build directory.")
    raw = statement.read_bytes()
    if sha256(raw).hexdigest() != STATEMENT_HASH:
        raise SystemExit("The project's A007497 statement differs from the verified version.")
    src, compiled = directory / "source", directory / "compiled"
    src.mkdir()
    compiled.mkdir()
    target = src / (STATEMENT + ".lean")
    target.parent.mkdir()
    target.write_bytes(raw)
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=project, text=True).strip()
    lean = str(Path(prefix) / "bin" / "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version:
        raise SystemExit(f"This certificate uses Lean 4.33.1. Found {version}.")
    library_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                           cwd=project, text=True).strip().split(os.pathsep)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(
        [str(compiled)] + [str((project / p).resolve()) for p in library_path if p]))
    authored = ["SigmaCert/Arithmetic", "SigmaCert/Orbit", "SigmaCert/Remaining",
                "SigmaCert/Robin", "Upper", "Bridge", "RobinTransfer", "Divisibility",
                "LowerSupport", "Kernel"]
    for name in authored + ["Asymptotic"]:
        dest = src / (name + ".lean")
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(SOURCE / (name + ".lean"), dest)
    basis = json.loads((SOURCE / "iterate-primes.json").read_text())
    primes = prime_modules(src, basis)
    orbit = orbit_modules(src, basis, primes[-1])
    modules = [STATEMENT] + authored[:-1] + primes + orbit + ["Kernel", "Asymptotic"]
    if interface:
        declaration = interface.read_bytes()
        if sha256(declaration).hexdigest() != INTERFACE_HASH:
            raise SystemExit("The external challenge file differs from the checked public interface.")
        (src / "ArithChallenge.lean").write_bytes(declaration)
        shutil.copyfile(SOURCE / "InterfaceMatch.lean", src / "InterfaceMatch.lean")
        modules.extend(["ArithChallenge", "InterfaceMatch"])
    if external:
        shutil.copyfile(SOURCE / "WithExternalRobin.lean", src / "WithExternalRobin.lean")
        modules.append("WithExternalRobin")
    audits = {
        "Kernel": "IteratedSigma.upper_of_robin_1984",
        "Asymptotic": "IteratedSigma.eventually_upper_of_exp_gamma_lt",
        "InterfaceMatch": "IteratedSigma.upper_from_published_signature",
        "WithExternalRobin": "IteratedSigma.upper",
    }
    for name in modules:
        out = compiled / (name + ".olean")
        out.parent.mkdir(exist_ok=True)
        print("Checking", name, flush=True)
        command = [lean, "-o", str(out), name + ".lean"]
        if name not in audits:
            subprocess.run(command, cwd=src, env=env, check=True)
        else:
            audit = subprocess.check_output(command, cwd=src, env=env, text=True)
            print(audit, end="")
            expected = f"'{audits[name]}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in audit:
                raise RuntimeError("Unexpected axiom audit for the final theorem.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True,
                        help="The pinned formal-conjectures checkout with its Mathlib cache.")
    parser.add_argument("--statement", type=Path, required=True,
                        help="The project's original statements/oeis-a007497.lean file.")
    parser.add_argument("--build", type=Path, help="Keep generated Lean sources and artifacts in this empty directory.")
    parser.add_argument("--external-interface", type=Path,
                        help="Also verify the exact theorem type in the published ArithChallenge.lean.")
    parser.add_argument("--with-external-robin", action="store_true",
                        help="Also link the proof of robin_inequality from an installed ArithSolution module.")
    args = parser.parse_args()
    if args.build:
        directory = args.build.resolve()
        directory.mkdir(parents=True, exist_ok=True)
        replay(args.project.resolve(), args.statement.resolve(), directory, args.external_interface, args.with_external_robin)
    else:
        with TemporaryDirectory(prefix="a007497-lean-") as temp:
            replay(args.project.resolve(), args.statement.resolve(), Path(temp), args.external_interface, args.with_external_robin)


if __name__ == "__main__":
    main()
