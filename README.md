# The finite-degree gap in finite free contraction

[Paper](rates.pdf) · [LaTeX](rates.tex) · [Main theorem in Lean](Rate.lean) · [Statements](Statements.lean) · [Verification](verification.txt)

**Research draft, 27 December 2026.** This work used AI assistance in the mathematical arguments, writing and formal proofs. It has not been peer reviewed. The checks do not establish historical priority.

Let $c_n^*$ denote the largest coefficient in [Hashemi and Hyun, equation (100)](https://arxiv.org/pdf/2609.10367v1#page=36). The [companion paper](https://github.com/mathinfty/finite-free-stability/tree/7a71ca5c654d8c5c42e83f480a251e0fc19f2785) proves that $n c_n^*$ tends to $\kappa=4-2\sqrt3$. This paper determines the **order of convergence** for all $n\ge3$.

$$
\frac{1}{2000000} < \sqrt n\, (n c_n^*-\kappa)
 \le \sqrt3\, (3/2-\kappa).
$$

Equality on the right occurs exactly at $n=3$. The lower constant has been chosen for a simple proof. A more precise upper estimate for every $n\ge4$ is

$$
n c_n^* < \kappa\left(1+\sqrt{\frac{6(\sqrt3-1)}n}\right)
          +\frac{6619\sqrt3-11443}{108 n}+\frac{5}{4n^{3/2}}.
$$

The upper bounds are one-sided. They do not by themselves give the coefficients of a matching asymptotic expansion.

## Source guide

- [RateLower.lean](RateLower.lean) uses a rank-one test and exchanges the order of three deletions. These two operations would force incompatible bounds on the same row difference if the gap were too small.
- [RateUpper.lean](RateUpper.lean) tests two output coefficients on an input pair with three nonzero entries. It proves two upper bounds and identifies the least remainder coefficients for inequalities that include the cubic case.
- [Rate.lean](Rate.lean) combines both directions in `HHS.rate_bound` and proves `HHS.rate_greatest` and `HHS.rate_equality`.
- [Statements.lean](Statements.lean) tests the external statements against the original definition in [FiniteFreeCurves](https://github.com/qawbecrdtey/FiniteFreeCurves/blob/09f98c8e56d7400042ab483dad58cda14842073f/FiniteFreeCurves/Outlook/Stability.lean#L276-L295).
- [check_polynomials.py](check_polynomials.py) independently verifies the trial identities and both sign tables using Python's standard library.

## Reproduce

The Lean proof uses Linux, Bash, Git, GNU coreutils, Lean 4.36.0 and two pinned repositories. Put the Lean distribution's `bin` on `PATH`. The second clone requires read access to the companion repository. Its two source hashes are checked before compilation.

```bash
sha256sum -c SHA256SUMS
python3 -B check_polynomials.py
git clone https://github.com/qawbecrdtey/FiniteFreeCurves.git ffc
git -C ffc checkout --detach 09f98c8e56d7400042ab483dad58cda14842073f
(cd ffc && lake exe cache get)
git clone https://github.com/mathinfty/finite-free-stability.git
git -C finite-free-stability checkout --detach 7a71ca5c654d8c5c42e83f480a251e0fc19f2785
bash verify.sh "$PWD/ffc" "$PWD/finite-free-stability"
```

The default check recompiles the two companion modules, then elaborates and replays the three new modules. The full replay uses Lean4Lean and also exports the transitive closure for `leanchecker --from-export` and Nanoda. Install `leanexport` and `nanoda_bin` on `PATH` for this optional stage.

```bash
git clone https://github.com/digama0/lean4lean.git lean4lean
git -C lean4lean checkout --detach d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436
(cd lean4lean && lake build lean4lean)
SKIP_UPSTREAM=1 LEAN4LEAN_DIR="$PWD/lean4lean" EXPORT=1 \
  bash verify.sh "$PWD/ffc" "$PWD/finite-free-stability"
```

The local export passed both checkers with 54,476 declarations, including dependencies. The allowed axioms were `propext`, `Classical.choice` and `Quot.sound`. The export byte order can vary. To rebuild the manuscript, use `tectonic rates.tex`.
