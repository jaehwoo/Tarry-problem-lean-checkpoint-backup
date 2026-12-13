# The path in Paper II, Theorem 7.29(ii)

[Revised manuscript](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/c99354e092b805e9b1ed101e95173167a273e33a/Complete_Affine_Jets_II.tex#L4459-L4507) · [Two-file revision](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/commit/c99354e092b805e9b1ed101e95173167a273e33a)

This package checks a local implication about the paths to certificate endpoints. In the original coordinate system the initial point p is the relocated representative. Its two coordinates and slope may all be nonzero. The old origin need not belong to the band. The endpoint q, the function d and the rate bounds are in this same fixed chart. All declarations are in Tarry.PaperII or a subnamespace.

## Replay

Use Linux, Bash, Python 3, sha256sum, Git and a Lean 4.19.0 installation (for example through elan). Extract this archive in an empty directory. An existing Mathlib v4.19.0 checkout with the listed modules and dependencies built also works. To obtain the dependencies in a new checkout, run the following in the extracted directory.

```bash
git clone --branch v4.19.0 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib4
(
  cd mathlib4
  lake exe cache get Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus \
    Mathlib.Analysis.Calculus.Deriv.Prod Mathlib.Analysis.Calculus.Deriv.Mul \
    Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
)
bash replay.sh ./mathlib4
```

With an existing checkout, run `bash replay.sh /path/to/mathlib4`. The replay itself uses local dependencies only. It checks the source digests, Lean version, Mathlib toolchain, build metadata, manifest and root file. It places the local modules in a fresh temporary directory, invokes Lean with `-t0 -DwarningAsError=true`, then checks all 47 theorem inventories printed by Audit.lean. The union of the axiom sets on the recorded run was propext, Classical.choice and Quot.sound. Official Lean and Mathlib binaries and sources are external dependencies. The digests of the four Mathlib files do not authenticate every dependency binary.

## What is checked

- **RelocatedPath.lean** (33 theorems). Lines 25–159 give the coframe derivative formula and integrate it on every prefix. Lines 161–266 combine finite paths and deduce the endpoint box using separate length and vertical variation. Lines 268–333 construct horizontal bridges, treat characteristics, and join the entry, seed and terminal legs. Lines 334–481 construct both directions of midline travel and prove ribbon entry and both anisotropic ranges. Lines 483–489 check the shear cross term and exclude an external starting point.
- **Pieces.lean** (3 theorems). Leg.via, cap_or_collar and moderate assemble the contained arcs in the paper, derive explicit budgets, prove JoinedIn and obtain the fixed-frame ranges. For moderate tubes set the second horizontal length to zero. For rectangles use the horizontal seed followed by the flow. A bound on a component is taken after rescaling the parameter to [0,1].
- **Regression.lean** (11 theorems). The example with the cubic term has a nonzero rate. The calculation proves that the original center is outside the closure of any set satisfying the indicated band lower bound. It includes the polynomial derivative and null-slope computations.
- **Audit.lean** and **audit.py** inventory all theorem declarations of these three modules. Each module is checked using Lean. The Python script checks the list and reported axioms.

## What remains an input

Regular is differentiability of d and individual bounds on the two directional derivatives. Relocated is the three initial coordinate and slope bounds obtained in the paper by bounded right comparison. The contained segments, smooth midline, residual bounds, existence and containment of the specified seed and flow arcs and their scale estimates are geometric inputs as indicated by the hypotheses of each lemma. The moderate and cap/collar specializations do not assume the desired endpoint ranges or an assembled path. The package does not formalize the global construction of the sheets and assignment, the analytic model selection, the coefficient-volume estimates or the main integrability theorem. The regression does not formalize admissibility of the entire original family.

## Evidence

- `evidence/lean.log` records a clean build and the full axiom output.
- `evidence/manuscript.txt` records the source and PDF checks and SHA-256 digests.
- `evidence/paper.patch` is the TeX-only diff from 5dcec6a261a0fa8ddfc8c1c6971a8f6d72cae9cb to c99354e092b805e9b1ed101e95173167a273e33a. It is included for comparison. The revised repository already contains this change and the rebuilt PDF.
- `SOURCE.sha256` covers the Lean modules, audit and replay scripts and version files. `EVIDENCE.sha256` covers this guide and the evidence directory.
