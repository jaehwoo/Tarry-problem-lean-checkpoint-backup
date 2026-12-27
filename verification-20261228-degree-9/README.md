# Paper II · Degree-nine regular incidence

[PaperII.NVChart.regular_count_9](proof/HNRegular.lean) proves the regular estimate and regular summation for 498 < p < 499 with three published inputs as hypotheses. The [report](Tarry_Degree_9_Verification_20261228.pdf) gives the bounds and a separate obstruction in degree ten.

| Claim | Lean source |
| --- | --- |
| The 164 retained rows, 55 homogeneous rows, sample use, exponents and grades | [Rows](proof/HNRows.lean) and [basis](proof/HNRowBasis.lean) |
| Block determinant and independence of translations on the homogeneous block | [Lift](proof/HNLift.lean) |
| All 22 signed residues modulo 1000033 in the supplied order | [Signed reductions](proof/HNExact.lean) |
| The sharp minimum 518 in case 20 at (1,0,1), with R = (182,251,835) and signed residue 531495 | [Minima](proof/HNScale.lean) and [complete minors](proof/HNComplete.lean) |
| Physical estimate for a fixed index, including the logarithmic factor | [PreparedRegular](proof/HNPieces.lean) |
| Summability of the regular contribution | [RegularSummation](proof/HNSummation.lean) |
| Upper bound 702 for a homogeneous extension of degree-nine case 20 at its original times | [Degree-ten obstruction](proof/HNObstruction.lean) |

For positive integers m, r, a and real τ, β, the theorem chooses a threshold for b and then a threshold for v before p is chosen. The local preparation uses Incidence.PreparedAt on the original catalogue. A piece at length H receives at most P^C ΛH indices. For a fixed index, the coefficient measure is bounded by P^C H^(−518) (1 + log P + log(1/d₁))^C. The η interval is 0 < η < (519 − p)/(p − 1). Full-rank priority is retained.

The published cylindrical initial-band decomposition, finite connected cover and real semialgebraicity statements are Lean hypotheses. No new axiom is introduced. No manuscript or original certificate was changed.

## Reproduction

The source archive includes the preceding project sources. The compiled checkpoint additionally includes baseline, override and project objects. Use the pinned Lean 4.19.0 toolchain, the package revisions in lake-manifest.json and the hashes in overrides.json. Select the executable and package root with PORTFOLIO_LEAN and PORTFOLIO_PACKAGES. Extract the archive before running the commands. The individual files on GitHub are provided for browsing. The archive includes the earlier modules and fixtures used by the tests. From the release directory, use fresh output directories for each replay.

```sh
python3 -B replay.py --verify-only
python3 -B replay.py ../object-audit --objects compiled
python3 -B replay.py ../rebuild --rebuild-new
```

The first command checks the source manifest and regression tests. The second checks pinned objects and reruns the dependency and kernel audit. The third compiles the new proofs using the pinned predecessor objects and repeats the audit. The latter two require the compiled package or equivalent pinned files. The exact flags for each module are stored in settings.json.

Lean 4.19.0 compiled all 138 new modules. The audit covered 1,241 public entries, rechecked 3,065 proof and definition bodies in these modules and traced 66,452 declarations. The only axioms encountered were propext, Classical.choice and Quot.sound. The module logs include 1,170 explicit axiom queries, of which 13 use no axioms.

## Remaining scope

All 88 supplied matrices in degrees 10–13 separately reproduced the Supplement's exact JSON outputs in Python. To repeat that comparison on Linux with Python 3, run `python3 -B next/preflight.py` in an extracted copy. The optional python-flint package accelerates the determinant calculations. The comparison is recorded in next/preflight.log. The degree-ten obstruction concerns retaining all 219 old rows at the same three sample times. The supplied case 20 uses different rows.

The next regular step is the set of 22 degree-ten sampling certificates at II1592 onward. The remaining thin-shape and singular-family arguments and final assembly are open. Human review is pending.
