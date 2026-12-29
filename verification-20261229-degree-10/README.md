# Paper II · Degree-ten regular incidence

[Verification report](Tarry_Degree_10_Verification_20261229.pdf) · [Source archive](Lean_Sources_Degree_10_20261229.zip) · [Status](status.json) · [Theorem statements](audit/endpoints.log) · [Kernel audit](audit/evidence/closure-summary.txt)

Lean verifies the degree-ten component of [Paper II, lines 1592–1632](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/6bf5a8b1704dea0bd63164dfa562b0e570dec384/Complete_Affine_Jets_II.tex#L1592-L1632). All 22 signed determinants are nonzero. For the selected regular family, under the three published inputs below, the normalized 285-dimensional coefficient volume for each original index is at most

$$
P^{C}(1+\log P+\log d_1^{-1})^{C} H^{-819}.
$$

The least exponent after net costs is 819 in case 19 at (0, 1), with a zero third coordinate in the common representation. The coordinate sums are (295, 307, 719), and the signed residue is 409212 modulo 1000033. The equality 815 + 411x + 4y = 819 + 407x + 4(x + y − 1) explains the minimizing vertex. This minimum concerns the specified rows and scale domains. The proof does not assert optimal physical decay.

## Correspondence

| Step | Lean result |
| --- | --- |
| Complete basis, all 6,270 ordered rows, sample times, grade counts and exponent sums | [Row certificate](proof/HXRows.lean) |
| Coefficients after clearing a total power of 2145 | [Entry identity](proof/HXModel.lean) |
| Packed matrix products, triangular witnesses and permutation action | [Products](proof/HXParallel.lean) · [Factors](proof/HXFactor.lean) · [Permutation](proof/HXPerm.lean) |
| All 22 signed residues and nonzero rational determinants | [signed_minors](proof/HXExact.lean) |
| Grading argument for the additional coordinates | [Block equality](proof/HXBlocks.lean) |
| All scale minima, the unique limiting vertex and the obstruction at case 20 | [Complete minors](proof/HXComplete.lean) · [Sharp case](proof/HXSharp.lean) |
| Comparison windows and physical charts | [D chart](proof/HXVTable.lean) · [Remaining models](proof/HXRTable.lean) · [Joint preparation](proof/HXSimultaneous.lean) |
| Exact lengths and the union of all longer lengths | [PreparedRegular](proof/HXPieces.lean) |
| One assignment and a fixed-index volume bound for every comparison factor | [ComparableRegular](proof/HXComparable.lean) · [degree10_regular_estimate](proof/HXRegular.lean) |
| Summability of the low-linear regular part | [RegularSummation](proof/HXSummation.lean) · [regular_count_10](proof/HXRegular.lean) |

The [Supplement input](src/regular_degree_10_certificates.json) uses 3, 4 and 5 samples in 4, 16 and 2 cases respectively. The three ordered pairs (10, 11), (17, 18) and (7, 21) have identical models and ordered rows within each pair. Lean transports their witnesses by equality. Cases 12 and 13 use the same rows in different orders and receive separate signed proofs. The [22 minima](status.json) use the individual net costs even where a matrix repeats.

At the admissible case-20 vertex (1, 0, 1), retaining all 219 degree-nine rows and adding 66 distinct homogeneous degree-ten rows at the same three times gives at most 702. The new rows give 911 there and attain their minimum 832 at (0, 1, 0). The obstruction is specific to that extension.

## Assumptions and uniformity

The three published results are explicit hypotheses named `PublishedCylindricalInitialBandDecomposition`, `PublishedFiniteConnectedCover` and `PublishedRealSemialgebraicity`. For positive integers m, r and a and real τ and β, the theorem chooses a threshold for b, then a threshold for v for each eligible b. These choices precede p.

The local statement uses `Incidence.PreparedAt`. It keeps full-rank priority and uses the same assignment for the count and measure bounds. For K ≥ 1 the interval H/K ≤ h ≤ KH is covered uniformly using one function C(K) chosen before the catalogue. A piece of length H receives at most P^C ΛH indices. The [physical construction](proof/HXVShape.lean) supplies the catalogue premise in the annular application. The summability conclusion holds for 718 < p < 719 and 0 < η < (820 − p)/(p − 1). There is no claim that separate existential witnesses across the local and summation conclusions are identical.

## Reproduction

Extract the archive and work in its `release` directory. Python 3.11 or newer supports the hashing routines. The source archive contains the predecessor sources, test fixtures, verification records and pin files. The compiled archive adds the baseline, overrides and compiled project modules. The individual GitHub files are provided for reading.

```sh
python3 -B replay.py --verify-only
python3 -B replay.py ../object-audit --objects compiled
python3 -B replay.py ../rebuild --rebuild-new
```

The first command verifies the manifest, import coverage, available object hashes and 99 regression outputs. The second rechecks the imported objects and the kernel evidence. The third rebuilds the current modules against 1,493 preceding project objects and repeats the audit. The last two commands need the compiled package or equivalent hash-matched objects. Supply fresh output directories, set `PORTFOLIO_LEAN` to the pinned Lean 4.19.0 executable and `PORTFOLIO_PACKAGES` to the built packages directory matching lake-manifest.json. Exact module flags are in settings.json. The Supplement checker can also be run with `python3 -B verify_regular_certificates.py 10` in a scratch copy of src.

The 158 new modules compiled with Lean 4.19.0. The audit recorded 1,194 public theorem entries, rechecked 3,928 reachable local bodies, and scanned 66,444 transitive declarations. The only axioms encountered were propext, Classical.choice and Quot.sound. The compilation logs contain 1,792 explicit axiom checks, including 33 that use no axioms.

## Remaining work

The four-degree proposition remains open for degrees 11, 12 and 13. Their 22 matrices per degree have orders 363, 454 and 559, with targets 1139, 1544 and 2046. The combined regular estimates, the remaining thin and singular arguments and the main-theorem assembly are outstanding. The manuscripts and original certificate files are unchanged. Human review is pending.
