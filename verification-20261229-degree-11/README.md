# Paper II · Degree-eleven regular incidence

[Verification report](Tarry_Degree_11_Verification_20261229.pdf) · [Current sources](Lean_Sources_Degree_11_20261229.zip) · [Predecessor sources](Lean_Parents_Degree_11_20261229.zip) · [Status](status.json) · [Theorem statements](audit/endpoints.log) · [Kernel audit](audit/evidence/closure-summary.txt)

Lean verifies the degree-eleven component of [Paper II, lines 1592–1632](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/6bf5a8b1704dea0bd63164dfa562b0e570dec384/Complete_Affine_Jets_II.tex#L1592-L1632). All 22 signed determinants are nonzero. For the selected regular family, under the three published inputs below, the normalized 363-dimensional coefficient volume for each original index is at most

$$
P^{C}(1+\log P+\log d_1^{-1})^{C} H^{-1139}.
$$

The minimum is 1139 in case 19 at (0, 1, 0). The row exponent sums are (420, 434, 1004), and the signed residue is 994638 modulo 1000033. The identity 1136 + 572x + 3y = 1139 + 569x + 3(x + y − 1) identifies the unique minimizing vertex. The minimum concerns the supplied rows on the specified scale domains. Optimal physical decay remains a separate question.

## Correspondence

| Step | Lean result |
| --- | --- |
| Complete basis, all 7,986 ordered rows, sample times, grade counts and exponent sums | [Row certificate](proof/HLRows.lean) |
| Coefficients after clearing a total power of 3003 | [Entry identity](proof/HLModel.lean) |
| Packed matrix products, triangular witnesses and permutation action | [Products](proof/HLParallel.lean) · [Factors](proof/HLFactor.lean) · [Permutation](../verification-20261229-degree-10/proof/HXPerm.lean) |
| All 22 signed residues and nonzero rational determinants | [signed_minors](proof/HLExact.lean) |
| Grading argument for the additional coordinates | [Block equality](proof/HLBlocks.lean) |
| All scale minima, the unique limiting vertex and the obstruction at case 20 | [Complete minors](proof/HLComplete.lean) · [Sharp case](proof/HLSharp.lean) |
| Comparison windows and physical charts | [D chart](proof/HLVTable.lean) · [Remaining models](proof/HLRTable.lean) · [Joint preparation](proof/HLSimultaneous.lean) |
| Exact lengths and the union of all longer lengths | [PreparedRegular](proof/HLPieces.lean) |
| One assignment and a fixed-index volume bound for every comparison factor | [ComparableRegular](proof/HLComparable.lean) · [degree11_regular_estimate](proof/HLRegular.lean) |
| Summability of the low-linear regular part | [RegularSummation](proof/HLSummation.lean) · [regular_count_11](proof/HLRegular.lean) |

The [Supplement input](src/regular_degree_11_certificates.json) uses 3, 4 and 5 samples in 4, 16 and 2 cases respectively. The three ordered pairs (10, 11), (17, 18) and (7, 21) have identical models and ordered rows within each pair. Lean transports their witnesses by equality. Cases 12 and 13 use the same rows in different orders and receive separate signed proofs. Their residues 673096 and 326937 add to 1000033. The [22 minima](status.json) use the individual net costs even where a matrix repeats.

In case 20, retaining the 285 degree-ten rows and adding 78 distinct homogeneous degree-eleven rows at the same three times gives [at most 1104](proof/HLObstruction.lean) at (0, 1, 0). The supplied extension includes 48 lower-degree rows and gives 1154 there.

## Assumptions and uniformity

The three published results are explicit hypotheses named `PublishedCylindricalInitialBandDecomposition`, `PublishedFiniteConnectedCover` and `PublishedRealSemialgebraicity`. For positive integers m, r and a and real τ and β, the theorem chooses a threshold for b, then a threshold for v for each eligible b. These choices precede p.

The local statement uses `Incidence.PreparedAt`. It keeps full-rank priority and uses the same assignment for the count and measure bounds. For K ≥ 1 the interval H/K ≤ h ≤ KH is covered uniformly using one function C(K) chosen before the catalogue. A piece of length H receives at most P^C ΛH indices. The [physical construction](proof/HLVShape.lean) supplies the catalogue premise in the annular application. The summability conclusion holds for 1004 < p < 1005 and 0 < η < (1140 − p)/(p − 1). There is no claim that separate existential witnesses across the local and summation conclusions are identical.

## Reproduction

Unpack both public ZIP files into the same folder and work in the resulting release directory with Python 3.11 or later. The first archive contains the new sources, regression tests, verification records and pin files. The second contains all predecessor sources and historical fixtures. The complete replay package in the project Library adds the baseline, overrides and compiled objects. The individual GitHub files are provided for reading.

```sh
python3 -B replay.py --verify-only
python3 -B replay.py ../object-audit --objects compiled
python3 -B replay.py ../rebuild --rebuild-new
```

The first command verifies the manifest, import coverage, available object hashes and 107 regression outputs. The second rechecks the imported objects and the kernel evidence. The third rebuilds the current modules against 1,651 preceding project objects and repeats the audit. The last two commands need the compiled package or equivalent hash-matched objects. Supply fresh output directories, set `PORTFOLIO_LEAN` to the pinned Lean 4.19.0 executable and `PORTFOLIO_PACKAGES` to the built packages directory matching lake-manifest.json. Exact module flags are in settings.json. The Supplement checker can also be run with `python3 -B verify_regular_certificates.py 11` in a scratch copy of src.

Lean 4.19.0 compiled the 158 new modules. The audit recorded 1,194 public theorem entries, rechecked 5,350 reachable local bodies, and traced 67,836 declarations through their dependencies. It encountered only propext, Classical.choice and Quot.sound. The compilation logs contain 2,499 explicit axiom checks, including 33 that use no axioms.

## Remaining work

The proposition at II1595–1604 still requires degrees twelve and thirteen. Their 22 matrices per degree have orders 454 and 559 and targets 1544 and 2046. The combined regular bounds, outstanding thin and singular cases, and main-theorem assembly remain open.

A preliminary [arithmetic test](tests/hl_scales.py) for degree twelve gives an obstruction in case 20. At (0, 1, 0), keeping the old 363 rows and adding 91 homogeneous rows gives at most 2 × 1365 − 842 − 385 − 6 = 1497. The supplied additions include 56 lower-degree rows and give 1558. The generic bound 306¹² exceeds the digit base. On the actual grids the maximum coefficient sum per cleared linear factor is 96, and 96¹² is below 2⁸⁴. These degree-twelve observations have only been tested in Python.

This is AI-assisted verification. Human review remains pending.
