# Paper II · Complete regular minors for degrees seven and eight

[II1468–1473](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L1468) · [Report](Tarry_Regular_78_Verification_20261227.pdf) · [Source archive](Lean_Sources_Regular_78_20261227.zip) · [Status](status.json)

The theorem [PaperII.Finite78.exact_complete_regular_minors](proof/HEComplete.lean) verifies both parts of the proposition for k = 7 and k = 8. It takes no external mathematical hypotheses. The standing published inputs used elsewhere are unnecessary here.

| Degree | Size | Cases | Minimum after m − 1 free nets | Attaining case |
|---|---|---|---|---|
| 7 | 119 × 119 | 1–22 | 243 | 19, at (0, 1) |
| 8 | 164 × 164 | 1–22 | 382 | 19, at (0, 1) |

## From the ordered rows to the exponents

- [Inputs](proof/HEInputs.lean), [ordered rows](proof/HERows.lean) and [grade counts](proof/HEGrades.lean) fix the complete basis, distinct pairs of sample times and output exponents, all sample ranges and the output sums. [Supplement S1371–1387](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_Supplement.tex#L1371) specifies the row certificates. The archived [degree 7](tests/regular_degree_7_certificates.json) and [degree 8](tests/regular_degree_8_certificates.json) files match the supplied manifest. Their stored echelon products at 1,000,003 are separate from the residues proved here.
- [Coefficient extraction](proof/HEPackDigits.lean) and [model identification](proof/HEModel.lean) compare each integer column with the rational substitution from Paper I. [Exact elimination](proof/HEVerified.lean) and [all 44 cases](proof/HEAll.lean) establish the nonzero determinant residues up to row-order sign modulo 1,000,033. The [canonical comparison](proof/HENumerator.lean) uses the reduced denominator.
- [Scale domains](proof/HEScaleDomains.lean), [attained minima](proof/HEScale.lean) and [diagonal scaling](proof/HEDiagonal.lean) use the actual sums and sample counts. [Block invariance](proof/HEBlocks.lean) and [bounded perturbation](proof/HETransfer.lean) apply to the indicated limiting slices. For the Pa model the z-grade argument uses b = d = 0 before perturbation. The radius depends on the normalized state bound.
- The 44 matrices give the finite exponents in the desired H^(−243) and H^(−382) bounds. The physical assignment, uniform margins, original-coordinate nets and summation for II1425–1439 remain open. The manuscripts are unchanged. Human verification and final main-theorem assembly remain pending.

## Audit and replay

Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The 163 new modules extend 1,042 preceding modules. 268 explicit axiom queries passed. The [audit](audit/Audit.lean) checks 254 theorem entries and 1291 reachable local bodies across 21,460 transitive declarations. Only propext, Classical.choice and Quot.sound are allowed. See [the summary](audit/evidence/closure-summary.txt) and [body hashes](audit/evidence/kernel-bodies.tsv).

Extract the source archive and use the first command for source checks and regression tests. The next two commands use the full checkpoint with compiled objects and the pinned external packages. Set PORTFOLIO_LEAN to the compiler binary and PORTFOLIO_PACKAGES to the package directory. Use empty output directories.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

New modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=4800000 -DmaxRecDepth=512. The independent audit uses lean -j1 -t0 -DElab.async=false Audit.lean. The replay compares the imports, visited names and all recorded local kernel terms. The Python tests check the source data and provide independent arithmetic controls. All mathematical proofs use the Lean kernel.

