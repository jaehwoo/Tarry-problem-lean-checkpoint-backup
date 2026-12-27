# Paper II · Regular incidence in degrees seven and eight

**[PaperII.regular_count_78](proof/RGComplete.lean)** verifies parts (i)–(iii) of [II1425–1439](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L1425-L1439), conditional on three published inputs. [Verification report](Tarry_Regular_Count_78_Verification_20261227.pdf) · [Pinned source archive](Lean_Sources_Regular_Count_78_20261227.zip) · [Status and correspondence](status.json)

| Degree | Coefficient dimension | Fixed-index decay | Verified regular incidence interval |
| --- | ---: | ---: | ---: |
| [Seven](proof/RUComplete.lean) | 119 | H^(−243) | 213 < p < 214 |
| [Eight](proof/RWComplete.lean) | 164 | H^(−382) | 333 < p < 334 |

For positive integers m, r and a and real τ and β, take b sufficiently large and then v sufficiently large. These thresholds work for both degrees before choosing p. The hypotheses are PublishedCylindricalInitialBandDecomposition, PublishedFiniteConnectedCover and PublishedRealSemialgebraicity from Paper I.

## From the allocation to the sum

- [II1451](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L1451) uses the physical catalogue with Incidence.PreparedAt. It supplies original frame data, packing and stopped augmented translation nondegeneracy. The fifth singular threshold is P^(−a), with full-rank priority. The preparatory hypotheses are obtained in the physical annulus application.
- The [44 complete sampling minors](https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/blob/93545799a18b573a56e80ce8d141c04f46db874f/verification-20261227-regular-78/proof/HEComplete.lean) give [uniform determinant bounds](proof/RGHeight.lean). The [degree-seven](proof/RUData.lean) and [degree-eight](proof/RWData.lean) residual tables distinguish cases 16 and 20 despite the common three samples of Q. The D charts retain separate row lists for cases 2 and 4 and cases 8 and 9. In the T_z chart a common enlarged box costs H^27 for the three free nodes and leaves exponents 263 and 417. The [degree-seven](proof/RUTVariants.lean) and [degree-eight](proof/RWTVariants.lean) scale calculations also give the individual costs.
- [PreparedRegular in degree seven](proof/RUPieces.lean) and [degree eight](proof/RWPieces.lean) records the measurable assignment, the bound P^C Λ H per piece and the fixed-index volume under the original phase map. Multiply the displayed decay by P^C (1 + log P + log d₁⁻¹)^C. The event at H = 1 includes the bounded pieces and level zero.
- [II1560–1562](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L1560-L1562) uses 0 < η < (b_k + 1 − p)/(p − 1) for b₇ = 243 and b₈ = 382. The [degree-seven](proof/RUSummation.lean) and [degree-eight](proof/RWSummation.lean) sums retain the regular rule for the coefficient bounds, support-restricted amplitudes and annuli. Each Realizes witness is local to its family. Separate existential statements do not assert equality of their witnesses.

This checkpoint treats the regular contribution. The 13 November record already covers the block-triangular lift at II1567–1576. Next check the 55 appended rows per degree-nine case and the H^(−518) conclusion at II1578–1590. Remaining degree arguments and the main theorem are separate. The manuscripts have not been changed. Human verification remains pending.

## Audit and replay

Lean 4.19.0 and mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The 150 new modules extend 1,205 preceding modules. 1905 explicit axiom queries passed. The [audit](audit/Audit.lean) checks 2041 theorem entries and 3868 reachable local bodies across 67,304 transitive declarations. Only propext, Classical.choice and Quot.sound are allowed. See [the summary](audit/evidence/closure-summary.txt) and [body hashes](audit/evidence/kernel-bodies.tsv).

Extract the source archive and use the first command for source checks and regression tests. The next two commands use the full checkpoint with compiled objects and the pinned external packages. Set PORTFOLIO_LEAN to the compiler binary and PORTFOLIO_PACKAGES to the package directory. Use empty output directories.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

New modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=4800000 -DmaxRecDepth=512. The independent audit uses lean -j1 -t0 -DElab.async=false Audit.lean. The replay compares the imports, visited names and all recorded local kernel terms. The Python tests check the source data and provide independent arithmetic controls. All mathematical proofs use the Lean kernel.

