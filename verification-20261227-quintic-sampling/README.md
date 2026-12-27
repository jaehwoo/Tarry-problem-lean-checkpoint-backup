# Paper II · The complete quintic regular d chart

**27 December 2026** · [Verification report](Tarry_Quintic_Sampling_Verification_20261227.pdf) · [Paper II, lines 1088–1156](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L1088-L1156) · [Supplement, lines 974–1054](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_Supplement.tex#L974-L1054)

[PaperII.VChart.regular_d_summation](proof/VSummation.lean) verifies the three conclusions at II1090–1104 for the assigned quintic regular d chart. The published hypotheses remain explicit. They are cylindrical initial-band decomposition, finite connected covers and real semialgebraicity. The [allocation](proof/VAllBins.lean) uses the original labels and full-rank priority. A bare pivot inequality does not specify this set.

## Proof and scope

- **II1092–1094.** The [fixed-anchor proof](proof/VAllocatedTail.lean) applies at every dyadic level H = 2^e. The [actual cover](proof/VActualCover.lean) comes from the stopped rates and the prepared signed level curve. The [original-coordinate transfer](proof/VLeftMinor.lean) retains the common left factor and separate right changes. The RQ bound with Q = P and the factor 8^70 yield the claimed P^C H^(−89) (1+log d₁⁻¹)^C.
- **II1108–1129.** [All seven absolute determinants and output sums](proof/VPrinted.lean) use the [literal 55-row matrices](proof/VSampleData.lean) in the Supplement. The degree counts (3, 6, 10, 15, 21) match on both L sets. [Separate translations](proof/VTranslation.lean) leave those determinants unchanged, and [P₄](proof/VTerminalMinor.lean) has zero first-coordinate weight.
- **II1133–1152.** [Each gain](proof/VChartCost.lean) pays for m−1 extra frames. The order L₄, Q₃, P₄, M₅, L₅, R₄, Q₄ gives 3, 2, 3, 4, 4, 3, 3. In the final Q₄ case the first band indexes uw, while the net retains U = 1. [Summing from the largest w band](proof/VBandDisplacement.lean) pays for w^7 and the [nine-row sum](proof/VBandVolume.lean) has H exponent −89. No small-u index is charged for R₄.
- **II1097–1101 and II1154.** For 73 < p < 74 and 0 < η < (90−p)/(p−1), [q = (1+η)(p−1) is below 89](proof/VConvergence.lean). The [fixed-shape estimate](proof/VAllocatedMoment.lean) gives the printed Λ^(p−1) factor and the weight bⱼ^p vⱼ^(p−70) for every nonnegative sequence. The [physical side powers](proof/VHeight.lean) are p−73, p−71 and p−69.
- **II1103.** The [physical family](proof/VFamily.lean) uses the original mass weights. The [annular power margin](proof/VRadius.lean) is σ = (1−δ)(p−73)/(40p). The [dyadic sum](proof/VDyadic.lean) converges.

This completes one numbered theorem under the stated inputs. Human review remains pending. The manuscripts are unchanged. The next theorem is the residual quintic regular tail at II1161–1170, starting with the nine certificates at II1172–1192. Later degree arguments and final assembly remain open.

## Replay

The [source archive](Lean_Sources_Quintic_Sampling_20261227.zip) includes 750 project modules, settings, hashes, logs, tests and audit evidence. The compiled checkpoint adds project objects, 952 pinned baseline objects and 56 overrides. Lean 4.19.0 uses mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

All 90 new modules compiled without warnings. The 1168 explicit axiom queries found no dependencies beyond propext, Classical.choice and Quot.sound. The [audit](audit/Audit.lean) checked 398 public entries, rechecked 2723 local bodies and traversed 64,416 declarations. See the [kernel term hashes](audit/evidence/kernel-bodies.tsv).

Run the following from the extracted archive. The first command works on sources alone. The other commands require the compiled checkpoint and the pinned upstream inputs. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the package directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use an empty output directory. The new modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512. The independent audit uses lean -j2 -t0 -DElab.async=false Audit.lean. The replay script checks the imports, visited declarations and local kernel term hashes.



