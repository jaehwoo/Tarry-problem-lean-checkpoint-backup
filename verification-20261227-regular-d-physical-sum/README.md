# Paper II · Physical summation on the regular d-chart

27 December 2026 · [Report](Tarry_Regular_D_Physical_Sum_Verification_20261227.pdf) · [Paper II, lines 789–870](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L789-L870) · [Paper I, lines 519–554](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_I.tex#L519-L554) · [Kernel audit](audit/evidence/closure-summary.txt)

[regular_d_summation](proof/DSummation.lean) proves II801 and II870 for the regular d assignment of the quartic physical family. With 38 < p < 39 and 0 < η < (39−p)/(p−1), put q = (1+η)(p−1). The original selection is restricted to the d mode of the common assignment. On each coefficient annulus the positive weighted sum and the complex sum of the original localized integrals belong to Lᵖ. The sum over R = 2, 4, 8, … of the larger of their two Lᵖ norms is finite.

The proof supplies a family at the returned incidence powers and works for every family at those powers. The allocation precedes the amplitude and weights. Each fixed compact support and sup norm bound admits one decay constant, uniformly for all smooth amplitudes in that class and all subcollections. The allocation is Borel. Lᵖ membership for further subcollections uses measurability of the restrictions.

## How the summation works

| Source | Verified step |
|---|---|
| II791–799 | [allocated_majorant](proof/DBinMajorant.lean) keeps the measurable upper bound from the fixed-bin argument and the [same chart and volumes](proof/DAllBins.lean). |
| II796–801 | [join_bins](proof/DJoin.lean) combines the occupied RQ bins, including an empty image. The polynomial and logarithmic losses absorb the cardinality power while retaining the factor d₂^(−(q−36)). |
| I519–526 | [source_prepared_at](proof/DSource.lean) and [physical_allocation](proof/DFamily.lean) give the fixed-shape estimate for all fixed nonnegative weights on the actual family, with its original cutoff R^δ. |
| I530–545 | [shape_mass](proof/DShapeMass.lean) rescales the physical weights by one uniform bound. The powers after paying the middle-side loss are p−38, 1−η(p−1), p−34. |
| I546–554 | [shape_budget](proof/DShape.lean) uses inverse Taylor shortness only on active shapes and [sums three positive dyadic powers](proof/DShapeSum.lean). [Minkowski](proof/DSum.lean) controls the [two original sums](proof/DPhysicalSum.lean) without a factor for the number of shapes. |
| II801 and II870 | [annular_shape_bound](proof/DAnnular.lean) gives the power δAₚ/p − (1−δ)(p−38)/(8p) before the logarithm. [family_decay](proof/DRadius.lean) uses the family's cutoff inequality to obtain σ = (1−δ)(p−38)/(32p). [sum_of_allocation](proof/DDyadic.lean) proves summability in the extended nonnegative reals. |
| Exact selection | [allocation_measurable](proof/DBorel.lean) proves Borel measurability at each label. [physical_memLp](proof/DMeasSum.lean) and [Summed.memLp](proof/DLp.lean) give genuine Lᵖ membership. [regular_d_physical_sum](proof/DConvergence.lean) records how the same family enters the wider analytic reduction. |

The three published hypotheses are cylindrical initial-band decomposition, finite connected covers and real semialgebraicity. No physical incidence estimate, sampling cover or convergence claim is assumed for this branch. The complete physical incidence premise in the wider reduction concerns all assignments.

Paper I gives full rank priority at I1406. The single pivot test at II785 can overlap other assignments. The theorem here concerns the assigned d selection, and gives no separate identification with that unrestricted pivot condition. Other quartic assignments, later degrees and the main theorem remain open. No manuscript change or new whole-statement credit. Human review remains pending.

## Replay

The [source archive](Lean_Sources_Regular_D_Physical_Sum_20261227.zip) includes 349 project modules with the 19 new sources, settings, hashes, logs, tests and audit evidence. The compiled checkpoint adds the 349 project objects, 952 pinned baseline objects and 56 overrides. Lean 4.19.0 uses mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The [preceding release](https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/tree/33c2c7d3842cd2d847a1c8ff2cd5bd711b921ea1/verification-20261227-regular-d-sections) supplied the assigned-section cover and fixed-bin bound.

All 19 new modules compiled without warnings. All 31 explicit axiom checks used only propext, Classical.choice and Quot.sound. The [kernel audit](audit/Audit.lean) checked 28 public theorem entries, rechecked 68 local bodies and scanned 63,679 transitive declarations. See the [kernel term hashes](audit/evidence/kernel-bodies.tsv).

Run the following from the extracted archive. The first command works on sources alone. The other commands require the compiled checkpoint and the pinned upstream inputs. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the package directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use an empty output directory. The new modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512. The independent audit uses lean -j1 -t0 -DElab.async=false Audit.lean. The replay script checks the imports, visited declarations and local kernel term hashes.
