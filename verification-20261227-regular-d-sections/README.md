# Paper II · Assigned regular d sections

27 December 2026 · [Verification report](Tarry_Regular_D_Sections_Verification_20261227.pdf) · [Manuscript](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L790-L870) · [Audit](audit/evidence/closure-summary.txt)

[regular_d_allocated_moment](proof/DAllocatedMoment.lean) proves the fixed-bin estimate for the high-rank part of the prepared quartic catalogue assigned to the regular d mode. On that branch the frame construction, sample comparison and coefficient volume are conclusions. They no longer appear among the assumptions. The physical-family sum and the complete regular d theorem remain open.

## What is quantified

The published inputs are cylindrical initial-band decomposition, finite connected covers and real semialgebraicity. The proof uses the existing prepared fine affine catalogue, a positive jet order and the common assignment with the three mixed expressions on its roster. The preparation parameters and the moment constants precede the scale, catalogue, phase, bin and subcollection. Within one RQ bin, the selected indices must be eligible, in the high-rank range and assigned to d by that allocation. No new sample labels are introduced.

For H = 2^e the representative coefficient volume at each fixed label is at most Q^s H^(−36), with Q = P(1 + log P + log d₁⁻¹). For p > 38, η > 0 and q = (1+η)(p−1) < 38, the fixed-bin moment has the weight bⱼ^p vⱼ^(p−35) and loss d₂^(−(q−36)).

## Proof map

| Manuscript | Lean proof and role |
|---|---|
| I1510–1514, II806 | [stopped_lower](proof/DShearStop.lean) recovers the translation direction from the polynomial and physical blocks. [AllJets.long_stopped](proof/DSignificant.lean) forces a significant rate. |
| II806–812 | [rq_jet_slot](proof/DAllJets.lean) extracts the actual correction, signed clock and nine relative jet bounds on one slot. [ScaledSlot.body](proof/DSlotVelocity.lean) gives the derivative within the closed interval. |
| I1495–1560, II837 | [choose_ready](proof/DReady.lean) selects among all nine rows using the suprema on that slot. [OnJetSlot.short_rates](proof/DLongSlot.lean) and [flow_stability](proof/DFlow.lean) integrate the signed comparisons. |
| II839–845 | [path_box](proof/DOriginalBox.lean) controls the original six coordinates. [witness_of_rates](proof/DWitness.lean) restores the first block at the original label. |
| II847–868 | [left_cover_of_pointwise](proof/DTagCover.lean) uses at most two signs per occupied dyadic key. [actual_cover](proof/DActualCover.lean) constructs the resulting finite cover on the allocated event. |
| II790–799, II866–870 | [allocated_tail](proof/DAllocatedTail.lean) handles both long and short levels. [regular_d_allocated_moment](proof/DAllocatedMoment.lean) applies the incidence estimate. |

## Frame comparison

The earlier right-change interface omitted a common left factor needed in the moving gauge. [left_shear_obstruction](proof/DLeftMinor.lean) shows why a unit left shear cannot in general be paid for by a uniformly bounded right shear. [LeftCover](proof/DLeftData.lean) keeps the common input change. Its absolute determinant is one. The right changes are bounded before dilation, as in I1454–1458. [left_to_sheets](proof/DLeftSheet.lean) proves the required sheet estimate directly. This does not assert the older, more restrictive FrameCover predicate.

For the terminal P₄ certificate, x has output weight 35. [compatible_det](proof/DTerminalMinor.lean) permits projection onto the y,z action for that minor. The original coefficient box keeps all six coordinates. The L certificates ignore separate translations by the earlier homogeneous-degree argument.

Write B = P^n for the auxiliary bound fixed by preparation and determinant stability. At H ≥ B^24 the cutoff is B^20. The spacing is H/B^24 for M₅, H/B^13 for R₄ and H/B^4 otherwise. The two signs use the same spacing. The number of additional nets is two for Q₃, three for L₄, P₄, R₄ and Q₄, and four for M₅ and L₅. When u < 1 and uw is large, the determinant uses uw and the original b width is H.

## Replay

The [source archive](Lean_Sources_Regular_D_Sections_20261227.zip) includes the current and preceding project sources, recorded compiler settings, regression tests, proof logs, audit evidence and dependency hashes. The compiled checkpoint adds the 330 project objects, 952 pinned baseline objects and 56 overrides. The Linux x86-64 compiler is Lean 4.19.0 with mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. The previous determinant release is [a7c974d4](https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/tree/a7c974d42427024dc12583b114d1f6f2828cceb1/verification-20261227-regular-d-chart).

All 47 modules compiled without warnings. The 138 explicit axiom checks use only propext, Classical.choice and Quot.sound. The separate [kernel audit](audit/Audit.lean) checked 161 public entries, rechecked 356 local bodies and scanned 55,265 transitive declarations. See the [term hashes](audit/evidence/kernel-bodies.tsv). No manuscript was edited. Human review is pending.

Run the following from the extracted archive. The first command works on sources alone. The other commands require the compiled checkpoint and the pinned upstream inputs. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the package directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use an empty output directory. The new modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512. The independent audit uses lean -j1 -t0 -DElab.async=false Audit.lean. The replay script checks the imports, visited declarations and local kernel term hashes.
