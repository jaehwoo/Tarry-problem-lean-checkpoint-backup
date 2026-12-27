# Paper II · The regular d-chart on the full pivot set

27 December 2026 · [Verification report](Tarry_Regular_D_Pivot_Verification_20261227.pdf) · [Paper II, lines 781–870](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L781-L870) · [Paper I, line 1406](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_I.tex#L1406) · [Audit](audit/evidence/closure-summary.txt)

The regular d-chart estimates now apply to **every selected label satisfying the pivot inequality at II785** in the fixed upper-affine presentation. This resolves the overlap left open in the [assigned-branch result](https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/tree/71f590601d02a5126f359540b7809490a0e2c1e5/verification-20261227-regular-d-physical-sum). The manuscript is unchanged.

## Why priority matters

For any fixed integer a ≥ 1, take the cutoff P⁻ᵃ. The [window](proof/PivotWindow.lean) uses the five columns A, C, Tₓ, Tᵧ, T_z in the augmented orbit matrix, evaluated at the label before chart selection. The [deletion inequality](proof/PivotRank.lean) implies the fifth singular-value test, including ties and rank loss. With the stopped-state and frame bounds, this gives unique reception by the regular assignment.

On this pivot set, [pivot_split](proof/PivotChoice.lean) gives full rank exactly when σ₆ ≥ ε and the d mode exactly when σ₆ < ε. The preparation already gives the exponent comparison for this split. At equality the label stays in full rank. Its [unit-length volume](proof/PivotUnit.lean) is bounded in the same frame. At each level indexed by a natural number, including zero, [the representative image is unchanged](proof/PivotRestriction.lean) upon restriction to the d mode.

## What Lean proves

| Manuscript | Result |
| --- | --- |
| II791–794 | [fixed_shape](proof/PivotEstimate.lean) retains the common count, multiplicity and cutoff for any fixed prepared RQ data. [pivot_tail](proof/PivotTail.lean) gives the decay H⁻³⁶ at every dyadic level. |
| II796–799 | For 38 < p < 39 and 0 < η < (39−p)/(p−1), the same theorem gives a measurable majorant for every restriction and all nonnegative weights. [printed_moment](proof/PivotPrice.lean) yields the stated integral bound, absorbing log P into the power of P. The volume power is p−35 and the middle loss is (1+η)(p−1)−36. |
| II801 and II870 | The [physical selection](proof/PivotFamily.lean) is the original low-linear selection intersected with the pivot window. [Annular decay](proof/PivotSum.lean) and [pivot_summation](proof/PivotSummation.lean) give Lᵖ membership and dyadic summability of the larger norm of the positive and complex sums. |

The three accepted published inputs are cylindrical initial-band decomposition, finite connected covers and real semialgebraicity. The residual regular coefficient-volume estimate at II871–881, other quartic branches, later degree estimates and the final assembly remain separate. Human review is pending.

## Replay

The [source archive](Lean_Sources_Regular_D_Pivot_20261227.zip) includes 360 project modules, settings, hashes, logs, tests and audit evidence. The compiled checkpoint adds project objects, 952 pinned baseline objects and 56 overrides. Lean 4.19.0 uses mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

All 11 new modules compiled without warnings. The 22 explicit axiom checks used only propext, Classical.choice and Quot.sound. The [audit](audit/Audit.lean) checked 22 public entries, rechecked 40 local bodies and traversed 63,698 declarations. See the [kernel term hashes](audit/evidence/kernel-bodies.tsv).

Run the following from the extracted archive. The first command works on sources alone. The other commands require the compiled checkpoint and the pinned upstream inputs. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the package directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use an empty output directory. The new modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512. The independent audit uses lean -j1 -t0 -DElab.async=false Audit.lean. The replay script checks the imports, visited declarations and local kernel term hashes.
