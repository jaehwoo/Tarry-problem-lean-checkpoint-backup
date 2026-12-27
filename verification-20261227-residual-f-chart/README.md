# Paper II · Residual regular pieces and the small-D chart

**27 December 2026.** [Verification report](Tarry_Residual_F_Chart_Verification_20261227.pdf) · [Paper II, lines 871–945](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L871-L945) · [Supplement, lines 833–911](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_Supplement.tex#L833-L911)

The count in II873, length range and multiplicity in II878–880 and regrouping of original weights are verified under the three accepted published inputs. **The coefficient-volume estimate in II877 remains open.** No whole theorem is credited. The manuscripts are unchanged.

## Results in the original coordinates

* [FAssignment](proof/FAssignment.lean) proves the catalogue result for the actual common preparation. At the domain threshold the fifth singular value has a closed lower bound, while the sixth singular value and the minimum singular value after deleting D have strict upper bounds. The resulting modes omit Tz, A or Ty. The A omission is the significant-A subcase of Step 2. The count is at most P^C Λ H. The cutoff uses d₂ and the simultaneous multiplicity at a fixed level uses d₁. The regrouping theorem accepts arbitrary additive weights.
* [FOriginal](proof/FOriginal.lean) recovers the original coefficient window, selected correction and signed f levels for each RQ representative in the Tz part. [FBody](proof/FBody.lean) and [FGauge](proof/FGauge.lean) give the moving-frame equations at I1563–1569 on the rescaled slot. The corrected path starts with f equal to zero. The tuple uses the unchanged original label as its first sample.
* [FChecks](proof/FChecks.lean) and [FGain](proof/FGain.lean) verify the four 34 by 34 minors, model-specific row sets, absolute determinants and dilations in II895–902. With the row order printed in the Supplement and columns ordered by total degree then lexicographically, rational elimination gives signs −, −, +, +. Three signs differ from the display in Paper II. Supplement 833–843 uses absolute values, so a reordering leaves the estimates unchanged. [FBlocks](proof/FBlocks.lean), [FUniform](proof/FUniform.lean) and [FFraction](proof/FFraction.lean) verify the graded invariances, stability margins and order of the parabolic choices.
* [FSlice](proof/FSlice.lean) and [FOrdered](proof/FOrdered.lean) build fixed-f nets from the specified coordinate boxes. The shared anchor is charged once. The five-state test uses four additional nodes and the four-state test uses three. [FCost](proof/FCost.lean) takes both bounds on the same event before applying [the seven dyadic estimates](proof/FBranches.lean).
* [FGeometry](proof/FGeometry.lean) proves the conditional small-D bound with exponent −657/17. The hypotheses in SectionCover require a finite cover of the exact event with the indicated regimes and multiplicity. Each member needs fixed levels, a box, a window, closeness to normalized model states after dilation and bounded frame comparisons. The scale inequalities compare the dilation gains and box widths with the branch parameters. The conclusion follows by constructing the nets, applying the coefficient-volume theorem and summing. No coefficient-volume estimate for that event is a hypothesis.
* [FTail](proof/FTail.lean) bounds short levels directly. For long levels the reduction leaves the A and Ty measures explicit. The next task is to derive SectionCover uniformly for the selected long Tz sections from the stopped rates, including significance, freezing and comparison losses. Steps 2 and 3 start at II947 and II975. Human review remains pending.

The only published inputs to the catalogue theorem are PublishedCylindricalInitialBandDecomposition, PublishedFiniteConnectedCover and PublishedRealSemialgebraicity, all explicit hypotheses.
## Replay

The [source archive](Lean_Sources_Residual_F_Chart_20261227.zip) includes 388 project modules, settings, hashes, logs, tests and audit evidence. The compiled checkpoint adds project objects, 952 pinned baseline objects and 56 overrides. Lean 4.19.0 uses mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

All 28 new modules compiled without warnings. The 155 explicit axiom queries found no dependencies beyond propext, Classical.choice and Quot.sound. The [audit](audit/Audit.lean) checked 181 public entries, rechecked 993 local bodies and traversed 53,964 declarations. See the [kernel term hashes](audit/evidence/kernel-bodies.tsv).

Run the following from the extracted archive. The first command works on sources alone. The other commands require the compiled checkpoint and the pinned upstream inputs. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the package directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use an empty output directory. The new modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512. The independent audit uses lean -j1 -t0 -DElab.async=false Audit.lean. The replay script checks the imports, visited declarations and local kernel term hashes.
