# Cubic tails and planar cutoffs

26 December 2026 · Lean 4.19.0 · [Paper II](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d71348906cf361c69f542ce735d0ab86f70f6211/Complete_Affine_Jets_II.tex#L603-L716) · [Supplement](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d71348906cf361c69f542ce735d0ab86f70f6211/Complete_Affine_Jets_Supplement.tex#L595-L718) · [Previous checkpoint](https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/tree/ad31cd3c525a7a38f3b31b1a4311996dee16460a/verification-20261226-adaptive)

The large-linear remainder now follows from the adaptive partition. The planar estimate uses the cutoffs of the saved physical reconstruction. Full verification of the lower-degree theorem and independent human review remain open. No manuscript changes were made.

## Paper II

| Source | Entry | Scope |
| --- | --- | --- |
| II624–635 | [grouped_eq](proof/CubicSumGroups.lean) | The two actual cutoff sums over coarse shapes agree with the grouped expression in the tail theorem. At the cubic threshold equality belongs to the lower class. |
| II648–665 | [resolved_linear_tail](proof/ResolvedTail.lean) | One family fixed before the amplitude and the phase gives Proposition 3.13 and the bound for every derivative order. The catalogue, selected set, pieces and physical weights agree. |
| II677–679 | [grouped_le_mass](proof/CubicSumMass.lean) | The selected integrals are dominated using the original fixed weights and the determinant comparison. |
| II681–683 | [shape_integral](proof/CubicSumTransfer.lean) | From the weighted mass and incidence bounds at II610 and II639, with the indicated integrability and measurability, the loss in the density transfer is at most 64 to the power p. |
| II688–698 | [short side](proof/CubicSumWindow.lean), [inverse frame](proof/CubicSumGrid.lean), [dyadic sum](proof/CubicSumShapes.lean), [small_linear](proof/CubicSumConclusion.lean) | For p greater than 18 the sum of the two classes is handled one class at a time. The estimate uses per-shape p-th moments as input. The dyadic argument permits ties and empty sums. |
| II703–714 | [orders](proof/AnnularOrder.lean), [Minkowski](proof/AnnularNorm.lean), [annular_of_shape_moments](proof/AnnularReduction.lean) | For 18 < p < 19 the conditional large-radius norm exponent is −(p−18)/(6p). The proof chooses the frequency exponent after the two polynomial losses, then chooses the integration-by-parts order. |

For the partition use the previous bounded sets U and X, with X containing the unit neighborhood of U. The amplitude is smooth with compact support in U. Take fixed C_X and C₀ at least 2, R at least 2, K sufficiently large, 0 < c_* ≤ 10⁻¹² and 0 < c₁ ≤ 10⁻²⁰. The proof of [uniform_total](proof/TailInputs.lean) keeps both jet terms in the trace estimate for every center in X. Their sum is bounded by 20. [tail_on_grid](proof/TailSelection.lean) constructs the required data including the derivative, radius and mass inequalities. No additional regularity or per-index bound is assumed by the resolved tail theorem.

[grouped_measurable](proof/CubicSumBorel.lean) verifies Borel measurability of the two actual sums. The final [annular_of_weighted_bounds](proof/AnnularWeighted.lean) puts the two outstanding inputs at II610 and II639 into one statement on the same grid. The missing estimates must hold for the actual fine meshes, measurable selectors and weights. The complete large-radius, bounded-region, global and cube conclusions remain open. This work does not check the sharper relative estimate in the proof at II593.

## Supplement

[retained_low_cutoffs](proof/RetainScale.lean) applies the saved scale estimate and [retained_cutoffs](proof/RetainResolved.lean) to the physical reconstruction at S370–396. With the lower radial condition R ≤ 1 + |ξ|, the upper bound |ξ| ≤ 2R and linear norm at most W R^β for β ≤ 2/3, the short side is at most (1 + 2D) R^(−1/3). The constant is fixed before R, β and ξ. At sufficiently large R, active low-linear jets belong to one retained half-open cell. On both the threefold and ninefold enlargements the relevant stopping lower bound is 1/8 and the ordered norms have a common upper bound. Long side 1/4 uses full stopping. The earlier physical reconstruction is reused without new credit.

[bounded_eccentricity](proof/OrbitBounded.lean) handles S607–617 with the stated lattice, physical range and midpoint stopping. [restricted_stopped_minor](proof/OrbitCapJacobian.lean) gives a nonsingular two-row minor for the actual restricted derivative at the cap, under the stated window and range assumptions and the two explicit inputs PublishedRealSemialgebraicity and PublishedPrincipalMinorCriterion. [cap_count_from_area](proof/OrbitLayerCount.lean) sums the signed long-coordinate layers.

[coupled_from_measure](proof/OrbitBounded.lean) yields a count bounded by L A K³/ζ³ for A ≥ 1 bounding the appropriate volume or restricted area over each lifted period in the eccentric regime. Its hypotheses include separation, injectivity, a physical range, window margins and the bounded-eccentricity midpoint test. The continuous orbit-volume and cap-area estimates, their instantiation for the containing frequency windows, and the complete packet and overlap arguments remain open.

## Audit and replay

The kernel audit of 27 modules covered 82 public theorem entries and 174 local bodies. It traversed 56,211 declarations. The replay uses 88 preceding modules, 393 compiled project imports and 4,264 runtime objects. The two external mathematical inputs above are explicit theorem hypotheses. The three permitted axioms were propext, Classical.choice and Quot.sound. The [audit](audit/Audit.lean) traverses the types and values of the new theorem entries, rejects placeholders and unsupported axioms, and checks local bodies in the kernel. The audit driver's traversal limit is separate from the finite compilation limits for the proofs.

The source ZIP contains the new proof modules, earlier project sources, the recovered historical sources used as imports, dependency manifests, logs, tests and audit evidence. The full project archive also includes the matching compiled baseline and runtime overrides. The Paper I imports were reused as pinned objects. They were not rebuilt in this run. The historical sources have their original compiler settings. Only the proofs listed in order.txt receive credit in this checkpoint.

Use Python 3.11 or later. Run the integrity and regression tests from the extracted directory.

```sh
python3 replay.py --verify-only
```

For a source build use the recorded Linux x86-64 Lean toolchain and Lake revisions. Set PORTFOLIO_LEAN to the Lean executable and PORTFOLIO_PACKAGES to the packages folder containing the compiled mathlib and package dependencies. Supply a new output directory. The source archive requires the matching PaperILean baseline and runtime objects identified by baseline.json and runtime.json. The full archive provides the baseline and overrides in their expected locations. The initial replay used a different build of Mathlib.ModelTheory.Algebra.Ring.Definability. Both runs passed the kernel check, but the imported auxiliary names differed. The corrected manifest pins the object used for the proofs and the replay requires equality of all visited declaration names and local body hashes.

```sh
python3 replay.py build-run
```

The --inputs-only mode checks the compiler, upstream and baseline. The --objects mode instead accepts directories of hash-matched compiled project modules and reruns the kernel audit. The replay checks the full declaration list, local body hashes, module list and counts. A typical proof command and the separate audit command are

```sh
lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512 -o ResolvedTail.olean ResolvedTail.lean
lean -j1 -t0 -DElab.async=false Audit.lean
```
