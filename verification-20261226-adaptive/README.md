# Paper II · Weighted estimates and the adaptive partition

26 December 2026 · Lean 4.19.0 · [Manuscript](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/46ffd43b3fe2c3d8b711971b8c921528f9b44763/Complete_Affine_Jets_II.tex#L527-L599) · [Previous checkpoint](https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/tree/ad4a205e4eaf323b3e477ace70fc6d3575f131b7/verification-20261226-regular)

**Proposition 3.12** now uses a single realized cubic jet. **Proposition 3.13** constructs a finite catalogue before the phase is chosen. A single measurable selection gives all four conclusions. The manuscript is unchanged. Independent human review remains pending.

## Scope of the proofs

| Manuscript | Lean entry | Conclusion |
| --- | --- | --- |
| II157–166 | [cubicArray_norms](proof/CubicArrays.lean) and [cubicArray_realizes](proof/CubicEvaluation.lean) | The linear vector and the symmetric Hessian and cubic arrays realize the phase difference with its Taylor factors. Ordered indices give the Hilbert–Schmidt norms, including repeated indices. |
| II527–550 | [window_of_realizes and weighted_subincidence](proof/WeightedSubincidence.lean) | An individual upper bound M for both higher norms supplies the sum bound 2M. The pointwise estimate and the integral estimate for all real p ≥ 1 follow without a separate coefficient-window premise. |
| II559–577 | [adaptive_partition](proof/AdaptivePartition.lean) and [Resolution](proof/AdaptiveResolution.lean) | A coefficient-independent family with logarithmically many radius bins, Borel membership, relative frame and radius bounds, a positive smooth partition, bounded overlap, mass and scaled derivatives. |
| II580–593 | [Grid](proof/AdaptiveCatalogue.lean), [make_grid](proof/AdaptiveMesh.lean), [cover_by_passing_cores](proof/AdaptiveCover.lean) and [closed_passes](proof/AdaptiveContinuous.lean) | The same orientation nets serve all bins. Local continuous minimizing representatives and orthogonal invariance give closed tests. |
| II595–599 | [Selection](proof/AdaptiveSelection.lean), [pieces](proof/AdaptivePieces.lean), [packing](proof/AdaptivePacking.lean) and [construction](proof/AdaptiveConstruction.lean) | The retained disjoint cores control the denominator on U. All pieces are jointly measurable and vanish off U. Their absolute values sum to the absolute value of the amplitude. |

For Proposition 3.12 the constant bounding centers and fine sides and the higher-jet cap are fixed in advance. The latter is denoted K in the Lean statement and is independent of the frequency parameter. The mesh size, separation, label shape, measurable subclasses, bump bounds and either regularity criterion from Lemma 3.11 remain hypotheses. The scale condition is 0 < cϑ r_min ≤ 1, with H ≥ 1 and 0 < σ ≤ 1. The theorem does not construct those subclasses for the lower-degree proof.

For Proposition 3.13 take bounded U, a bounded enlargement X containing the unit neighborhood of U, and a smooth compactly supported amplitude supported in U. The theorem uses the regularization at II228 with R ≥ 2, fixed C_X and C₀ at least 2 and sufficiently large K. The choices 0 < c_* ≤ 10⁻¹² and 0 < c₁ ≤ 10⁻²⁰ suffice. Halving from the upper endpoint gives a radius r in [ρ,2ρ]. The frame test uses 14ϑ. The movement estimate uses a fixed factor 5832 for the exact radius and 2 × 5832 for the rounded test. This proves the comparison needed at II590. It leaves the sharper relative O(ϑ) estimate on η + ‖C‖ in the prose at II593 unchecked. The bounds on scaled derivatives apply to each selected piece for every order. Unselected pieces vanish.

[RecoveredComparison](proof/RecoveredComparison.lean) reuses the 14 November comparison proof. Its imports were reduced, four regularizer declarations included directly and selected estimates made public. The two original file digests are in status.json. No new manuscript credit is assigned to this recovery.

The earlier adaptive-tail theorem still needs an explicit Lean application to these data, including the minimizing-jet bound on the enlarged center set. The Supplement's retained cutoffs, continuous orbit-volume and cap-area estimates, coupled overlap, further degree arguments and the main theorem remain open.

## Verification and replay

The kernel audit covered 103 public theorem entries, rechecked 214 local bodies and traversed 53,326 declarations. The only axioms were propext, Classical.choice and Quot.sound. The checks cover the 26 modules listed in order.txt. The 48 preceding project modules were matched by digest. The Paper I baseline was loaded as 259 pinned objects. The baseline was not rebuilt here. The [audit driver](audit/Audit.lean) follows type and value dependencies and rechecks local bodies. The audit driver has its own traversal budget. Proof modules have finite budgets in settings.json.

Extract the source ZIP to obtain the replay driver, earlier sources, logs, digests, tests and complete audit evidence. Run the integrity and regression checks with Python 3.11 or later.

```sh
python3 replay.py --verify-only
```

To rebuild, install the pinned Linux x86-64 Lean toolchain and the revisions in lake-manifest.json. Set PORTFOLIO_LEAN to the Lean executable and PORTFOLIO_PACKAGES to the directory containing mathlib and its dependencies. The full archive includes the historical PaperILean baseline and the 19 runtime overrides. For the source ZIP, provide the matching baseline using --baseline and follow recovery/README.md for the runtime. Supply a new output directory.

```sh
python3 replay.py build-run
```

To check the runtime only, add --inputs-only. To re-audit previously compiled objects, use --objects followed by the directories containing exactly matching module objects. Typical compilation and audit commands, with the pinned LEAN_PATH in scope, are

```sh
lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=200000 -DmaxRecDepth=512 -o WeightedSubincidence.olean WeightedSubincidence.lean
lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512 -o AdaptivePartition.olean AdaptivePartition.lean
lean -j1 -t0 -DElab.async=false Audit.lean
```
