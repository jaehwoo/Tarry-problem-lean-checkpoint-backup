# Global cubic integrability and planar volume estimates

26 December 2026 · Lean 4.19.0 · [Paper II](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L608-L716) · [Supplement](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_Supplement.tex#L639-L674) · [Previous checkpoint](https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/tree/c379ca42ae8194c65848d031277cc957a5582916/verification-20261226-cubic-planar)

[PaperII.CubicSum.cubic_smooth](proof/MeshCubic.lean) proves global Lᵖ membership and integrability of the p-th power of the modulus for the original coefficient measure, a smooth compactly supported amplitude and every real p > 18. The hypotheses PublishedRealSemialgebraicity and PublishedCompactLojasiewicz are explicit. There is no assumed mass, incidence, per-shape or annular estimate in this theorem. The cube conclusion at II716, other degrees and main theorem remain open. The manuscript was unchanged. Independent human review remains pending.

## Paper II

| Source | Proofs | Scope |
| --- | --- | --- |
| II608–622 | [actual_resource](proof/MeshMass.lean) | The full family at pitch θρ/2 satisfies the bound with T θ⁻⁹ Wₚ(D). The proof uses the actual coordinate comparison, allowing a factor of four. |
| II624–645 | [selection](proof/MeshSelected.lean), [fine groups](proof/MeshBins.lean), [jet windows](proof/MeshJetWindow.lean), [ordered axes](proof/MeshJetOrdered.lean), [differential](proof/MeshJetCoordinates.lean) | The same selected cores are disjoint across radius bins. Equality at the cubic cutoff uses the smaller linear range. The differential comparison preserves the ordered arrays and includes the physical orientation output. |
| II639–641 | [active count and moment](proof/MeshEstimate.lean), [scale bounds](proof/MeshPrice.lean), [two_regimes](proof/MeshTwo.lean), [addition](proof/MeshCombine.lean), [total_regime](proof/MeshTotal.lean) | For p ≥ 1, both classes and their sum use common exponents. With A the differential exponent, the K and log powers are (21 + 24A)(p − 1) + 3 and (12 + 24A)(p − 1). The combined moment loses at most 2ᵖ. The two published inputs enter through regular_hits. |
| II668–714 | [annular](proof/MeshAnnular.lean), [support](proof/MeshSmooth.lean), [summation](proof/MeshGlobal.lean), [conclusion](proof/MeshCubic.lean) | The large-radius Lᵖ norm decays as R to the power −(p−18)/(6p). Dyadic summation and the bounded ball give the global result. The argument applies directly for p ≥ 19 as well. |

The earlier comparison at II593 has not been independently checked in its sharper form. At II716 a quantitative bound in terms of fixed finite-order amplitude seminorms and the cube reduction are still needed.

## Supplement

[Localized area formula](proof/MeshCapArea.lean) · [Coordinate projections](proof/MeshCapBox.lean) · [Actual orbit maps and count](proof/MeshCapOrbit.lean)

At S506–525 and S643–673 each projected box has at most two linear coordinates. The volume price is the number of ordered choices of d distinct rows times N(2C)ᵈ K²/κ, for d = 3 on the full orbit and d = 2 on a fixed cap layer. Here κ is a determinant lower bound. N must uniformly bound the nonsingular preimages in every lift of one period, also uniformly over permitted layers. The proof of coupled_from_fibers derives the continuous estimates and uses the two published inputs on real semialgebraicity and the principal-minor criterion. It retains the separation, injectivity, range, margin, stopping and midpoint conditions. Uniform fiber counts on the rational charts and application to the containing frequency windows remain open. The packet and coupled-overlap arguments are incomplete.

## Audit and replay

The kernel audit checked 69 public theorem entries in 18 new modules, rechecked 156 local bodies and traversed 57,308 declarations. Replay pins 115 preceding modules, 401 historical project objects and 4,264 upstream objects.

The [audit](audit/Audit.lean) traverses declaration types and bodies, rejects placeholders, unsafe or partial mathematical dependencies and unsupported axioms, and rechecks local bodies in the kernel. The only axioms encountered were propext, Classical.choice and Quot.sound. External results are theorem hypotheses. The audit traversal uses a separate heartbeat setting. The proof modules use finite limits.

The source ZIP includes the present and preceding proof sources, historical source imports, compilation settings, axiom logs, manifests and audit evidence. Of the historical PaperILean inputs, five were rebuilt from the 14 November Third Portfolio (RankTwo, SmallCubic, CubicComplement, PointwiseFrameComparison and FrameComparisonWhole in order). For each the command was lean -j1 -t0 -o PaperILean/NAME.olean PaperILean/NAME.lean with the PaperII prefix and LEAN_NUM_THREADS=1. Three further original objects (Regularizer, CubicThresholds and EligibleDifferential) were restored from that portfolio. No new credit is taken for the historical proofs. The other compiled imports were reused.

Use the pinned Linux x86-64 compiler and mathlib package builds. Set PORTFOLIO_LEAN to the executable and PORTFOLIO_PACKAGES to the packages directory. The full archive supplies the pinned baseline, runtime overrides and all project objects. A source-only run needs the matching baseline and upstream objects in baseline.json and runtime.json. Each output directory must be empty.

```sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py source-rebuild
```

The first command checks the manifest, proof-source restrictions and regression tests. The second checks the compiled objects, runs the kernel audit again and compares all visited names and local body hashes. The last command recompiles the project modules against the pinned baseline. This checkpoint used the first two modes after compiling the new units.
