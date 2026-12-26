# Paper II and Supplement · 26 December 2026

[Verification report (PDF)](Tarry_Paper_II_and_Supplement_Verification_20261226.pdf) · [Browse Lean sources](proof/) · [Sources, logs and audit drivers](Tarry_Lean_Sources_20261226.zip) · [Statement inventory](status.json)

These are partial AI-assisted checks of the three-dimensional Tarry project. The source texts are fixed at [5acce5ab](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/tree/5acce5abdae9d78599684a3a58b3a88cd7943b77). The lower-degree main theorem and the full Supplement remain open in Lean. Independent human verification is incomplete.

| Manuscript | Checked conclusion | Inputs and remaining work |
| --- | --- | --- |
| II487–494 | [Uniform local frame neighborhoods](proof/StateNeighborhoods.lean), disjoint thickening and [choice of six rows](proof/FinalProjection.lean) | Uses the normalized differential displayed in the paper and H ≥ 1 as in II507. The [single-chart calculation](proof/QBridge.lean) gives the determinant product. Its identification with the projected derivative and the II520 upper volume estimate remain open. |
| II535–547 | [Pointwise and integrated weighted estimates](proof/WeightedEstimate.lean) for all real p ≥ 1 | Requires the per-bin II511 bound, mesh estimate and fixed-window hypotheses. |
| II648–654 | [Grouped adaptive tail](proof/ResolutionTail.lean) at the claimed scale | Requires the earlier minimizing-jet and adaptive partition properties, including the mass bound. |
| S118–147 and S595–602 | [Masked reconstruction](proof/PacketReconstruction.lean), [stopped-orbit minors](proof/PacketOrbit.lean) and [below-cap](proof/PacketBound.lean) and [per-layer](proof/PacketLayer.lean) counts | The retained family, cutoffs and margins, continuous orbit estimates, bounded eccentricity and full overlap still require proof. |
| S835–853 | [All ten explicit minors](proof/ExplicitMinors.lean), exponent sums and quantitative stability | The rate-window assumptions and normalized models are explicit. This is a finite part of the sampling argument. |
| S1440–1455 and S1583–1617 | [Factor table, ordered determinant and root multiplicity](proof/NineBridge.lean) | The determinant proof is inherited. The multiplicity bound now applies to all complex roots. The modular diagnostics were run separately. |

## Scope of the checks

Lean 4.19.0 used one worker with 200,000 heartbeats and recursion depth 512 per mathematical declaration. See [the audit summaries](evidence/) and the [source and object hashes](modules.json). Reachable theorem dependencies used only propext, Classical.choice and Quot.sound. Published mathematical statements enter through explicit hypotheses. Reusing earlier proofs adds no new credit for them. No fresh build of the entire historical corpus is claimed.

## Inspecting the release

Run `sha256sum -c SHA256SUMS` from this directory. The ZIP has a separate checksum list. After extracting it, run `python3 certificates/exact.py` and `python3 certificates/matchsource.py` with Python 3.12 and SymPy 1.14.0. The scripts reconstruct the signed degree-nine determinant, check the degree-four table and compare the row selections with the fixed Supplement. These exact calculations are independent of the Lean checks.

The ZIP contains the source modules, mathematical build logs and audit drivers. It omits compiled objects. A Lean replay requires the pinned package dependencies and the historical PaperILean imports listed by audit group in `evidence/`. With those imports on LEAN_PATH, compile the files in [order.txt](order.txt) and [packets.txt](packets.txt) from inside `proof/` with `lean -j1 -t0 -DmaxHeartbeats=200000 -DmaxRecDepth=512 -o M.olean M.lean`. Include the output directory on LEAN_PATH. To reduce memory use for the degree-four coefficient files, run one compiler at a time with `-DElab.async=false`. The packet audit and the other audit drivers write to their own evidence subdirectories. The module OrderPi is from the pinned Mathlib source under [Apache 2.0](LICENSE-Mathlib).
