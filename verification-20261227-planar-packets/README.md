# Affine frequency decomposition and lower degrees

27 December 2026 · Lean 4.19.0 · [Machine-readable status](status.json) · [Verification report](Tarry_Planar_Packets_Verification_20261227.pdf)

## Supplement

[GeneralOverlap](proof/GeneralOverlap.lean) proves the center–frame count of S595–602 for products of coordinate intervals under the stated physical bounds, stopping condition and angular and lattice hypotheses. It assumes real semialgebraicity and the principal-minor criterion. For K ≥ 2 and 0 < ζ ≤ 1 the bound is D K^E₀ / ζ³. Both constants are uniform in the scales. The midpoint retains the first cubic block. The full stopping branch includes δ/τ = 1/4.

[PlanarDecomposition](proof/PlanarDecomposition.lean) proves the combined S118–146 statement with the two published hypotheses and no additional counting or geometry premise. For each fixed logarithm parameter C_X ≥ 2, cell diameter target ε > 0 and cutoff coefficient W ≥ 1 it selects one grid and Borel family. The type list uses actual axes and retained cells. [WindowBounds](proof/WindowBounds.lean) gives the scale bounds, O(L_R²) types, O(L_R⁴ τ⁻¹ V⁻¹) states per type, raw coefficient volume O(K² V⁻¹⁰) and overlap O_β(K^E). The lower constant is κ/2 in this convention. The exponent E is fixed before 0 < β < 1/1000.

[WindowIdentity](proof/WindowIdentity.lean) supplies the actual masked sum and the identity for fine refinements. The inner masks use half-open cells. The containing windows use closed enlargements. The linear cutoff retains equality. [PacketFamiliesUniform](proof/PacketFamiliesUniform.lean) gives all error orders m with a common lower radius. At each order the error is at most C U R^(−m), where U controls derivatives through n+2 for a suitable n > 2m/β. [PacketTrivial](proof/PacketTrivial.lean) also gives the size bound from zeroth-order control. These reconstruction results do not use the two published overlap inputs.

## Paper II

[SharpCover](proof/SharpCover.lean) proves the relative estimate at II593 on the same adaptive mesh as Proposition 3.13. Before rounding, the constants for the regularized tensor norm and its reciprocal radius are 1134 and 2268 times the precision. This includes a vanishing top tensor.

[LowDegrees](proof/LowDegrees.lean) assembles both directions of II86–92 for degrees two and three. The cube thresholds are 8 and 18, with divergence at equality. The smooth upper estimates are uniform on each fixed compact support. The necessity proof uses the published DLMF monomial formula. The quadratic upper bound uses the stated Mockenhaupt result and the cubic one uses real semialgebraicity and compact Łojasiewicz.

[LowMargins](proof/LowMargins.lean) verifies the ten numerical ranges and the three quartic powers at II5116–5136 and II5181–5185. [LowPhysical](proof/LowPhysical.lean) gives the conditional final deduction at II5188. In two_thirteen_reduction the admissible η(k,n) are chosen before the arrays of powers, and these arrays precede the physical families. One must prove physicalIncidence on those families at the prescribed exponents tending to each threshold. It allows a constant for each compact support, uniform in the radius, dyadic shape and weights. The middle-side loss is q−36 for degree four and zero for higher degrees.

**Open.** Establish the remaining geometric estimates and actual incidence for degrees 4–13. The final deduction uses this internal hypothesis in addition to the four published inputs listed above. Neither the full Paper II theorem nor the entire Supplement is certified here. No changes to the manuscripts. Independent human review is pending.

## Audit and replay

The audit checked 79 public entries from 31 compiled modules, rechecked 255 local bodies and traversed 60,822 declarations. The archive pins 153 preceding modules, 515 historical project objects and 4,265 upstream objects. A first aggregate build exposed a collision between two modules called PhysicalFrame. The new one is now WindowFrame. The affected proofs were rebuilt, with disjoint module names enforced in the replay.

LowQuadratic rebuilds the 14 November Third Portfolio proof under a new module name with an axiom query. It receives no new proof credit. The six restored planar import pairs are documented in history/planar-objects.sha256 in the source ZIP. The archive also lists the baseline matches with the 20 December manifest. These include NecessityAssembly, UpperStrip and MainAssemblyDecember.

The [audit](audit/Audit.lean) traverses declaration types and bodies, checks the local kernel terms and rejects placeholders, unsafe or partial mathematical dependencies and unsupported axioms. Only propext, Classical.choice and Quot.sound were encountered. The published inputs are hypotheses. Each proof module used the following command with one thread. The audit traversal has a separate heartbeat setting.

```sh
lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512 -o NAME.olean NAME.lean
lean -j1 -t0 -DElab.async=false Audit.lean
```

The [source ZIP](Lean_Sources_Planar_Packets_20261227.zip) contains the proof sources, selected historical sources, settings, compilation logs, manifests, tests and audit evidence. The full archive additionally contains the baseline, runtime overrides and project objects.
Use the pinned Linux x86-64 compiler and mathlib package builds. Set PORTFOLIO_LEAN to the executable and PORTFOLIO_PACKAGES to the packages directory. The full archive supplies the pinned baseline, runtime overrides and all project objects. A source-only run needs the matching baseline and upstream objects in baseline.json and runtime.json. Each output directory must be empty.

```sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py source-rebuild
```

The first command checks the manifest, proof-source restrictions and regression tests. The second checks the compiled objects, runs the kernel audit again and compares all visited names and local body hashes. The last command recompiles the project modules against the pinned baseline. This checkpoint used the first two modes after compiling the new units.
