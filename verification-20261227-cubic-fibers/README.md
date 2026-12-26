# Cubic amplitudes, the cube and rational fibers

27 December 2026 · Lean 4.19.0 · [Machine-readable status](status.json) · [Verification report](Tarry_Cubic_Fibers_Verification_20261227.pdf)

## Paper II

[All three cubic conclusions](proof/CubicMoment.lean) · [Finite-order control](proof/CubicUniform.lean) · [Cube reduction](proof/CubicCube.lean)

At II206–216 and II703–716, PaperII.CubicSum.cubic_theorem proves smooth and cube integrability for every finite real p > 18, and the annular p-th moment bound with exponent (p−18)/6 at every R ≥ 2. The two published inputs remain explicit hypotheses, PublishedRealSemialgebraicity and PublishedCompactLojasiewicz. For p ≥ 19 the proof uses the same estimates directly.

The [uniform annular bound](proof/UnitCubic.lean) chooses an order N, constant and lower radius before the amplitude. It uses the [fixed-order tail](proof/UnitTail.lean), [unit incidence](proof/UnitIncidence.lean) and [mass estimate](proof/UnitMass.lean). On any fixed compact support this gives the original SmoothUniformBound 3 p, including the zero amplitude. The dyadic cube reduction from Paper I uses the smooth result and p > χ₃ = 15. The sharper intermediate comparison at II593 is a separate unchecked detail. This checkpoint leaves the manuscripts unchanged.

## Supplement

[Sharp count](proof/FiberRootSharp.lean) · [Rational volume](proof/FiberVolume.lean) · [Charts](proof/FiberChart.lean) · [Continuous estimates and coupled count](proof/FiberCoupled.lean)

S506–525 now includes a proof of the D^k bound with no external Bézout hypothesis. Each selected finite collection of regular roots persists under a common perturbation. On a space of polynomials of bounded total degree, a [finite spectrum argument](proof/FiberSpectrum.lean) and interpolation give the bound. The separate higher-degree perturbation in [FiberRoot](proof/FiberRoot.lean) gives the weaker (D+1)^k estimate and supplies the persistence lemmas. The volume proof only requires nonvanishing denominators on the open domain and allows singular components elsewhere in the fiber.

At S645–673 the full and restricted rotated jet maps have cleared degree at most nine. Two angular charts give upper bounds of 1,458 regular preimages on a closed full period and 162 per fixed cap layer. The physical angular endpoints may have the same image. No global injectivity is used.

The resulting estimate L K^A/ζ³ retains PublishedRealSemialgebraicity and PublishedPrincipalMinorCriterion, separation, injectivity, physical range, window margin, stopping and midpoint assumptions. The application to actual frequency windows, coupled overlap, packet reconstruction, the remaining degree arguments and main-theorem assembly are open. Human review is incomplete.

## Audit and replay

The kernel audit checked 67 public entries in 20 new modules, rechecked 115 local bodies and traversed 58,081 declarations. Replay pins 133 preceding modules, 427 historical project objects and 4,264 upstream objects. The 26 added historical imports for cube scaling and normalization match both source and object hashes in the archived Seventh Compiled Project Cache manifest. The archive includes these matched sources and history/cube-imports.json.

The [audit](audit/Audit.lean) traverses declaration types and bodies, rejects placeholders, unsafe or partial mathematical dependencies and unsupported axioms, and rechecks local bodies in the kernel. The only axioms encountered were propext, Classical.choice and Quot.sound. External results are theorem hypotheses. The audit traversal uses a separate heartbeat setting. The proof modules use finite limits.

The source ZIP includes the present and preceding proof sources, historical source imports, compilation settings, axiom logs, manifests and audit evidence. Of the historical PaperILean inputs, five were rebuilt from the 14 November Third Portfolio (RankTwo, SmallCubic, CubicComplement, PointwiseFrameComparison and FrameComparisonWhole in order). For each the command was lean -j1 -t0 -o PaperILean/NAME.olean PaperILean/NAME.lean with the PaperII prefix and LEAN_NUM_THREADS=1. Three further original objects (Regularizer, CubicThresholds and EligibleDifferential) were restored from that portfolio. No new credit is taken for the historical proofs. The other compiled imports were reused.

Use the pinned Linux x86-64 compiler and mathlib package builds. Set PORTFOLIO_LEAN to the executable and PORTFOLIO_PACKAGES to the packages directory. The full archive supplies the pinned baseline, runtime overrides and all project objects. A source-only run needs the matching baseline and upstream objects in baseline.json and runtime.json. Each output directory must be empty.

```sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py source-rebuild
```

The first command checks the manifest, proof-source restrictions and regression tests. The second checks the compiled objects, runs the kernel audit again and compares all visited names and local body hashes. The last command recompiles the project modules against the pinned baseline. This checkpoint used the first two modes after compiling the new units.
