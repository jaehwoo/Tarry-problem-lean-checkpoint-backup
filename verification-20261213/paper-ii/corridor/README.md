# Paper II corridor comparison in backward time

This standalone package checks the integral estimate in part (i) of `low:6:og:corridor`, line 4423 of *Three-dimensional Tarry’s problem*, Paper II. `Corridor.lean` proves the statement for any real endpoints using mathlib alone. `ProjectBridge.lean` instantiates it using the project's elapsed-time characteristic family, signed seed residual, and flux. [November 21 correction](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/commit/783c1a8e66aaeee3b6f6073480d61538fc78d197) · [Statement and proof, lines 4416–4435](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/783c1a8e66aaeee3b6f6073480d61538fc78d197/Complete_Affine_Jets_II.tex#L4416-L4435).

## Recheck with mathlib alone

From the unpacked directory, use Lean 4.19.0 with Lake, Git, and Python 3.9 or later. With elan, the included `lean-toolchain` selects the compiler. Lake reads the included `lake-manifest.json`. The first command obtains the dependencies and their compiled cache on a new machine.

```sh
lake exe cache get
python3 verify.py
```

The script checks the toolchain version and all nine dependency revisions. It compiles the obstruction examples, the proof, and its audit. The expected last line is `PASS. 13 new declarations audited in fresh builds.` The complete manuscript-shaped statement in this run is `PaperII.Corridor.comparison_of_variation`.

## Recheck against the project's declarations

Use the same directory and mathlib installation. Supply the exact `Paper_I_Collar_Lean_Replay.zip` from the public checkpoint release. The full run imports the original project declarations, recompiles every new source in a temporary directory, and checks the axiom report for every new named definition and theorem. [Published dependency](https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/releases/tag/collar-replay-20261121).

```sh
curl -fL -o ../Paper_I_Collar_Lean_Replay.zip https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/releases/download/collar-replay-20261121/Paper_I_Collar_Lean_Replay.zip
python3 verify.py --project-archive ../Paper_I_Collar_Lean_Replay.zip
```

The dependency download is 257,609,922 bytes. The script checks its published SHA-256, `38986e227e918049298bb32b6090f6fccfcd3e9de1f47f10a3d48cc876fefe5c`, and all 1,879 inherited object hashes. The last line is `PASS. 21 new declarations audited in fresh builds.` Each of the 21 reported exactly `propext`, `Classical.choice`, and `Quot.sound`. Each compiler invocation used `-DwarningAsError=true` and exited 0. The recorded runs used Linux x86-64, Lean commit `6caaee842e94`, and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The project release provides precompiled dependencies for the bridge. The distribution contains the source for every new declaration.

## Statements and hypotheses

All names below lie in `PaperII.Corridor`. Write `U = Set.uIcc z₀ z`, the closed interval with sorted endpoints. `SegmentIn E Φ z τ a` means `(Φ s τ a, s) ∈ E` for every `s ∈ Set.uIcc τ z`. Set `J τ = deriv (Φ z τ) (γ τ)`. The norm bound comes from an actual `HasDerivAt` on each contained intermediate characteristic.

| Declaration | Inputs and conclusion |
| --- | --- |
| `abs_weighted_integral_le` | Interval integrability of `α` and `J * α`, and `abs (J τ) ≤ K₀` on `U`. Bounds the absolute oriented integral by `K₀` times the increasing-endpoint integral of `abs ∘ α`. |
| `comparison_of_variation` | Containment of every intermediate seed trajectory, its conditional transverse derivative bound, interval integrability of both integrands, and the signed identity at line 4431. Produces the printed left-hand side `abs (Φ z z₀ (γ z₀) - γ z)` and the corrected right-hand side. |
| `contained_seed_data` | Normalized `DirectedSolution` for every intermediate seed, `ContinuousOn γ U`, `ContinuousOn d E`, and the residual cap `abs (transverseResidual γ d τ) ≤ h` on `U`. Derives whole-segment containment and residual integrability. |
| `comparison_in_project` | The inputs of `contained_seed_data`, the transverse Jacobian hypothesis, and line 4431 as an ordinary integral identity, including integrability of `J * α`. Returns the bound with the project's `flux` at sorted endpoints. |
| `comparison_in_project_of_derivative` | The same geometric and rate inputs, continuity of `G τ = Φ z τ (γ τ)` on `U`, and `HasDerivAt G (J τ * α τ) τ` throughout its interior. Derives both integrability facts and the variation identity by the fundamental theorem of calculus, then gives the same bound. |

The coordinate order is `(y,z)`. The conversion to final height is `atHeight F s τ a = F (a, τ) (s - τ)`. At height `τ`, the initial horizontal point is `γ τ`. The contained time interval for its solution is `Icc (min 0 (z - τ)) (max 0 (z - τ))`; direction parameter `1` means its height is `τ + t`, including negative elapsed times. The other two project definitions are `transverseResidual γ d τ = deriv γ τ - d (γ τ, τ)` and `flux α a b = ∫ τ in a..b, |α τ|`.

## Regressions and remaining interface

With `d = 0`, `F (a,τ) t = a`, and `γ τ = τ`, the signed integral is `z - z₀` and the displacement magnitude is `|z - z₀|`. `Obstruction.lean` checks the old display fails for every strict backward step, including `1 → 0`, and the corrected unit-step bound is sharp. `ProjectTests.lean` exercises the actual project comparison in forward, backward, and equal time. The backward example goes through the differentiated moving-seed identity. The equal-time integral is also checked for arbitrary scalar integrands.

For a particular Paper II corridor, an application must exhibit the actual contained family and its transverse bound and supply line 4431 or the indicated continuity and moving-seed derivative. The November 13 Paper II portfolio verifies five other statements. The existing Paper I projection theorem assumes a common symmetric flow window and a rate-smallness condition `(P ^ C * δ) * (2 * m) ≤ log 2`. A general instantiation for Paper II's contained band intervals remains open in this package. The first-exit time and offset-containment assertion in part (i), and the projection and area estimates in part (ii), have separate proofs. [Paper II portfolio](https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/tree/e95d565adfff1f7a2aaa52815a5b15dac42f08bd/verification-20261113-paper-ii-portfolio) · [Paper I projection theorem, lines 53–63](https://github.com/jaehwoo/Tarry-problem-lean-checkpoint-backup/blob/e95d565adfff1f7a2aaa52815a5b15dac42f08bd/verification-20261121-collar/Revision/Projection.lean#L53-L63).

`evidence/core-replay.txt` and `evidence/full-replay.txt` are the compiler transcripts, including each `#print axioms` result. `AuditCore.lean` and `AuditProject.lean` specify the declarations audited. `SHA256SUMS` identifies the sources, report, and recorded evidence in this distribution.
