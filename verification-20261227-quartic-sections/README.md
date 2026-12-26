# Paper II · Quartic regular assignments and surface estimates

27 December 2026 · [Paper II, lines 5132–5172](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L5132-L5172) · [Verification report](Tarry_Quartic_Sections_Verification_20261227.pdf) · [Status](status.json)

## Regular pieces on the physical catalogue

[CurveActual](proof/CurveActual.lean) and [CurveCatalogue](proof/CurveCatalogue.lean) use the chart assignment from Paper I, Lemma 4.3. For the stopped labels with fifth singular value at least P⁻ᵃ, there is a unique received piece. On the prepared fine affine catalogue with 0 < θ ≤ 1 and P ≥ 2, the same pieces carry the label count PᶜΛH, the multiplicity per level and the middle-side cutoff H ≤ Pᶜ/d₂. The exponents precede the physical family. This uses the published cylindrical initial-band, finite connected-cover and real semialgebraicity inputs. The cutoff applies for k ≥ 2. The incidence argument here uses k = 4.

[CurveSlot](proof/CurveSlot.lean) takes the stopped state and velocity at a corrected point of a received piece. [CurveComparison](proof/CurveComparison.lean) compares the three physical singular values, and [CurvePoint](proof/CurvePoint.lean) applies Paper I, I3247–3254. An interval proof with explicit derivative, transport, packing and closed endpoints is also included in [CurveLength](proof/CurveLength.lean) and [CurvePieceCount](proof/CurvePieceCount.lean).

[CurveAnchor](proof/CurveAnchor.lean) and [CurveTails](proof/CurveTails.lean) control the change to the original coefficient frame at a fixed label by 8^χₖ. [QuarticReceive](proof/QuarticReceive.lean) and [QuarticSlots](proof/QuarticSlots.lean) turn the exact assigned events into the incidence input. [QuarticLog](proof/QuarticLog.lean) carries the logarithm allowed at II875–878 without changing the physical selection.

## Surface calculations and conditional conclusion

[QuarticFullDet](proof/QuarticFullDet.lean) proves the two scalar determinant identities in II2831–2853 for the full 24-row matrices, allowing the degree-three correction support. [QuarticProducts](proof/QuarticProducts.lean) and [QuarticCosts](proof/QuarticCosts.lean) check the row products and scaling arithmetic. [QuarticCells](proof/QuarticCells.lean) and [QuarticExhaustion](proof/QuarticExhaustion.lean) prove the selection and summation from prepared cells and the individual coefficient bounds. [QuarticWidth](proof/QuarticWidth.lean) passes from a common cover with counts by width to ordinary incidence.

For p > 38, η > 0 and q = (1+η)(p−1) < 38, [QuarticCatalogue](proof/QuarticCatalogue.lean) gives the moment estimate in one bin of the prepared catalogue, for any selected subcollection, with loss d₂^(−(q−36)). It assumes the fixed RQ event bounds and the surface cover with its coefficient certificates. [QuarticSampled](proof/QuarticSampled.lean) replaces the first input by explicit [long-level sampling and net costs](proof/CurveNet.lean). Short levels use the bounded window. The nets may vary with the label and level. Their total cost must be bounded uniformly.

The long-level charts and costs, identification of the moving Jacobian, actual surface covers, good-area estimates, and individual original-anchor bounds remain open. The remaining degree arguments, including the positive sextic bands on the actual families, and the main theorem are incomplete. No manuscript was edited. Human review remains pending.

## Reproduction

The [source archive](Lean_Sources_Quartic_Sections_20261227.zip) includes proof sources, logs, tests, settings, dependency hashes, the kernel audit and replay driver. The compiled archive also contains the 251 project objects, 945 baseline objects and 56 overrides. It requires the pinned Lean 4.19.0 Linux x86-64 compiler and the remaining mathlib package builds. Set PORTFOLIO_LEAN to the compiler and PORTFOLIO_PACKAGES to the packages directory. Use a fresh output directory for each run.

```sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
```

The last two commands require the matching objects. The new modules were compiled individually with lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512 and the recorded import path. The audit ran with lean -j1 -t0 -DElab.async=false Audit.lean. See [closure summary](audit/evidence/closure-summary.txt) and [body hashes](audit/evidence/kernel-bodies.tsv). The 32 compiled objects from the preceding physical-incidence checkpoint were rebuilt. All hashes matched and the recovered archive passed replay with its original digest.
