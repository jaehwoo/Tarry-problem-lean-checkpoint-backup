# Paper II · Physical incidence in degrees 4–13

27 December 2026 · [Manuscript, II5132–5172](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L5132-L5172) · [Verification report](Tarry_Physical_Incidence_Verification_20261227.pdf) · [Declaration index](status.json)

## Verified range

[AnchorActual](proof/AnchorActual.lean) proves the moment estimate on the actual low-linear catalogue, summed over all RQ bins, for every fixed natural number a when d₁ ≥ (CT)⁻ᵃ. Here T ≥ 1 is the linear cutoff. The hypotheses are p > χₖ + 3, η > 0 and q = (1 + η)(p − 1) below the surface exponent and, for k ≥ 5, below the regular exponent. The powers of T and log(2R) precede the choice of family. The constant C ≥ 2 is uniform in R, shape, cutoff and weights. The result allows measurable subcollections and retains d₂ to the power −(q − 36) in degree four.

[AnchorCompact](proof/AnchorCompact.lean) uses the RQ diagonal lower bound and relative packing on the original labels. [PaidSmallEstimate](proof/PaidSmallEstimate.lean) also handles a bin at any first side if at every coefficient the number of active labels is at most PᵗΛ for a sufficiently large fixed t. These two results do not assume regular or surface tail bounds.

## Conditional deductions and remaining work

[AnchorClaim](proof/AnchorClaim.lean) derives the fixed-family estimate given the common geometric assignments, multiplicities and original-anchor tails. [PaidFourResources](proof/PaidFourResources.lean) and [PaidFourTable](proof/PaidFourTable.lean) handle the inverse-scale sum, signed dyadic levels and the increasing quartic regular sum up to the assumed cutoff H ≤ Pᶜ/d₂. [RateSixIncidence](proof/RateSixIncidence.lean) sums the positive sextic bands from a common top with no lower cutoff, given the rate counts and tails. The zero branch is unbanded. [RateSixTransfer](proof/RateSixTransfer.lean) uses the affine substitution at each original anchor. [PaidPhysical](proof/PaidPhysical.lean) carries the same loss into the physical estimate.

[Residual](proof/AnchorCompact.lean) requires the common cover, packing, multiplicities, quartic cutoff and normalized tails on the remaining thin shapes with a large active fiber. The earlier Paper I record for I3247–3254 establishes the middle-side cutoff under the prepared-section hypotheses and the published semialgebraicity input. The [next checkpoint](../verification-20261227-quartic-sections/) supplies those hypotheses on the prepared fine affine catalogue. The choice of a precedes the cutoff exponent, so the bound d₁ ≥ c/R does not remove this case. [AnchorAssembly](proof/AnchorAssembly.lean) reduces the degree 4–13 conclusion to this obligation on the selected families, retaining the published DLMF input for necessity. The general proposition and the Paper II main theorem remain open. The manuscripts are unchanged. Independent human review is pending.

## Reproduction

The [audit](audit/Audit.lean) checked 79 public entries from 32 new modules, rechecked 186 local bodies and traversed 55,850 declarations. Only propext, Classical.choice and Quot.sound occurred. The archive pins 184 preceding project modules, 925 historical objects and 4,297 runtime objects, including 56 overrides. Earlier compiled imports were reused. The source check caught the word “partial” in a comment on sums. We reworded the comment and rebuilt all affected modules. The proof and audit commands were

```sh
lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512 -o NAME.olean NAME.lean
lean -j1 -t0 -DElab.async=false Audit.lean
```

The [source ZIP](Lean_Sources_Physical_Incidence_20261227.zip) in the repository contains sources, manifests, settings, logs, boundary tests and audit evidence.

Use the pinned Linux x86-64 compiler and mathlib package builds. Set PORTFOLIO_LEAN to the executable and PORTFOLIO_PACKAGES to the packages directory. The original compiled archive passed the object replay before a workspace restart. After the restart on 27 December, all 32 missing objects were rebuilt with matching hashes. The restored archive matched its original SHA-256 e68716a20904557c0cebf52929f9bab91fae7ace6a073391897e0d0775b00123 and passed a second replay. The public source ZIP retains the code, logs and audit evidence. The object-only command below requires all 216 matching project objects. For a new build, use the first and third commands. A source-only run needs the matching baseline and upstream objects in baseline.json and runtime.json. Each output directory must be empty.

```sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py source-rebuild
```

The first command checks the manifest, proof-source restrictions and regression tests. The second checks the compiled objects, runs the kernel audit again and compares all visited names and local body hashes. The last command recompiles the project modules against the pinned baseline. This checkpoint used the first two modes after compiling the new units.
