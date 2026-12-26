# Paper II · Regular d-chart sampling

[Verification report](Tarry_Regular_D_Chart_Verification_20261227.pdf) · [Paper II, lines 790–870](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L790-L870) · [Supplement, lines 738–818](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_Supplement.tex#L738-L818) · [Status](status.json)

## Sampling determinants

For the quartic coefficient space, Lean verifies the absolute determinants of the seven selected 34 × 34 maps at the stated model nodes. The input is ordered by degree and then lexicographically. All 238 rows are taken from Supplement 738–818. The L₄ and L₅ determinants allow independent sample translations. The largest sum of absolute diagonal exponents is 106, giving a uniform perturbation margin for signed conditioning.

[DSampleData](proof/DSampleData.lean) specifies the input bijection, actual output rows and normalized rational states. [DScaledLU](proof/DScaledLU.lean) uses integer elimination after clearing entry denominators by 1296. [DSampleLink](proof/DSampleLink.lean) and the five DLink files connect these computations to affine coefficient extraction. [DMinor](proof/DMinor.lean) identifies the selected linear map. [DActual.table](proof/DActual.lean) collects the seven results. [DTranslation](proof/DTranslation.lean) proves the invariance for linear rows by scalar conjugation and continuity. [DPerturb](proof/DPerturb.lean) and [DNormalize](proof/DNormalize.lean) give a lower bound after normalizing the samples.

No manuscript error was identified in the selected tables. The grouped signs differ for L4, P4, M5 and Q4 as permitted at II818 and S740. Human review is pending.

## Original coordinates and the band sum

For fixed relative d levels and original widths (U,HU,HUW,H,HW,W), the net size per additional sample is bounded by (128B)⁶H³U³W³ for B,H,U,W ≥ 1. The common volume estimate charges exactly m−1 additional nets, hence two for Q₃, three for L₄, P₄, R₄, Q₄ and four for M₅, L₅. All nine cost rows follow. Polynomially bounded right changes give the two-sided complete Gram comparison, including identity replacement at the first sample. The mixed u < 1 branch keeps U = 1 and b width H.

[DNetBox](proof/DNetBox.lean) constructs fixed-level nets before varying the coefficients. [DNetUnion](proof/DNetUnion.lean) combines variable tuple lengths on one allocation. [DChartCondition](proof/DChartCondition.lean) gives the return from the moving gauge and the overlapping regime splits. [DChartCost](proof/DChartCost.lean) computes the nine exponents. [DBandSum](proof/DBandSum.lean) and [DBandVolume](proof/DBandVolume.lean) sum them with a bound on the number of choices per dyadic key.

Summing the displacement bands uses uw when u < 1 and the product is large. Bounded uw incurs only a logarithmic count in w. Given a sampling cover at every long level, the fixed-bin theorem for a selected subcollection of the prepared fine affine catalogue has weights bⱼᵖ vⱼ^(p−35) and loss d₂^(−(q−36)), where p > 38, η > 0 and q = (1+η)(p−1) < 38.

## Scope of the moment bound

[regular_d_from_sampling](proof/DActual.lean) uses the [SamplingCover](proof/DSampled.lean) condition for each long level. Its normalized comparison is between samples in the fixed representative coordinates and the model after dilation. [DFrameCore](proof/DFrameCore.lean) proves the two-sided complete Gram estimate for bounded right changes in either direction. Relative d levels are fixed under d-preserving corrections with sufficient one-sided room and a signed slope bound. [DFrames](proof/DFrames.lean) derives the sampling cover from the corresponding frame witnesses, including the identity at the first sample. The variant [regular_d_from_frames](proof/DActual.lean) makes the power threshold for the Gram comparison uniform in the number of samples.

The three published inputs are cylindrical initial-band decomposition, finite connected covers and real semialgebraicity.

The determinant table and the net construction on the specified boxes are proved. The moment estimate uses the stated published inputs for the regular assignment and the geometric sampling cover for the exact RQ events. It assumes no lower bound for a determinant or bound on the coefficient volume. The full theorem at II790–801 remains open. No whole manuscript result is promoted here.

Prove SamplingCover on every long d-assigned RQ event from the stopped rates and section geometry. Choose the fractions and bounded tags, control the normalized sample error, and verify the windows, box bounds and actual frame changes on the same samples. Apply the resulting bound to all regular d slots and complete the physical summation at II801 and II870. Continue the other quartic charts, surface estimates, remaining degrees and final assembly.

## Reproduction

[Source archive](Lean_Sources_Regular_D_Chart_20261227.zip) · [Kernel summary](audit/evidence/closure-summary.txt) · [Term hashes](audit/evidence/kernel-bodies.tsv)

All 32 modules compiled using Lean 4.19.0. The 98 explicit axiom checks found 2 results with no axioms and 96 using only standard Lean axioms. The kernel audit covers the public results and their transitive mathematical dependencies, with local terms rechecked against their types. An independent rational expansion and Bareiss elimination check the grouped signs. The prior pinned objects were reused. Only propext, Classical.choice and Quot.sound occur. The source archive includes the proof sources, settings, checks, compiler logs, dependency hashes and replay driver. The compiled archive adds 283 project objects, 952 baseline objects and 56 overrides. The exact pinned Lean 4.19.0 Linux x86-64 compiler and remaining package builds are required for object replay and rebuilding. Set PORTFOLIO_LEAN to the compiler and PORTFOLIO_PACKAGES to the packages directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use a new output directory per run. The last two commands need the recorded objects. The new modules were compiled with lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512 using the recorded build order and dependencies. The kernel audit runs lean -j1 -t0 -DElab.async=false Audit.lean. The rational regression can also be run separately with python3 -B regular_d.py in the tests directory.
