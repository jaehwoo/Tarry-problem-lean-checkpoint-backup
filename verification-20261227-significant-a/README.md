# Paper II · The significant-A part of the Ty chart

**27 December 2026** · [Verification report](Tarry_Significant_A_Verification_20261227.pdf) · [Manuscript, II947–1059](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L947-L1059)

**Step 2, II947–974, is verified for the assigned coefficients.** The [long-section estimate](proof/ASharpLong.lean) gives P^s H^(−46) for H = 2^e ≥ P^d, uniformly over the scale P ≥ 2, the label, the level and further restrictions of the event. This implies the weaker exponent 38 used at II973.

The [physical catalogue](proof/AComplete.lean) preserves the normal rank witness and the stronger estimate on the same nine-entry assignment used for central Ty. For prepared incidence data, the bound on the full RQ level is P^s′ H^(−36) plus the measure of the central Ty level. The terminal cutoff follows the normal rank choice. The accuracy follows the terminal cutoff. The count, packing, length cutoff and weight identities use the same allocation, with full-rank priority. This conclusion concerns the assigned event, without an identification with all labels satisfying a deletion test alone.

The three external mathematical hypotheses are PublishedCylindricalInitialBandDecomposition, PublishedFiniteConnectedCover and PublishedRealSemialgebraicity. Human review remains pending.

## Proof correspondence

* [I1584–1593](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_I.tex#L1584-L1593) and II948–952. The [signed frame change](proof/ABody.lean) and [joint preparation](proof/ARoster.lean) keep δ−β′ and η+βγ−τ′ as full expressions. [AFullSlot](proof/AFullSlot.lean) gives the lower bound throughout the selected slot and compares anchor displacements with the suprema, including vanishing rates.
* II953–961. With B = P^n, [the small-product construction](proof/AParabolicReady.lean) includes equality at UW = B^12 H, using the anchor displacements. Four samples have absolute gain H^66 and each additional [fixed-a net](proof/AFixed.lean) costs H^4 U^2 W, up to powers of P. The sum over U leaves H^(−48) W^(−3).
* II963–974. [The complementary case](proof/ACubicReady.lean) proves both raw displacements are at least one before normalization. The three samples have gain H^29 u^43 w^27. The two extra nets each cost H^2 u^4 w^3. [The sums](proof/ASharp.lean) give H^(−48) and H^(−46) in the respective ranges. [The grouping](proof/AGrouping.lean) allows at most four representatives per pair of dyadic indices. [The union](proof/ASharpRealized.lean) bounds the actual realized family.
* II975–1059. The [central assignment](proof/AYEvent.lean) supplies the gauged path and significant rate. The [original box](proof/AYPortion.lean) includes both change-of-frame terms. [Model comparisons](proof/ACentralCriteria.lean) and [clock crossings](proof/ACentralClock.lean) have explicit smallness hypotheses. Relative nets on [e](proof/AYMeshE.lean), [b](proof/AYMeshB.lean) and [d](proof/AYMeshD.lean) slices have the additional factors V₀, U and 1. The [central sum](proof/ACentralSlice.lean) still assumes each occupied group's volume bound and the estimate for the exact u_* in the interchange branch.
* The Supplement's [six complete minors](proof/AMargins.lean) have the required absolute values. With the project's column convention the signed rational determinants are positive for Pa and Le, opposite the signs at II955 and II1010. The absolute values agree with S833–843. This does not affect the volume bounds. No manuscript was modified.

**Open at II877.** Realize the common prescribed levels, determinant comparisons and nets on each central group. In the coordinate interchange, keep the full lower-shear and diagonal terms and prove the ordered error and Gram comparisons. Then apply the central sum to the remaining Ty measure. No whole-statement credit is added.

## Replay

The [source archive](Lean_Sources_Significant_A_20261227.zip) includes 540 project modules, settings, hashes, logs, tests and audit evidence. The compiled checkpoint adds project objects, 952 pinned baseline objects and 56 overrides. Lean 4.19.0 uses mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

All 112 new modules compiled without warnings. The 334 explicit axiom queries found no dependencies beyond propext, Classical.choice and Quot.sound. The [audit](audit/Audit.lean) checked 344 public entries, rechecked 1709 local bodies and traversed 57,681 declarations. See the [kernel term hashes](audit/evidence/kernel-bodies.tsv).

Run the following from the extracted archive. The first command works on sources alone. The other commands require the compiled checkpoint and the pinned upstream inputs. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the package directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use an empty output directory. The new modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512. The independent audit uses lean -j1 -t0 -DElab.async=false Audit.lean. The replay script checks the imports, visited declarations and local kernel term hashes.

