# Paper II · Long sections of the chart omitting Tz

**27 December 2026.** [Verification report](Tarry_Long_TZ_Verification_20261227.pdf) · [Paper II, lines 871–945](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L871-L945) · [Paper I, lines 1562–1569](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_I.tex#L1562-L1569)

**The small-D step at II883–945 is verified for the assigned long Tz event.** For each fixed representative, every restriction of the event and every sufficiently long dyadic length H, [actual_long_tz](proof/TActual.lean) gives coefficient measure at most P^s H^(−657/17). The exponents s and d in the bound and cutoff H ≥ P^d are chosen before P, the event and the level. The proof constructs the geometric cover. The earlier checkpoint's positive-diagonal SectionCover is replaced by [SignedCover](proof/TSignedCover.lean), proved sufficient for the same estimate.

[actual_bound_catalogue](proof/TActual.lean) combines this with the regular d-chart, the short interval estimate and the original counts on one assignment. Its only external mathematical hypotheses are PublishedCylindricalInitialBandDecomposition, PublishedFiniteConnectedCover and PublishedRealSemialgebraicity. The full proposition at II871–881 remains open. The [combined bound](proof/TFinalCatalogue.lean) at each level is P^s H^(−36) plus the coefficient measures of the A and Ty modes. Both still need estimates. No manuscript was changed. Human review remains pending.

## Correspondence

* [TRoster](proof/TRoster.lean), [TFreeze](proof/TFreeze.lean) and [TSignificant](proof/TSignificant.lean) prepare the sums χ = β + αη + τ′ and δ̃ = δ + η′, including cancellation, alongside the regular d-chart expressions. At the selected correction at least one of |α| and |χ| is ≥ P^(−n). The reference displacements used for grouping and the supremum displacements of II886 differ by at most a uniform power of P, including when a rate vanishes. The [actual RQ event](proof/TEvent.lean) supplies these corrected paths.
* [TRegime](proof/TRegime.lean) selects the seven branches. [TCalibration](proof/TCalibration.lean), [TConvert](proof/TConvert.lean) and [TPrice](proof/TPrice.lean) retain both orientations of the clock. A signed diagonal normalizes each active rate. Absolute determinant gains survive the change of sign. The parabolic determinant is independent of the middle scale, so the middle scale can be chosen to control the normalized A and D terms simultaneously.
* [TGrouping](proof/TGrouping.lean) and [TSize](proof/TSize.lean) bound the number of sign choices by two per occupied dyadic key and transfer the actual widths to the chosen representatives. [TLayout](proof/TLayout.lean) supplies either the shared shear grid or the ordered net. [TBand](proof/TBand.lean) proves both estimates for one paired family. [TUnion](proof/TUnion.lean) constructs the signed cover and sums it. No physical power loss occurs in the Tz estimate.
* [TLevelBound](proof/TLevelBound.lean) restores all lengths. Step 2 starts at II947 with significant A and the chart omitting A. Step 3 starts at II975 with the central Ty cases. A label satisfying only the deletion threshold, without the actual assignment and its rank priority, is outside this conclusion.
* The determinant signs in the preceding checkpoint depend on the enumeration. The signed determinant comparison here uses their absolute values. No new fatal error or required manuscript correction was found in this stage.


## Replay

The [source archive](Lean_Sources_Long_TZ_20261227.zip) includes 428 project modules, settings, hashes, logs, tests and audit evidence. The compiled checkpoint adds project objects, 952 pinned baseline objects and 56 overrides. Lean 4.19.0 uses mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

All 40 new modules compiled without warnings. The 113 explicit axiom queries found no dependencies beyond propext, Classical.choice and Quot.sound. The [audit](audit/Audit.lean) checked 109 public entries, rechecked 234 local bodies and traversed 55,985 declarations. See the [kernel term hashes](audit/evidence/kernel-bodies.tsv).

Run the following from the extracted archive. The first command works on sources alone. The other commands require the compiled checkpoint and the pinned upstream inputs. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the package directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use an empty output directory. The new modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512. The independent audit uses lean -j1 -t0 -DElab.async=false Audit.lean. The replay script checks the imports, visited declarations and local kernel term hashes.
