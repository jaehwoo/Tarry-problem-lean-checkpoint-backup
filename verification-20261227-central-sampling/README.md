# Paper II · Residual regular coefficient volume

**27 December 2026** · [Verification report](Tarry_Central_Sampling_Verification_20261227.pdf) · [Manuscript, II871–1059](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L871-L1059)

[**PaperII.YChart.Swap.residual_catalogue**](proof/YResidual.lean) proves parts (i) and (ii) at II871–881 under the three published inputs. For every original assigned label on a dyadic level H, its RQ coefficient event has measure at most [P(1 + log P + log d₁⁻¹)]^s H^(−36). A piece receives at most P^C Λ H indices. The same preparation gives the middle length cutoff, the piece count at each level and the sum of all original weights. The coefficient bound is uniform in further restrictions of the event. No chart measure remains on the right.

The theorem starts from the prepared physical family with the priority assignment at II744–746. The three published hypotheses concern cylindrical initial-band decomposition, finite connected covers and real semialgebraicity. The rank parameter precedes the terminal cutoff and the accuracy exponent. The chart powers are fixed before choosing the shape, family, P, Λ, label or level.

## Proof map

- II975–1028. [Calibrate the signed clocks](proof/YOnPath.lean), [construct the actual tuples](proof/YSampling.lean) and [give every member of a group the same levels](proof/YBin.lean). The mixed, linear and chain branches use four, four and three states. The [direct bound](proof/YDirect.lean) retains only the coefficients for which every admissible reference requires interchange. Cancellation of α + βγ is allowed.
- I1631–1668 and II1030–1039. The [joint preparation](proof/YSRoster.lean) adds the corrected numerator to the nine previous entries. [The full comparison](proof/YSComparison.lean) retains the lower shear and opposite diagonal terms. [The mesh on the actual slot](proof/YSJoint.lean) matches the determinant and original b-level tests. The [signed gains](proof/YFullGain.lean) use all nine linear coordinates and all three translations. The [Gram comparison](proof/YGram.lean) and [row expansion](proof/YRank.lean) return a minor in the original coefficients with polynomial loss.
- II1039–1054. The cubic gain equals H^51 W^9 times H(u_*W)^24, so both ranges pay the same lower determinant price at summation. The zero rate is allowed in the mixed range. [The physical samples](proof/YActualSamples.lean) and [grouped estimate](proof/YPhysicalBudget.lean) apply the original b-slice net with its extra factor U.
- II1054–1059. [The interchange estimate](proof/YInterchange.lean) discharges the remaining term on [every long central section](proof/YCentral.lean). [The ten-entry catalogue](proof/YTenCatalogue.lean) combines the short levels, regular d, Tz, significant A and central Ty on the same assignment. [The final statement](proof/YResidual.lean) contains the full estimate without a remainder.

This completes one numbered theorem under the accepted inputs. The previously recorded determinant signs at II955 and II1010 differ in the tested enumeration. The absolute values agree. No manuscript change was made. Human review, later degree arguments and final assembly remain open. The next subsection begins at II1062 with quintic and sextic sampling.

## Replay

The [source archive](Lean_Sources_Central_Sampling_20261227.zip) includes 660 project modules, settings, hashes, logs, tests and audit evidence. The compiled checkpoint adds project objects, 952 pinned baseline objects and 56 overrides. Lean 4.19.0 uses mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.

All 120 new modules compiled without warnings. The 287 explicit axiom queries found no dependencies beyond propext, Classical.choice and Quot.sound. The [audit](audit/Audit.lean) checked 319 public entries, rechecked 589 local bodies and traversed 58,260 declarations. See the [kernel term hashes](audit/evidence/kernel-bodies.tsv).

Run the following from the extracted archive. The first command works on sources alone. The other commands require the compiled checkpoint and the pinned upstream inputs. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the package directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use an empty output directory. The new modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512. The independent audit uses lean -j1 -t0 -DElab.async=false Audit.lean. The replay script checks the imports, visited declarations and local kernel term hashes.


