# Paper II · Sextic regular count

**27 December 2026** · [Report](Tarry_Sextic_Regular_Verification_20261227.pdf) · [Paper II](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L1285-L1407) · [Printed rows](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_Supplement.tex#L1182-L1361)

[PaperII.SVChart.sextic_regular_count](proof/SXComplete.lean) proves the three parts of II1285–1301 for the prepared regular assignment. The hypotheses are the published cylindrical initial-band decomposition, finite connected cover and real semialgebraicity inputs. The preparation respects full-rank priority in Paper I.

## Statement and correspondence

- [Assignment and volume](proof/SXPieces.lean). For each selected label at the stopped state, the fifth singular value is at least (P^a)⁻¹ if and only if there is a unique receiving piece. Fibers are Borel and the count at length H is at most P^C Λ H. [One preparation](proof/SXFromCharts.lean) gives both fixed-frame bounds. The [length event](proof/SXHeight.lean) includes both sources of H = 1. Volume in the 83 original coordinates is at most P^C H^(−148) (1 + log P + log(1/d₁))^C, with H^(−164) on the good chart omitting D.
- [II1315–1321](proof/SXVPrinted.lean) and [II1322–1330](proof/SXPrinted.lean). The tables include all sixteen absolute determinants, sample counts and selected exponent sums. R₄ and M_d differ by one row, giving terminal exponents 25 and 24. Q₄ and C_d have identical lists. An [independent calculation](tests/sx_determinants.py) checks all 1,328 choices, model restrictions and collisions.
- [II1339–1360](proof/SXYTenD.lean). The actual anchor supplies a sample, so the original net is charged m−1 times. The L₅ case gives H^(−164) U^(−68) up to the preparation losses. For u < 1 the last row retains (uw)^(−91) w^(−3).
- [II1362–1366](proof/SXTUnion.lean). For significant α and H ≲_P u ≲_P H², the gain is H^175. Three additional nets at most H^9 each up to powers of P give the limiting H^(−148). [Per-scale calculations](proof/SXTVariants.lean) distinguish smaller boxes.
- [Significant A](proof/SXASharpRealized.lean), [central and swapped cases](proof/SXYCentral.lean), II1368–1405. The [common swapped gain](proof/SXYCalibratedMinor.lean) H^173 W^9 up to powers of P suffices for the union. No separate claim is made for every sharper intermediate estimate.
- [Summation](proof/SXSummation.lean), II1300 and II1407. For 129 < p < 130 take 0 < η < (149−p)/(p−1). The [length series](proof/SXVHeight.lean) has decay 148−(1+η)(p−1) > 0 with no upper cutoff. The physical estimate uses zero middle-side loss for the regular part.

## Checks and scope

Lean 4.19.0 compiled 174 new modules without warnings. 2788 explicit axiom queries and the [kernel audit](audit/audit.log) of 1140 public entries, 8051 local bodies and 70,042 transitive declarations found only propext, Classical.choice and Quot.sound. The source archive contains the [local term hashes](audit/evidence/kernel-bodies.tsv), audit code, pinned dependency manifest and regression tests. The full checkpoint contains 1042 project objects plus the pinned baseline. See [status.json](status.json).

This verifies one numbered theorem under the three published inputs. Human review is pending. The manuscripts are unchanged. Next are degrees seven and eight, starting with II1468–1473. The other degree arguments and final assembly remain open.

## Replay

Run the following from the extracted archive. The first command works on sources alone. The other commands require the compiled checkpoint and the pinned upstream inputs. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the package directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use an empty output directory. Exact per-module flags are in [settings.json](settings.json). Most modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512. The determinant calculations also use parallel elaboration. The independent audit uses lean -j4 -t0 -DElab.async=false Audit.lean and compares imports, visited declarations and local kernel term hashes.

