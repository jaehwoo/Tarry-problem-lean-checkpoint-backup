# Paper II · Quintic residual regular tail

**27 December 2026** · [Report](Tarry_Quintic_Residual_Verification_20261227.pdf) · [Paper II](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_II.tex#L1158-L1279) · [Printed rows](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/d46dba553c5024c1f8dcaaa1fd31ab45a6564ca5/Complete_Affine_Jets_Supplement.tex#L1056-L1174)

[PaperII.RYChart.Swap.quintic_residual_tail](proof/RQActual.lean) proves both parts of II1161–1170 on one preparation, under the accepted published hypotheses of cylindrical initial-band decomposition, finite connected covers and real semialgebraicity. The constants are chosen before the catalogue, shape, coefficient, original label and length. Full-rank priority and the regular d pivot are preserved.

## Statement and correspondence

- [The allocation](proof/RQTEvent.lean) identifies the residual modes with the selected regular region. The [per-piece count](proof/RQFAssignment.lean) is at most P^C Λ H and the cutoff is 1 ≤ H ≤ P^C/d₂. Repeated physical indices remain distinct in the count and in the exact regrouping of their weights.
- [The fixed-frame event](proof/RQHeight.lean) uses membership in a residual piece of length H. Its 55-dimensional volume is at most P^C H^(−73) (1 + log P + log(1/d₁))^C. This includes both sources of length one. [Restricted change of variables](proof/RQOriginal.lean) applies to the same coefficient subset and costs at most 8^70.
- [The nine certificates](proof/RQPrinted.lean) use all 55 nonconstant monomials through degree five. Only Cₑ has three samples. The others have four. M_d reuses the earlier R₄ calculation after a row permutation. C_d reuses Q₄. The regression test [checks the printed order](tests/rq_determinants.py) of all 495 sample and output pairs and recomputes the determinants by exact elimination.
- [Grade identities](proof/RQBlocks.lean) and the [matching multiplicities](proof/RQGrades.lean) apply at the limiting models. The [perturbation estimates](proof/RQMarginCore.lean) treat the nonzero errors. Dropping a_t = 0 for P_f, d_t = 0 for Mₑ, or the zero z-shears of the P_a model can invalidate a literal independence claim. In the exact test for P_a, changing f₂ from zero to one gives an absolute determinant ratio of 1 at the model. With just b₁ set to one first, the ratio is 487/28. This is a test on unconstrained arrays.
- [II1206–1226](proof/RQTUnion.lean) uses the original fixed-f box. The significant-α determinant gives H^100. Three more samples, each costing at most H^9 up to powers of P, give H^(−73). The [per-scale calculations](proof/RQTVariants.lean) distinguish the smaller boxes.
- [II1228–1240](proof/RQASharpRealized.lean) handles significant A. [II1242–1273](proof/RQYCentral.lean) includes the interchanged chart, using original b levels. The [ten-expression preparation](proof/RQYTenReuse.lean) keeps the common left frame change separate from the individual right changes. The [interchange calculation](proof/RQACentralSum.lean) includes the two sharp scalar costs. For the actual union the [common determinant gain](proof/RQYTrade.lean) H^98 W^9 suffices in both cases, using W ≤ P^C H and the cubic threshold.

## Checks and scope

Lean 4.19.0 compiled 118 new modules without warnings. 1434 explicit axiom queries and the [kernel audit](audit/audit.log) of 715 public entries, 3131 local bodies and 58,959 transitive declarations found only propext, Classical.choice and Quot.sound. The source archive contains the [local term hashes](audit/evidence/kernel-bodies.tsv), audit code, pinned dependency manifest and regression tests. The full checkpoint contains 868 project objects plus the pinned baseline. See [status.json](status.json).

This verifies one numbered theorem under the three published inputs. Human review is pending. The manuscripts are unchanged. The next theorem is the sextic regular count, II1285–1301, starting with the sixteen sampling minors at II1307–1330. Later degree arguments and final assembly remain open.

## Replay

Run the following from the extracted archive. The first command works on sources alone. The other commands require the compiled checkpoint and the pinned upstream inputs. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the package directory.

~~~sh
python3 -B replay.py --verify-only
python3 -B replay.py replay-check --objects compiled
python3 -B replay.py rebuild-check --rebuild-new
~~~

Use an empty output directory. The new modules use lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=800000 -DmaxRecDepth=512. The independent audit uses lean -j2 -t0 -DElab.async=false Audit.lean. The replay script checks the imports, visited declarations and local kernel term hashes.




