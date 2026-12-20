# Paper I · Lean status on 20 December 2026

Lean 4.19.0 verified both clauses of Lemma 4.3 and both clauses of Theorem 4.1 under the published results listed below. **Proposition 7.1 and Theorem 1.1 remain open in Lean.** The remaining step in the incidence proof is to construct a uniform family of planar charts for the small-curvature branch.

## Statements and assumptions

| Paper I, linked to the public source | Saved Lean result | Scope |
| --- | --- | --- |
| [Lemma 4.3, regular decomposition and sampling nets](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/f3ddc83007da133ed9578f56ab9643b2b6af52b3/Complete_Affine_Jets_I.tex#L1375-L1396) | [`regularPiecesAndFixedNets`](declarations/Lemma43.lean#L29) and [its scaled version](declarations/Lemma43.lean#L54) | Both clauses for the original admissible indices in the fixed RQ presentation. The sample count is fixed before the comparison parameters. |
| [Theorem 4.1, regular coefficient estimate](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/f3ddc83007da133ed9578f56ab9643b2b6af52b3/Complete_Affine_Jets_I.tex#L1348-L1362) | [`regular_tail`](declarations/FollowRegularTail.lean#L15) | Both clauses for $k\ge 14$. The piece counts and fixed-label coefficient estimates use the same measurable assignment. The direct proof does not use Proposition 7.1. |
| [Proposition 7.1, coefficient incidence](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/f3ddc83007da133ed9578f56ab9643b2b6af52b3/Complete_Affine_Jets_I.tex#L2888-L2926) | [`coefficient_incidence`](declarations/IncStatement.lean#L31) and [`physical_from_null`](declarations/ThinTheorem.lean#L13) | Parts (i) and (iii) use `ChartInput` on the same assignment. Part (ii) still requires `NullFamilies` in the physical construction. |
| [Theorem 1.1](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/f3ddc83007da133ed9578f56ab9643b2b6af52b3/Complete_Affine_Jets_I.tex#L91-L97) | Open | The incidence input and the final assembly remain outstanding. |

Lemma 4.3 assumes cylindrical initial band decomposition, a finite connected cover and real semialgebraicity. Theorem 4.1 also assumes Hermite uniqueness and the complex Clebsch–Gordan theorem. The formalization retains the fixed RQ presentation and the stated stopping, packing and window conditions. Published results enter as explicit hypotheses. The axiom audit does not prove these hypotheses.

The four statements agree with the linked public source. The proof of Lemma 4.3 uses the revised regular preparation. The direct proof of Theorem 4.1 in the 20 December working copy (lines 2103–2212) differs from the proof in the public manuscript. It proves the stated estimate without settling the sharper sampling costs in each geometric table. Proposition 7.1 and its proof occupy lines 3001–3039 in that copy and 2888–2926 in the linked version. The manuscript files are unchanged by this update.

## What remains for Proposition 7.1

The [earlier incidence report](reports/Paper_I_Proposition_7_1_Verification_20261220.pdf) reduced the physical estimate to a common assignment on thin shapes. The [later report on thin geometry](reports/Paper_I_ThinGeometry_Verification_20261220.pdf) supplies the large-curvature branch and identifies the precise remaining assumption on the other branch.

- **Gauss branch.** [`gauss_entire`](declarations/ThinGaussFull.lean#L18) covers every physical bin and every original label with a qualifying large-curvature witness, including equality at the threshold. One assignment controls packing and the fixed-label estimate. The declaration lists 13 published inputs.
- **Null branch.** [`fiber_null_assignment`](declarations/ThinNull.lean#L11) gives both bounds on one assignment for a supplied physical fiber. Besides ten published inputs it requires the chart, its defect bound, a coefficient-preserving section and the membership, point and activity conditions.
- **Uniform construction still needed.** [`NullFamilies`](declarations/ThinConclusion.lean#L15) fixes finitely many chart formats before the defect and minimum precision. For each such pair, one precision must work for [all bins and all remaining eligible original labels](declarations/ThinSplit.lean#L16). The local graphs that form each planar sheet must agree on overlaps and preserve the required buffers and packing neighborhoods. Local continuation in lifted coordinates alone does not establish this.
- **Conditional assembly.** [`thin_uniform`](declarations/ThinConclusion.lean#L20) derives `ThinGeometry` from `NullFamilies` and its published inputs. [`physical_from_null`](declarations/ThinTheorem.lean#L13) retains that internal hypothesis in addition to 17 published inputs for $k\ge14$ and $\chi_k+3<p<\chi_k+3+1/16$.

## Reports and Lean sources

| Proof stage | Verification report | Lean source and logs | Audit summary |
| --- | --- | --- | --- |
| Lemma 4.3 | [Regular decomposition and sampling nets](reports/Paper_I_Lemma_4_3_20261220.pdf) | [Lemma 4.3](sources/lemma43.zip) | [573 entries](evidence/lemma43-summary.txt) |
| Theorem 4.1 | [Direct regular coefficient estimate](reports/Paper_I_Theorem_4_1_Verification_20261220.pdf) | [Earlier estimates](sources/regular-support.zip) and [direct proof](sources/theorem41.zip) | [270 entries in the direct proof](evidence/theorem41-summary.txt) |
| Proposition 7.1, first reduction | [Coefficient incidence](reports/Paper_I_Proposition_7_1_Verification_20261220.pdf) | [Incidence](sources/incidence.zip) | [257 entries](evidence/incidence-summary.txt) |
| Proposition 7.1, latest reduction | [Thin geometry](reports/Paper_I_ThinGeometry_Verification_20261220.pdf) | [Gauss and null branches](sources/thin.zip) | [448 entries](evidence/thin-summary.txt) |

Each ZIP contains the Lean files on the corresponding module list, the saved compilation logs and an internal checksum list. The [selected declarations](declarations/) and [their logs](evidence/) can also be read online. The direct proof supersedes the earlier partial result for Theorem 4.1. The source collections require the original project imports. They omit the inherited compiled objects and unverified drafts.

## Evidence and limits

The [thin-geometry audit record](evidence/status.json) reports 110 compiled modules and 371 successful explicit `#print axioms` queries. The combined check covered [448 theorem entries](evidence/public.tsv), rechecked 876 batch bodies and scanned 84,053 transitive declarations. It found only `propext`, `Classical.choice` and `Quot.sound`. These counts describe this batch alone.

Independent rebuilds matched 24 of 110 modules. The remaining clean rebuilds, a separate set of individual axiom printouts for all 448 entries and independent kernel replay of inherited bodies remain incomplete. Some checks reached the 180-second limit under memory pressure. The saved runs rely on previously compiled imports. The [comparison of two inherited objects](evidence/older-object-comparison.json) records differences between the November reference and the retained versions.

The original verification used two working copies of Paper I. Their SHA-256 digests identify the source behind each line reference.

| Working copy | SHA-256 |
| --- | --- |
| Lemma 4.3 and preliminary regular estimates | `65dbfd623601e50b005b61651484a6a99dbef4fa527642a540c4ed1b646d6256` |
| Direct proof of Theorem 4.1 and Proposition 7.1 work | `3e3301926432030e8dbc1ae49cfed902a719ba8cb378c6ab5af2e8a5ee9219c2` |

The publication checks compared the files with the saved manifests and digests. No new Lean build was run for this update. Human verification remains incomplete.

Run `sha256sum -c SHA256SUMS` in this directory to verify the published files. The [13 December archive](../verification-20261213/) preserves earlier results, including the partial shell construction.
