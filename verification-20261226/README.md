# Paper I · Coefficient incidence and the main theorem

26 December 2026 · Lean 4.19.0

Lean checked the implication from **20 stated external results** to Theorem 1.1 of Paper I. The proof now constructs the real-null families needed for Proposition 7.1 and applies the incidence estimate to the same physical families used in the main theorem. The claims concern degrees $k\ge14$. The external results remain hypotheses. Human verification is incomplete.

[Verification report (PDF)](reports/Paper_I_Incidence_and_Main_Verification_20261226.pdf) · [Browse all 74 modules](proof/) · [Download sources and logs](sources/Paper_I_Lean_20261226.zip) · [Statements and hypotheses](evidence/Statements.log) · [Machine-readable status](evidence/status.json)

## What Lean checked

| Result | Lean source | Scope |
| --- | --- | --- |
| Real-null charts | [null_families](proof/RealNullAtlas.lean#L14) | Seven published inputs. The finite chart formats precede the defect and precision floor. One precision works for every bin. |
| [Proposition 7.1, parts (i)–(iii)](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/4670a42902a34d962c3eec24782714cfade1ecd3/Complete_Affine_Jets_I.tex#L2888-L2903) | [proposition_7_1](proof/Proposition71.lean#L40) | Nineteen published inputs. Fixed-frame and physical low-linear incidence, including measurable subcollections, for $\chi_k+3 < p < \chi_k+3+1/16$ with $\gamma=0$. |
| [Theorem 1.1, parts (i)–(ii)](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/4670a42902a34d962c3eec24782714cfade1ecd3/Complete_Affine_Jets_I.tex#L91-L97) | [paper_I_main](proof/PaperIMain.lean#L18) | Adds the [positive-half-line monomial integral limits](evidence/Statements.log#L456-L464). For every finite $p>0$ the cube integral belongs to $L^p$ exactly when $p>\chi_k+3$. This includes divergence at equality. Above the threshold, smooth compactly supported amplitudes satisfy a uniform finite-seminorm bound on each fixed compact support. |

The [20 December reduction](../verification-20261220/) assumed `NullFamilies`. The [selected core](proof/SelectedCore.lean) supplies the physical windows, certified boxes, model neighborhoods and packing on the same representatives. The [joint atlas](proof/JointAtlas.lean#L21) keeps the original label through the chart choice. Overlapping colors are handled by the assignment and ownership argument. Distinct indices with equal frames retain their own weights.

The [fixed-frame bound](proof/Proposition71.lean#L17) uses the original determinants of a finite indexed family of positive frames in one dyadic shape. The prescribed power of the augmented stopping window is fixed before the estimate constants. A [count at relative radius two](proof/GridPacking.lean) suffices for the polynomial packing bound. At the final step the proof chooses both growth-exponent arrays at $p_n=\chi_k+3+1/(n+17)$ before constructing the physical families.

## Source correspondence

[Theorem 1.1, lines 91–97](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/4670a42902a34d962c3eec24782714cfade1ecd3/Complete_Affine_Jets_I.tex#L91-L97) and [Proposition 7.1 with its proof, lines 2888–2926](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/4670a42902a34d962c3eec24782714cfade1ecd3/Complete_Affine_Jets_I.tex#L2888-L2926) match the working source byte for byte. The report uses lines 91–97 and 3001–3039 respectively. The full manuscripts differ elsewhere, including the earlier regular preparation and the proof of Theorem 4.1. Its direct Lean proof leaves the sharper costs in the individual sampling tables outside its scope. See [source digests and range comparisons](evidence/status.json).

## Evidence and remaining checks

The [audit](evidence/closure-summary.txt) covered 292 public theorem entries across 74 modules, including [28 new modules](new-modules.json). It rechecked [615 reachable bodies](evidence/kernel-bodies.tsv), including a restored historical caller, and scanned 88,034 transitive declarations. The [327 axiom queries](evidence/axioms.txt) include definitions and generated results. Four [separate source rebuilds](evidence/incidence-checks.log) reproduced the object hashes and axiom output for RealNullAtlas, CoefficientIncidence, Proposition71 and PaperIMain.

Only `propext`, `Classical.choice` and `Quot.sound` appeared in the audit. The [published inputs](evidence/Statements.log#L164-L464) are theorem arguments, so the axiom check does not prove them. The [main theorem log](evidence/PaperIMain.log) and [incidence log](evidence/Proposition71.log) record the two endpoints. For publication, we checked the saved hashes and ran the statement inspection again against the pinned imports. Its output matched the archived log.

Independent review of the external results and their formal statements, a clean rebuild of all historical dependencies, and human review and revision of the manuscript remain. The [Paper II and Supplement records](../verification-20261213/) concern separate, partial checks.

## Checking the files

Run `sha256sum -c SHA256SUMS` in this directory or `shasum -a 256 -c SHA256SUMS` on macOS. The ZIP also has an internal checksum list. The proof sources are byte-identical to the saved modules. The ZIP includes the audit programs, build receipts and source replay driver. Rebuilding requires the original 20 December ThinGeometry parent, including historical compiled objects, and the pinned Lean and mathlib installation. This public source export omits those compiled objects, unverified drafts, private storage links and working manuscript copies. The [environment record](evidence/environment.json) identifies the parent manifest.
