# Lean verification records through December 13, 2026

This archive collects saved checks for Papers I and II and the physical reconstruction statement in the Supplement. The records describe the hypotheses and scope of each result. The main Tarry convergence theorem remains open in Lean. The archive checks below concern file integrity and correspondence with existing records. They do not constitute a new Lean build or a human review.

## Recent checks

| Passage | Lean sources and instructions | Recorded evidence |
| --- | --- | --- |
| Paper II, Theorem 7.29(ii), Dec 13 | [Relocated representative and endpoint ranges](paper-ii/theorem-7.29/) · [original ZIP](paper-ii/Tarry_7_29_Lean.zip) | [47-theorem axiom log](paper-ii/theorem-7.29/evidence/lean.log) · [scope and impact](reports/Tarry_7_29_Impact.pdf) |
| Paper I, Lemma 4.3, Dec 7 | [Regular shell assembly](paper-i/sources/dec07-assembly/) · [restore the replay](paper-i/) | [Joint audit](paper-i/records/dec07-assembly/Verification.json) · [report](reports/Paper_I_Shell_Assembly.pdf) |
| Paper I, Lemma 4.3, Dec 3 | [First unit-length remainder](paper-i/sources/dec03-first-stop/) | [First-stop audit](paper-i/records/dec03-first-stop/Verification.json) · [report](reports/Paper_I_First_Stop_Verification.pdf) |
| Paper I, Nov 23 | [Regular preparation, correction and parent statements](paper-i/) | [Logs and summaries](paper-i/records/) · [revision report](reports/Regular_Preparation_Lean_Verification.pdf) |
| Paper II, corridor comparison, Nov 23 | [Both time directions](paper-ii/corridor/) · [original ZIP](paper-ii/Paper_II_Corridor_Lean.zip) | [Project replay](paper-ii/corridor/evidence/full-replay.txt) · [report](reports/Paper_II_Corridor_Verification.pdf) |

Theorem 7.29(ii) retains the stated geometric inputs. The shell assembly uses the specified families and real-algebraic inputs. Those checks do not discharge either parent statement in full.

## Earlier portfolios

- [Browse the November verification portfolios](portfolios/), including the source and evidence for the Supplement at S370–S396. [All 32 reports and related notes](reports/) are also available separately.
- [Browse 126 saved audit records with their matching sources](portfolios/by-scope/) or [download the source archive](portfolios/sources.tar.xz). The archive also includes intermediate attempts. Refer to the reports for mathematical status.
- The previous [Paper I](../verification-20261113-second-portfolio/), [Paper II](../verification-20261113-paper-ii-portfolio/) and [cap and collar](../verification-20261121-collar/) packages retain their original locations. See also the [November 5 historical sources and reports](../formalization-archive-20261105/) and [additional recovered sources](../original-checkpoint-sources-20261105/). Historical checkpoints 72–75 remain unconfirmed.

## Check the download

From this directory in a clone or extracted GitHub source archive, run `sha256sum -c SHA256SUMS` on Linux. On macOS, use `shasum -a 256 -c SHA256SUMS`. The list covers every file in this directory except the list itself. The [Paper I instructions](paper-i/) explain how to restore four ZIPs with their original hashes. The [portfolio instructions](portfolios/) explain how to reassemble and check the November records.

The export keeps Lean source bytes unchanged. It omits private storage links and recovery records. Specific changes to annotations and metadata are documented in the corresponding directories. Historical manuscript snapshots and patches are included as evidence for the recorded versions.
