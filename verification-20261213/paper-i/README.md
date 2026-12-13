# Paper I · regular preparation and subdivision

The reports describe the hypotheses of each result. The shell work treats specific stages of Lemma 4.3. The full lemma and the main theorem remain open in Lean.

| Date in 2026 | Sources | Record |
| --- | --- | --- |
| Nov 23 | [Four parent statements](sources/nov23-portfolio/) | [Portfolio report](../reports/Paper_I_Lean_Portfolio_20261123.pdf). No new whole parent statement was discharged. |
| Nov 23 | [Borel priority](RegularCorrectionBorel.lean), [correction to level sets](sources/nov23-correction/) | [Initial review](../reports/Paper_I_Regular_Correction_Review_20261123.pdf) and [mathematical proof](../reports/Paper_I_Regular_Correction_Proof.pdf). The replay retains explicit geometric inputs. |
| Nov 23 | [Common intervals and sampling levels](sources/nov23-preparation/), [revised stages](sources/nov23-replay/) | [Revision audit](../reports/Regular_Preparation_Lean_Verification.pdf) includes the five previously checked Paper II lemmas. |
| Nov 30 | [MeasurableShellStop.lean](MeasurableShellStop.lean) | [Initial conditional attempt](../reports/Paper_I_Shell_Stopping_Review.pdf). Its exact source occurs in the Dec 3 record. |
| Dec 3 | [First unit remainder](sources/dec03-first-stop/) | [First-stop verification](../reports/Paper_I_First_Stop_Verification.pdf) |
| Dec 7 | [Binary subdivision](sources/dec07-subdivision/) | [Local verification](../reports/ShellVerification.pdf) and [standalone replay](ShellReplay.zip) |
| Dec 7 | [Assembly.lean](sources/dec07-assembly/Assembly.lean) and [related modules](sources/dec07-assembly/) | [Assembly verification](../reports/Paper_I_Shell_Assembly.pdf). The joint result concerns the specified families and retains the real-algebraic inputs. |

## Reconstruct the replays

Run the following commands here after cloning the repository or extracting its source archive. The output directory must be new. The restoration step is offline and uses only the Python standard library.

```sh
python3 restore.py restored
(cd restored && sha256sum -c ../shell-replay/originals.sha256)
```

The Dec 7 assembly ZIP contains the Dec 3 first-stop ZIP, which contains the Nov 23 regular-preparation replay. The Nov 23 parent portfolio shares all 579 inherited objects with that replay. The script checks their individual SHA-256 hashes and restores the four ZIPs against the original digests. The files in [sources](sources/) are for browsing. Use the restored ZIPs for their original layouts, build commands, evidence and pinned dependencies.

The archive restoration was tested with CPython 3.12 on Linux. The parent portfolio uses the original DEFLATE settings. If a different compressor produces a different digest, use CPython 3.12 with standard zlib for the full restoration. The command `python3 restore.py --shell-only shell-output` writes the three nested ZIPs without recompression.

To replay the Dec 7 assembly, follow the enclosed README. The default run needs Lean 4.19.0 and Lake and may fetch several GB of dependencies.

```sh
unzip restored/Paper_I_Shell_Assembly_Lean.zip
cd Paper_I_Shell_Assembly
sha256sum -c SHA256SUMS
python3 replay.py --output run
```

The [regular-correction replay](Paper_I_Regular_Correction_Lean_Replay.zip) uses the restored parent portfolio. Its README replaces a private download link with the local archive name, and the matching README checksum was updated. The initial review PDF omits one private link annotation. All Lean source bytes are preserved. The [preparation files](Paper_I_Regular_Preparation_Files.zip) include the separate four-module check and a historical manuscript snapshot. None of these files updates the manuscript repository.
