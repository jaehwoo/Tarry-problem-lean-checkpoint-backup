# November verification portfolios

The [package inventory](PACKAGES.tsv) covers 51 saved containers from November 5–23, 2026. Its SHA-256 column identifies each original input ZIP. The distributed archives group the verification material by file type, keeping the package name as a directory. The counts include repeated material in later checkpoints and references to earlier work.

## Browse the recorded checks

The [scope index](by-scope/INDEX.tsv) lists the 126 records with status `PASS_MATHEMATICAL_AUDIT` and the `source_sha256` and `fresh_matching_products` fields in the eight batches below. Each scope contains the matching Lean source files and its saved `Verification.json`. This view preserves separate versions when one module name has more than one source hash. A source file may be used by several scopes. The counts measure files and records, not distinct mathematical statements.

| Source group | Audit records | Lean file references | Report |
| --- | ---: | ---: | --- |
| [Paper I, Nov 14](by-scope/20261114-I-portfolio/) | 8 | 79 | [Portfolio](../reports/Tarry_Paper_I_Portfolio_Verification_20261114.pdf) |
| [Paper I, Nov 14 follow-up](by-scope/20261114-I-followup/) | 42 | 795 | [Follow-up](../reports/Tarry_Paper_I_Followup_Verification_20261114.pdf) |
| [Paper II, Nov 14](by-scope/20261114-II-portfolio/) | 6 | 6 | [Portfolio](../reports/Tarry_Paper_II_Verification_20261114.pdf) |
| [Paper II, Nov 14 continuation](by-scope/20261114-II-continuation/) | 9 | 9 | [Continuation](../reports/Tarry_Paper_II_Continuation_Verification_20261114.pdf) |
| [Paper II, Nov 14 third batch](by-scope/20261114-II-third/) | 9 | 9 | [Third portfolio](../reports/Tarry_Paper_II_Third_Portfolio_Verification_20261114.pdf) |
| [Paper I, Nov 15](by-scope/20261115-I/) | 20 | 228 | [Portfolio](../reports/Tarry_Paper_I_20261115_Verification.pdf) |
| [Paper I, Nov 17](by-scope/20261117-I/) | 5 | 126 | [Report](../reports/Paper_I_Verification_20261117.pdf) |
| [Paper I, Nov 18](by-scope/20261118-I/) | 27 | 82 | [Report](../reports/Paper_I_Verification_20261118.pdf) |

The other checks and development stages use different record layouts. Consult the [November 5 portfolio](../reports/Tarry_Portfolio_Verification_Report_20261105.pdf), [conic portfolio](../reports/Tarry_Conic_Portfolio_Verification_Report_20261105.pdf), [atlas audit](../reports/Tarry_Atlas_Final_Audit_Report_20261105.pdf), [November 12 portfolio](../reports/Tarry_Whole_Portfolio_Verification_20261112.pdf) and [November 13 portfolio](../reports/Tarry_Whole_Portfolio_Verification_20261113.pdf). The November 13 report includes the physical reconstruction statement in the Supplement. The separate degree-six determinant computation is outside the Lean counts.

## Restore and check

The [source download](sources.tar.xz) contains the Lean files, selected scripts and notes. The audit and product archives are split into numbered parts. On Linux, run the following in this directory after cloning the repository. Use a new output directory and allow about 3 GiB for restoration. The archives use ordinary tar hard links within each archive to preserve duplicate file paths.

```sh
set -eu
mkdir restored
cat audits-parts/part-* > restored/audits.tar.xz
cat products-parts/part-* > restored/products.tar.xz
cp sources.tar.xz restored/
(cd restored && sha256sum -c ../ARCHIVES.sha256)
for group in sources audits products; do
  tar -xJf "restored/$group.tar.xz" -C restored
done
python3 check_records.py restored
```

The check reads the SHA-256 lists for all three archives and matches each indexed record to the source and product hashes in its own package. The expected totals are 1,321 distinct source hashes and 2,642 distinct compiled-file hashes across the indexed scopes. The script checks archive integrity. It does not run Lean.

## Coverage

- **Sources.** The 43 input packages with Lean files contribute 10,146 Lean entries and 5,679 distinct source texts. Nested checkpoint contents use the suffix `.contents`. Historical attempts, diagnostics and intermediate versions are included.
- **Audit evidence.** The 68,888 entries include build logs, axiom output, declaration checks, pinned metadata and scope records. [FILTERED.txt](FILTERED.txt) identifies the 76 evidence paths where private file references were removed. The source and product hashes in the indexed records are unchanged.
- **Compiled products.** The archive contains 3,600 `.olean` and 3,493 `.ilean` entries from project builds and retained dependencies. Intermediate build caches, environment setup and third-party binaries are outside the intended coverage.

The public export leaves out private recovery records, upload receipts and working checklists. Historical paths in logs describe the original machines. Some scripts depend on those environments. For self-contained instructions, see the [Paper I and Paper II replays](../).
