# Paper II · The regular-state count

26 December 2026 · Lean 4.19.0 · [Corrected manuscript](https://github.com/jaehwoo/3-dimensional-Tarry-s-problem/blob/46ffd43b3fe2c3d8b711971b8c921528f9b44763/Complete_Affine_Jets_II.tex#L487-L550)

**Both parts of Lemma 3.11 are proved in the fine-frame conventions below.** The proof of the volume upper bound at II520 includes the regular fiber estimate. The adaptive partition in Proposition 3.13 and the lower-degree main theorem remain open. Independent human review of the manuscript correspondence is pending.

## What changed

- II491 now states $H\geq 1$ in Lemma 3.10(ii). Part (iii) concerns the same neighborhood. The proof at II518 already had the assumption from II507. This is the only manuscript change.
- At II507–524, [regular_state_count and regular_window_count](proof/RegularStateCount.lean) prove finiteness and the bound $C a_0^{-6} H^9 \sigma^{-12}$. The constant is chosen before the shape, phase, scales and separated set. Both the full derivative and the restricted $(Q,C,O)$ derivative are handled.
- At II527–550, [regular_active and weighted_regular](proof/WeightedRegular.lean) derive the active label count by injection into the set of poses. This removes the old per-bin counting premise. The proof still needs the mesh, separation, bump and selector data. It states bounds for the original coefficient norms and for the realized derivative arrays separately. Identifying those descriptions in Lean remains a separate step.

## Correspondence

The fixed constant $R_0$ bounds the center coordinates and the largest fine side. Paper I, line 303, sets the uniform side cap for the catalogue invoked at II580. The positive lengths are ordered. There is no lower bound on the ratios. The jet arrays represent exact symmetric Taylor coefficients with factors $1/2$ and $1/6$. Their higher norms are bounded by a fixed $K$. The parameters satisfy $H\geq 1$ and $0<a_0,\sigma\leq1$.

The relative-frame norm is the maximum entry norm of the normalized center displacement and linear change from identity in each ordered pair. Excluding other poses from normalized Euclidean and operator windows at scale $a_0$ gives the first formulation at scale $a_0/4$. The last theorem makes this comparison explicit.

| Step | Entry points |
| --- | --- |
| Rotation charts | [QAtlas](proof/QAtlas.lean) gives a finite cover by left translates, including half-turns. [QHaarUpper](proof/QHaarUpper.lean) and [QPoseVolume](proof/QPoseVolume.lean) give the required upper comparisons. |
| Fixed physical rows | [PoseVelocity](proof/PoseVelocity.lean) differentiates the full state. [PatchConclusion](proof/PatchConclusion.lean) transfers a specified minor at the current realized jet. |
| Rational degree | [QDegree](proof/QDegree.lean) clears the 51 coordinates by the cube of a common positive denominator. The degree is at most eight. [QFiber](proof/QFiber.lean) proves nonsingularity is preserved at the fiber. |
| Counting regular roots | [RootPersistence](proof/RootPersistence.lean) persists any finite family of regular zeros under a common perturbation. [RootDimension](proof/RootDimension.lean) reduces each ninth power to smaller total degree and uses finite interpolation. This supplies $9^6$ in the application. The sharper general statement in S517 is outside this proof. |
| Change of variables | [QArea](proof/QArea.lean) partitions measurably into injective pieces and sums the image measures using finite multiplicity. [QPatchVolume](proof/QPatchVolume.lean) permits the selected rows to vary by point. |
| Assembly | [QPoseReduction](proof/QPoseReduction.lean) and [QPoseTransfer](proof/QPoseTransfer.lean) cancel the normalized density. [ProjectionBox](proof/ProjectionBox.lean) limits the growing ranges to three rows and applies thickening to arbitrary finite subfamilies. |

## Reproduction

The public source ZIP includes the 22 new modules, 26 earlier local source modules, 12 exact-arithmetic regression scripts, logs, the kernel audit, and digest lists. The complete project archive additionally supplies the 259 imported PaperILean objects and the 19 Mathlib objects for which the downloaded cache and the historical build differed. The public ZIP requires the matching PaperILean baseline. Neither ZIP bundles the compiler or the entire Mathlib installation. Keep the directory structure when unpacking.

Run the file, source and test checks with Python 3.11 or later.

```sh
python3 replay.py --verify-only
```

For a build, install the recorded Linux x86-64 Lean 4.19.0 toolchain and the package revisions in lake-manifest.json. Set PORTFOLIO_LEAN to the Lean binary and PORTFOLIO_PACKAGES to the packages directory containing mathlib and its dependencies. Start from an empty output directory.

```sh
python3 replay.py build-run
```

Use the option `--baseline /path/to/baseline` if PaperILean is outside the archive. The path must contain the PaperILean directory. If the local Mathlib cache differs from the recorded hashes, see recovery/README.md. The optional `--inputs-only` mode stops after checking the runtime and the baseline. The optional `--objects` mode rechecks only the exact module objects recorded in objects.json, including their SHA-256 digests, and runs the declaration audit on those objects.

Each new proof module was checked with the following settings. Filenames and output roots vary by module.

```sh
lean -j1 -t0 -DElab.async=false -DmaxHeartbeats=200000 -DmaxRecDepth=512 --root=proof -o build/RegularStateCount.olean proof/RegularStateCount.lean
lean -j1 -t0 -DElab.async=false audit/Audit.lean
```

The audit driver uses a separate traversal budget. It checks public theorem dependencies, rejects placeholders and unauthorized axioms, and rechecks local bodies in the kernel. The allowed axioms are propext, Classical.choice and Quot.sound. The earlier PaperILean baseline is supplied as compiled imports. Its source development was not rebuilt from scratch here.
