import PaperILean.StrongAtlasWhole
import PaperILean.FiniteMultiplicityVolume
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section

namespace PaperI.StrongAtlas

open MeasureTheory Set Filter Matrix
open scoped Topology ENNReal
open StrongAtlasActualConstantColumn
open StrongAtlasFixedQuotient (outputComplementEquiv)

def retainedAtlasReindex (D : ℕ) (hD : 6≤D) (w : Bool) :
    (RetainedRows w D → ℝ) ≃L[ℝ] NonconstantCoefficients D :=
  (LinearEquiv.funCongrLeft ℝ ℝ (outputComplementEquiv w D hD)).toContinuousLinearEquiv

def retainedAtlasSquare (D : ℕ) (hD : 6≤D) (w : Bool) (ψ : Tangent → Tangent)
    (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D) :
    NonconstantCoefficients D :=
  retainedAtlasReindex D hD w (retainedActualOutput D w ψ Γ a)

theorem retainedAtlasSquare_det (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
    (a : NonconstantCoefficients D)
    (h : DifferentiableAt ℝ (retainedActualOutput D w ψ Γ) a) :
    (fderiv ℝ (retainedAtlasSquare D hD w ψ Γ) a).det =
      actualRetainedJacobian D hD w ψ Γ a := by
  let E := retainedAtlasReindex D hD w
  let L := fderiv ℝ (retainedActualOutput D w ψ Γ) a
  have hd : HasFDerivAt (retainedAtlasSquare D hD w ψ Γ)
      ((E : (RetainedRows w D → ℝ) →L[ℝ] NonconstantCoefficients D).comp L) a :=
    (E : (RetainedRows w D → ℝ) →L[ℝ] NonconstantCoefficients D).hasFDerivAt.comp
      a h.hasFDerivAt
  rw [hd.fderiv]
  change LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix']
  apply congrArg Matrix.det
  ext i j
  rw [LinearMap.toMatrix'_apply,Matrix.submatrix_apply,LinearMap.toMatrix'_apply]
  rfl

/-- The original retained atlas is locally invertible at an actual regular
point. The output reindexing fixes a choice of the same finite coordinate axes. -/
theorem retainedAtlasSquare_local_inverse (D : ℕ) (hD : 6≤D) (w : Bool)
    (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ) (a : NonconstantCoefficients D)
    (h : ContDiffAt ℝ 1 (retainedActualOutput D w ψ Γ) a)
    (hdet : actualRetainedJacobian D hD w ψ Γ a ≠ 0) :
    ∃ e : PartialHomeomorph (NonconstantCoefficients D) (NonconstantCoefficients D),
      a ∈ e.source ∧ (e : NonconstantCoefficients D → NonconstantCoefficients D) =
        retainedAtlasSquare D hD w ψ Γ := by
  let T := retainedAtlasSquare D hD w ψ Γ
  let E := retainedAtlasReindex D hD w
  have hT : ContDiffAt ℝ 1 T a := E.contDiff.contDiffAt.comp a h
  have hd : (fderiv ℝ T a).det ≠ 0 := by
    rw [show (fderiv ℝ T a).det = _ from retainedAtlasSquare_det D hD w ψ Γ a
      (h.differentiableAt le_rfl)]
    exact hdet
  let L := (fderiv ℝ T a).toContinuousLinearEquivOfDetNeZero hd
  have hStrict : HasStrictFDerivAt T (L : NonconstantCoefficients D →L[ℝ] NonconstantCoefficients D) a :=
    hT.hasStrictFDerivAt le_rfl
  exact ⟨hStrict.toPartialHomeomorph T,hStrict.mem_toPartialHomeomorph_source,hStrict.toPartialHomeomorph_coe⟩

/-- Direct use of the area theorem on the actual regular coefficient branch,
with uniform finite multiplicity across all fixed seed jets. -/
theorem strong_atlas_coefficient_volume (D : ℕ) (hD : 6≤D) (w : Bool)
    (hCells : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQQE : PublishedQuantitativeRealQE) :
    ∃ N : ℕ, ∀ (ψ : Tangent → Tangent) (Γ : CoefficientParameters D → ℝ)
      (U Q : Set (NonconstantCoefficients D)) (δ : ℝ), 0<δ →
        ContDiffAt ℝ (2*D : ℕ) ψ 0 → ψ 0=0 →
        StrongAtlasRegularOn D hD w ψ Γ U → MeasurableSet U → MeasurableSet Q →
        MapsTo (retainedAtlasSquare D hD w ψ Γ) U Q →
        (∀ a∈U, δ ≤ |actualRetainedJacobian D hD w ψ Γ a|) →
        volume U ≤ ((N : ℝ≥0∞) / ENNReal.ofReal δ) * volume Q := by
  obtain ⟨N,hN⟩ := strong_atlas_uniform_regular_fibers D hD w hCells hHardt hQQE
  refine ⟨N,?_⟩
  intro ψ Γ U Q δ hδ hψ hψ0 hReg hU hQ hMap hLower
  let E := retainedAtlasReindex D hD w
  let F := retainedActualOutput D w ψ Γ
  let T := retainedAtlasSquare D hD w ψ Γ
  letI := isAddHaarMeasure_volume_pi (NonconstantIndex D)
  have hDer (a) (ha : a∈U) : HasFDerivAt T (fderiv ℝ T a) a :=
    (((E : (RetainedRows w D → ℝ) →L[ℝ] NonconstantCoefficients D).differentiableAt).comp a
      ((hReg a ha).2.2.2.1 : DifferentiableAt ℝ F a)).hasFDerivAt
  have hd (a) (ha : a∈U) : δ ≤ |(fderiv ℝ T a).det| := by
    change _ ≤ |(fderiv ℝ (retainedAtlasSquare D hD w ψ Γ) a).det|
    rw [retainedAtlasSquare_det D hD w ψ Γ a (hReg a ha).2.2.2.1]
    exact hLower a ha
  have hFin (y : NonconstantCoefficients D) :
      Finite {a : NonconstantCoefficients D | a∈U ∧ T a=y} ∧
      Nat.card {a : NonconstantCoefficients D | a∈U ∧ T a=y}≤N := by
    have h := hN ψ Γ U (E.symm y) hψ hψ0 hReg
    have he : {a : NonconstantCoefficients D | a∈U ∧ T a=y} =
        {a : NonconstantCoefficients D | a∈U ∧ F a=E.symm y} := by
      ext a
      exact and_congr_right (fun _ => E.apply_eq_iff_eq_symm_apply)
    rw [he]
    exact h
  exact finite_multiplicity_measure_le volume T U Q hU hQ hMap (fderiv ℝ T)
    hDer δ hδ hd N hFin

end PaperI.StrongAtlas
