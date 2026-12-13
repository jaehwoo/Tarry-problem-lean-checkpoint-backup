import PaperILean.OriginalWideRibbonOutputBox
import PaperILean.OriginalWideRibbonIncidenceTags
import PaperILean.OriginalWideRibbonFlatSlice

/-! The measurable free domains of fixed tags are formed by the actual
root germ, physical normalization, determinant and output-box tests. -/

noncomputable section
namespace PaperI.WideRibbon
open Filter Set MeasureTheory Matrix OrderMSlice OrderMIncidence NullSlice
open StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology Matrix ENNReal

def tagLocalRoot {k : ℕ} (m N : ℕ) (Γ : CoefficientSpace k × Tangent → ℝ) :
    Set (CoefficientSpace k × Tangent) :=
  {p | ContDiffAt ℝ N Γ p ∧
    ∀ᶠ q in 𝓝 p, originalNormalPhase q.1 (m-1) ![Γ q,q.2 0,q.2 1]=0}

theorem isOpen_tagLocalRoot {k : ℕ} (m N : ℕ) (Γ : CoefficientSpace k × Tangent → ℝ) :
    IsOpen (tagLocalRoot m N Γ) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨V,hV,hO,hpV⟩ := eventually_nhds_iff.mp hp.2
  filter_upwards [hO.mem_nhds hpV,hp.1.eventually (ENat.natCast_ne_coe_top N)] with q hq hΓ
  exact ⟨hΓ,Filter.Eventually.mono (hO.mem_nhds hq) hV⟩

def tagSmoothData {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (m N : ℕ)
    (raw : CoefficientSpace k → CoefficientSpace k) (Γ : CoefficientSpace k × Tangent → ℝ) :
    Set (FreeCoordinates r) :=
  {u | ContDiffAt ℝ 1 raw (zeroNormal r u) ∧ (zeroNormal r u,0) ∈ tagLocalRoot m N Γ}

theorem isOpen_tagSmoothData {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (m N : ℕ)
    (raw : CoefficientSpace k → CoefficientSpace k) (Γ : CoefficientSpace k × Tangent → ℝ) :
    IsOpen (tagSmoothData r m N raw Γ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  have hΓ : ∀ᶠ v in 𝓝 u, (zeroNormal r v,0) ∈ tagLocalRoot m N Γ := by
    have hC : ContinuousAt (fun v : FreeCoordinates r => (zeroNormal r v,(0:Tangent))) u :=
      (zeroNormal r).continuous.continuousAt.prodMk continuousAt_const
    exact hC.eventually ((isOpen_tagLocalRoot m N Γ).mem_nhds hu.2)
  filter_upwards [hΓ,(zeroNormal r).continuous.continuousAt.eventually
    (hu.1.eventually (by simp))] with v hv hraw
  exact ⟨hraw,hv⟩

private theorem measurable_relative_preimage {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {O : Set α} (hO : MeasurableSet O) {f : α → β} (hf : ContinuousOn f O)
    {R : Set β} (hR : MeasurableSet R) (v : β) : MeasurableSet (O ∩ f ⁻¹' R) := by
  classical
  have hM : Measurable (O.piecewise f (fun _ => v)) :=
    hf.measurable_piecewise continuousOn_const hO
  have hEq : O ∩ f ⁻¹' R = O ∩ (O.piecewise f (fun _ => v)) ⁻¹' R := by
    ext x
    by_cases hx : x∈O <;> simp [Set.piecewise,hx]
  rw [hEq]
  exact hO.inter (hM hR)

def tagPositiveDetDomain {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (m N : ℕ)
    (raw : CoefficientSpace k → CoefficientSpace k) (Γ : CoefficientSpace k × Tangent → ℝ)
    (B : Set (FreeCoordinates r)) (output : FreeCoordinates r → FreeCoordinates r)
    (η δ : ℝ) (Bstar : ℝ) : Set (FreeCoordinates r) :=
  tagSmoothData r m N raw Γ ∩
    {u | Γ (zeroNormal r u,0)=0 ∧ η≤|originalNormalPhase (zeroNormal r u) m 0| ∧
      δ≤|(fderiv ℝ raw (zeroNormal r u)).det| ∧
      coefficientEuclideanNorm (zeroNormal r u)≤Bstar ∧ output u∈B ∧
      rawCurvatureAt .null m (zeroNormal r u)≠0}

theorem wide_normal_value_at_zero_continuous {k m : ℕ} (hm : 1≤m) (hk : m+2≤k) :
    Continuous (fun F : CoefficientSpace k => originalNormalPhase F m 0) := by
  let hm' : 2≤m+1 := by omega
  have he (F : CoefficientSpace k) : originalNormalPhase F m 0 =
      rawRowFactor .null (m+1) 0 * F (rowIndex .null hm' hk 0) := by
    rw [← parentRows_coeff .null hm' hk F 0]
    rw [originalNormalPhase_eq_eval]
    change MvPolynomial.eval 0 (originalNormalPolynomial F m) =
      MvPolynomial.eval 0 (originalNormalPolynomial F (m+1-1))
    rw [Nat.add_sub_cancel]
  simp_rw [he]
  exact continuous_const.mul (continuous_apply _)

theorem wide_raw_mixed_continuous {k m : ℕ} (hm : 2≤m) (hk : m+1≤k) :
    Continuous (fun F : CoefficientSpace k => rawCurvatureAt .null m F) := by
  have he (F : CoefficientSpace k) : rawCurvatureAt .null m F =
      rawRowFactor .gauss m 3 * F (rowIndex .gauss hm hk 3) := by
    rw [← parentRows_coeff .gauss hm hk F 3]
    rfl
  simp_rw [he]
  exact continuous_const.mul (continuous_apply _)

theorem wide_coefficient_norm_continuous (k : ℕ) : Continuous (coefficientEuclideanNorm (k:=k)) := by
  unfold coefficientEuclideanNorm
  exact Real.continuous_sqrt.comp (continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2))

theorem tagPositiveDetDomain_measurable {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (m N : ℕ)
    (raw : CoefficientSpace k → CoefficientSpace k) (Γ : CoefficientSpace k × Tangent → ℝ)
    (B : Set (FreeCoordinates r)) (output : FreeCoordinates r → FreeCoordinates r)
    (η δ Bstar : ℝ) (hB : MeasurableSet B)
    (hκ : Continuous (fun F : CoefficientSpace k => originalNormalPhase F m 0))
    (hMix : Continuous (fun F : CoefficientSpace k => rawCurvatureAt .null m F))
    (hOut : ContinuousOn output (tagSmoothData r m N raw Γ)) :
    MeasurableSet (tagPositiveDetDomain r m N raw Γ B output η δ Bstar) := by
  let O := tagSmoothData r m N raw Γ
  have hO : MeasurableSet O := (isOpen_tagSmoothData r m N raw Γ).measurableSet
  have hh : ContinuousOn (fun u => Γ (zeroNormal r u,(0:Tangent))) O := by
    intro u hu
    have hC : ContinuousAt (fun v : FreeCoordinates r => (zeroNormal r v,(0:Tangent))) u :=
      (zeroNormal r).continuous.continuousAt.prodMk continuousAt_const
    have hg : ContinuousAt Γ (zeroNormal r u,(0:Tangent)) := hu.2.1.continuousAt
    have hh' : ContinuousAt (Γ ∘ fun v : FreeCoordinates r => (zeroNormal r v,(0:Tangent))) u :=
      ContinuousAt.comp_of_eq (f:=fun v : FreeCoordinates r => (zeroNormal r v,(0:Tangent))) hg hC rfl
    exact hh'.continuousWithinAt
  have hd : ContinuousOn (fun u => |(fderiv ℝ raw (zeroNormal r u)).det|) O := by
    intro u hu
    have ht := (hu.1.fderiv_right (m:=0) (by simp)).continuousAt
    exact (continuous_abs.continuousAt.comp (ContinuousLinearMap.continuous_det.continuousAt.comp
      (ht.comp (zeroNormal r).continuous.continuousAt))).continuousWithinAt
  have hF : ContinuousOn (fun u => |originalNormalPhase (zeroNormal r u) m 0|) O :=
    ((continuous_abs.comp hκ).comp (zeroNormal r).continuous).continuousOn
  have hFn : ContinuousOn (fun u => coefficientEuclideanNorm (zeroNormal r u)) O :=
    ((wide_coefficient_norm_continuous k).comp (zeroNormal r).continuous).continuousOn
  have hBmix : ContinuousOn (fun u => rawCurvatureAt .null m (zeroNormal r u)) O :=
    (hMix.comp (zeroNormal r).continuous).continuousOn
  have hm₁ := measurable_relative_preimage hO hh (measurableSet_singleton (0:ℝ)) 0
  have hm₂ := measurable_relative_preimage hO hF (measurableSet_Ici (a:=η)) 0
  have hm₃ := measurable_relative_preimage hO hd (measurableSet_Ici (a:=δ)) 0
  have hm₄ := measurable_relative_preimage hO hFn (measurableSet_Iic (a:=Bstar)) 0
  have hm₅ := measurable_relative_preimage hO hOut hB 0
  have hm₆ := measurable_relative_preimage hO hBmix (measurableSet_singleton (0:ℝ)).compl 0
  convert hm₁.inter (hm₂.inter (hm₃.inter (hm₄.inter (hm₅.inter hm₆)))) using 1
  ext u
  simp only [tagPositiveDetDomain,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_preimage,
    Set.mem_singleton_iff,Set.mem_compl_iff,Set.mem_Ici,Set.mem_Iic,O]
  tauto

end PaperI.WideRibbon
