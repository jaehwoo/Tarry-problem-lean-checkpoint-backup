import PaperILean.GaussAtlasCanonicalComparison
import PaperILean.GaussAtlasModelData

/-! An explicit complete-coefficient comparison window, using only the
conditioned raw linear pivot readouts at the normalized model. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Metric Set CollarNet StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology BigOperators

private def seedCenterLinear (k : ℕ) : GaussData (2*k) →L[ℝ] Tangent :=
  let Z := ContinuousLinearMap.fst ℝ (GaussSeedIndex (2*k) → ℝ) (GaussDirectionIndex → ℝ)
  ContinuousLinearMap.pi fun i => ∑ e : TangentExponent (2*k),
    ((0:ℝ)^(e.val 0)*(0:ℝ)^(e.val 1)) • (ContinuousLinearMap.proj (i,e)).comp Z

private theorem seedCenterLinear_apply (k : ℕ) (d : GaussData (2*k)) :
    seedCenterLinear k d = fixedGaussSeed k (2*k) d 0 := by
  ext i
  simp [seedCenterLinear,fixedGaussSeed,readGaussSeed_eq,ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  ring

def centeredData (k : ℕ) (H : ℝ) : Set (GaussData (2*k)) :=
  closedBall 0 H ∩ (LinearMap.ker (seedCenterLinear k).toLinearMap : Set (GaussData (2*k)))

theorem centeredData_mem {k : ℕ} {H : ℝ} (a : GaussData (2*k)) :
    a ∈ centeredData k H ↔ ‖a‖ ≤ H ∧ fixedGaussSeed k (2*k) a 0=0 := by
  unfold centeredData
  rw [mem_inter_iff,mem_closedBall,dist_zero_right,SetLike.mem_coe,LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe,seedCenterLinear_apply]

private def normalPivotCLM (k n : ℕ) : FullCoefficients k →L[ℝ] ℝ :=
  (normalPivotLinear k n).toContinuousLinearMap

private def gaussNumeratorCLM (k n : ℕ) : FullCoefficients k →L[ℝ] ℝ :=
  (gaussNumeratorLinear k n).toContinuousLinearMap

def pivotOperatorSize (k n : ℕ) : ℝ := 1+‖normalPivotCLM k n‖+‖gaussNumeratorCLM k n‖

theorem pivotOperatorSize_ge_one (k n : ℕ) : 1 ≤ pivotOperatorSize k n := by
  unfold pivotOperatorSize
  linarith only [norm_nonneg (normalPivotCLM k n),norm_nonneg (gaussNumeratorCLM k n)]

def pivotComparisonRadius (k n : ℕ) (H : ℝ) : ℝ := (4*pivotOperatorSize k n*H^2)⁻¹

def completeComparisonSize (k n : ℕ) (H : ℝ) : ℝ := 4*pivotOperatorSize k n*H^3

def completeComparisonWindow (k n : ℕ) (F₀ : FullCoefficients k) (H : ℝ) :
    Set (GaussParameters k (GaussData (2*k))) :=
  (closedBall F₀ (pivotComparisonRadius k n H) ∩ (physicalGaussSlice k n : Set (FullCoefficients k))) ×ˢ
    centeredData k H

private theorem simple_window_linear_estimates (k n : ℕ) (H : ℝ) (hH : 1 ≤ H)
    (F₀ F : FullCoefficients k) (hF₀ : ‖F₀‖ ≤ H)
    (hκ : H⁻¹ ≤ |normalPivotLinear k n F₀|)
    (hyy : (H^2)⁻¹ ≤ |gaussNumeratorLinear k n F₀|)
    (hNear : ‖F-F₀‖ ≤ pivotComparisonRadius k n H) :
    ‖F‖ ≤ 2*H ∧ (2*H)⁻¹ ≤ |normalPivotLinear k n F| ∧
    (2*H^2)⁻¹ ≤ |gaussNumeratorLinear k n F| ∧
    |normalPivotLinear k n F/gaussNumeratorLinear k n F| ≤ completeComparisonSize k n H := by
  let M := pivotOperatorSize k n
  have hM := pivotOperatorSize_ge_one k n
  have hH0 := zero_lt_one.trans_le hH
  have hM0 := zero_lt_one.trans_le hM
  have hRad : pivotComparisonRadius k n H ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hM) (one_le_pow₀ hH)
  have hF : ‖F‖ ≤ 2*H := by
    rw [show F=(F-F₀)+F₀ by abel]
    exact (norm_add_le _ _).trans (by linarith only [hNear.trans hRad,hF₀,hH])
  have hOp₁ : ‖normalPivotCLM k n‖ ≤ M := by
    dsimp only [M,pivotOperatorSize]
    linarith only [norm_nonneg (gaussNumeratorCLM k n)]
  have hOp₂ : ‖gaussNumeratorCLM k n‖ ≤ M := by
    dsimp only [M,pivotOperatorSize]
    linarith only [norm_nonneg (normalPivotCLM k n)]
  have hc : M*pivotComparisonRadius k n H = (4*H^2)⁻¹ := by
    change M*(4*M*H^2)⁻¹ = _
    field_simp
    ring
  have hErr (P : FullCoefficients k →L[ℝ] ℝ) (hP : ‖P‖ ≤ M) :
      |P F-P F₀| ≤ (4*H^2)⁻¹ := by
    rw [← map_sub,← Real.norm_eq_abs]
    exact (P.le_opNorm _).trans ((mul_le_mul hP hNear (norm_nonneg _) hM0.le).trans_eq hc)
  have hE₁ : |normalPivotLinear k n F-normalPivotLinear k n F₀| ≤ (4*H^2)⁻¹ := hErr _ hOp₁
  have hE₂ : |gaussNumeratorLinear k n F-gaussNumeratorLinear k n F₀| ≤ (4*H^2)⁻¹ := hErr _ hOp₂
  have ha : (4*H^2)⁻¹ ≤ (2*H)⁻¹ := by
    apply inv_anti₀ (by positivity)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hH) hH0.le,hH]
  have hb : (4*H^2)⁻¹ ≤ (2*H^2)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (by positivity)
  have he₁ : (2*H)⁻¹+(2*H)⁻¹ = H⁻¹ := by rw [mul_inv]; ring
  have he₂ : (2*H^2)⁻¹+(2*H^2)⁻¹ = (H^2)⁻¹ := by rw [mul_inv]; ring
  have hκL : (2*H)⁻¹ ≤ |normalPivotLinear k n F| := by
    have h := abs_sub_abs_le_abs_sub (normalPivotLinear k n F₀) (normalPivotLinear k n F)
    rw [abs_sub_comm (normalPivotLinear k n F₀) (normalPivotLinear k n F)] at h
    linarith only [h,hE₁.trans ha,hκ,he₁]
  have hyyL : (2*H^2)⁻¹ ≤ |gaussNumeratorLinear k n F| := by
    have h := abs_sub_abs_le_abs_sub (gaussNumeratorLinear k n F₀) (gaussNumeratorLinear k n F)
    rw [abs_sub_comm (gaussNumeratorLinear k n F₀) (gaussNumeratorLinear k n F)] at h
    linarith only [h,hE₂.trans hb,hyy,he₂]
  refine ⟨hF,hκL,hyyL,?_⟩
  have hκU : |normalPivotLinear k n F| ≤ M*(2*H) := by
    have h := (normalPivotCLM k n).le_opNorm F
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul hOp₁ hF (norm_nonneg _) hM0.le)
  have hyin : |gaussNumeratorLinear k n F|⁻¹ ≤ 2*H^2 := by
    have h := inv_anti₀ (by positivity : (0:ℝ)<(2*H^2)⁻¹) hyyL
    simpa only [inv_inv] using h
  rw [abs_div,div_eq_mul_inv]
  exact (mul_le_mul hκU hyin (by positivity) (by positivity)).trans_eq
    (by change M*(2*H)*(2*H^2)=4*M*H^3; ring)

theorem completeComparisonWindow_conditioned {k n : ℕ} (H : ℝ) (hH : 1 ≤ H)
    (F₀ : FullCoefficients k) (hF₀ : ‖F₀‖ ≤ H)
    (hκ : H⁻¹ ≤ |normalPivotLinear k n F₀|)
    (hyy : (H^2)⁻¹ ≤ |gaussNumeratorLinear k n F₀|) :
    NormalizedGaussComparison k n (selectedPhysicalGraph k n) (selectedGaussInverse k n)
      (completeComparisonSize k n H) (completeComparisonWindow k n F₀ H) := by
  let K := completeComparisonWindow k n F₀ H
  have hS : 2*H ≤ completeComparisonSize k n H := by
    have hM := pivotOperatorSize_ge_one k n
    have h1 : H ≤ H^3 := by
      conv_lhs => rw [← pow_one H]
      exact pow_le_pow_right₀ hH (by omega : (1:ℕ) ≤ 3)
    unfold completeComparisonSize
    nlinarith only [hM,h1,hH,mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ H^3 by positivity)]
  have hh (q : GaussParameters k (GaussData (2*k))) (hq : q ∈ K) :=
    simple_window_linear_estimates k n H hH F₀ q.1 hF₀ hκ hyy (by simpa only [mem_closedBall,dist_eq_norm] using hq.1.1)
  have hA : Convex ℝ (centeredData k H) :=
    (convex_closedBall 0 H).inter (LinearMap.ker (seedCenterLinear k).toLinearMap).convex
  have hC : Convex ℝ K := ((convex_closedBall _ _).inter (physicalGaussSlice k n).convex).prod hA
  refine canonical_normalized_comparison _ _ _ K hC (by linarith) ?_ ?_ (fun q hq => hq.1.2) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Prod.norm_def,max_le_iff,norm_zero,Prod.norm_def,max_le_iff]
    exact ⟨⟨(hh q hq).1.trans hS,by linarith [(centeredData_mem q.2).mp hq.2 |>.1]⟩,by linarith⟩
  · intro q hq
    exact (fixedGaussSeed_applies k (2*k) q.1 q.2 0).symm.trans ((centeredData_mem q.2).mp hq.2).2
  · intro q hq
    exact abs_pos.mp ((by positivity : (0:ℝ)<(2*H)⁻¹).trans_le (hh q hq).2.1)
  · intro q hq
    have hb := inv_anti₀ (by positivity : (0:ℝ)<(2*H)⁻¹) (hh q hq).2.1
    rw [inv_inv] at hb
    simpa only [abs_inv] using hb.trans hS
  · intro q hq
    exact abs_pos.mp ((by positivity : (0:ℝ)<(2*H^2)⁻¹).trans_le (hh q hq).2.2.1)
  · exact fun q hq => (hh q hq).2.2.2

end PaperI.GaussAtlas
