import PaperILean.OriginalModelBoxCoefficientMargin
import PaperILean.ModelPhysicalSingularTransport
import PaperILean.OriginalModelBoxReality

/-! Quantitative outer admissibility for the actual moving phase, center,
and physical matrix in a fixed RQ presentation. -/

noncomputable section
namespace PaperI
open Matrix Set Metric

def originalModelBoxCorrection (b d : OriginalComplexNullParameters → ℂ)
    (p : OriginalRealNullParameters) : Fin 6 → ℝ :=
  let u := originalNullRealDs (originalNullRealRestriction b) p
  let v := originalNullRealDt (originalNullRealRestriction b) p
  let η := originalNullRealRestriction d p
  ![u,v+η*u,originalNullRealRestriction b p,η,0,0]

def originalModelBoxActualFrame (r B γ : ℝ) (b d : OriginalComplexNullParameters → ℂ)
    (p : OriginalRealNullParameters) : Fin 6 → ℝ :=
  originalUpperAffineComp (originalNullModelFlow r B γ p.1 p.2) (originalModelBoxCorrection b d p)

theorem originalModelBoxActualFrame_center (r B γ : ℝ) (b d : OriginalComplexNullParameters → ℂ)
    (p : OriginalRealNullParameters) :
    ![originalModelBoxActualFrame r B γ b d p 2,originalModelBoxActualFrame r B γ b d p 4,
      originalModelBoxActualFrame r B γ b d p 5] =
      ![originalNullModelGraph r B γ b p,(originalNullModelParameters γ p).1,p.2] := by
  ext i
  fin_cases i <;> simp [originalModelBoxActualFrame, originalUpperAffineComp, originalNullModelFlow,
    originalModelBoxCorrection, originalNullModelGraph, originalNullModelParameters, add_comm]

theorem originalModelBox_correction_bound (b d : OriginalComplexNullParameters → ℂ)
    (R E D : ℝ) (p : OriginalRealNullParameters) (hp : p ∈ ball 0 R)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (hb : AnalyticOnNhd ℂ b (ball 0 R))
    (hb₀ : ‖b (originalNullRealEmbedding p)‖ ≤ E)
    (hb₁ : ‖iteratedFDeriv ℂ 1 b (originalNullRealEmbedding p)‖ ≤ E)
    (hd₀ : ‖d (originalNullRealEmbedding p)‖ ≤ D) :
    ‖originalModelBoxCorrection b d p‖ ≤ 2*E+D := by
  have hpe : originalNullRealEmbedding p ∈ ball (0 : OriginalComplexNullParameters) R := by
    simpa only [Metric.mem_ball, dist_zero_right, originalNullRealEmbedding_norm] using hp
  have hbDiff := (hb _ hpe).differentiableAt
  have hs : |originalNullRealDs (originalNullRealRestriction b) p| ≤ E := by
    rw [originalNullRealDs_restrict b hbDiff]
    exact (Complex.abs_re_le_norm _).trans ((originalModelBoxDs_bound b _).trans hb₁)
  have ht : |originalNullRealDt (originalNullRealRestriction b) p| ≤ E := by
    rw [originalNullRealDt_restrict b hbDiff]
    have hnt : ‖originalModelBoxDt b (originalNullRealEmbedding p)‖ ≤ E := by
      have hh := (fderiv ℂ b (originalNullRealEmbedding p)).le_opNorm ((0,1) : OriginalComplexNullParameters)
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at hb₁
      exact (by simpa [originalModelBoxDt, Prod.norm_def] using hh : _ ≤ _).trans hb₁
    exact (Complex.abs_re_le_norm _).trans hnt
  have hv : |originalNullRealRestriction d p| ≤ D := (Complex.abs_re_le_norm _).trans hd₀
  have hu : |originalNullRealRestriction b p| ≤ E := (Complex.abs_re_le_norm _).trans hb₀
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 2*E+D)).mpr
  intro i
  fin_cases i
  · change |originalNullRealDs (originalNullRealRestriction b) p| ≤ _
    linarith
  · change |originalNullRealDt (originalNullRealRestriction b) p + originalNullRealRestriction d p *
        originalNullRealDs (originalNullRealRestriction b) p| ≤ _
    have hprod : |originalNullRealRestriction d p * originalNullRealDs (originalNullRealRestriction b) p| ≤ E := by
      rw [abs_mul]
      exact (mul_le_mul hv hs (abs_nonneg _) hD).trans (mul_le_of_le_one_left hE hD1)
    have hh := (abs_add _ _).trans (add_le_add ht hprod)
    linarith
  · change |originalNullRealRestriction b p| ≤ _
    linarith
  · change |originalNullRealRestriction d p| ≤ _
    linarith
  · change |(0 : ℝ)| ≤ _
    simp; linarith
  · change |(0 : ℝ)| ≤ _
    simp; linarith

theorem originalModelBox_modelFrame_bound (r B γ H R : ℝ) (hH : 1 ≤ H) (hR : 0 ≤ R)
    (hr : |r| ≤ H) (hB : |B| ≤ H) (hγ : |γ| ≤ H)
    (p : OriginalRealNullParameters) (hp : ‖p‖ ≤ R) :
    ‖originalNullModelFlow r B γ p.1 p.2‖ ≤ originalModelBoxSize H R := by
  have hs : |p.1| ≤ R := (le_max_left _ _).trans hp
  have ht : |p.2| ≤ R := (le_max_right _ _).trans hp
  have hH0 : 0 ≤ H := by linarith
  let J := H^2*(1+R)^3
  have hsize : originalModelBoxSize H R = 10*J := by dsimp [originalModelBoxSize,J]; ring
  have h1 : 1 ≤ J := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) (one_le_pow₀ (by linarith))
  have hH2 : H ≤ H^2 := by nlinarith [mul_nonneg hH0 (sub_nonneg.mpr hH)]
  have hR0 : R ≤ (1+R)^3 := by nlinarith [mul_nonneg hR (sq_nonneg R)]
  have hR2 : R^2 ≤ (1+R)^3 := by nlinarith [mul_nonneg hR (sq_nonneg R)]
  have hR' : R ≤ J := hR0.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hH))
  have hHR : H*R ≤ J := mul_le_mul hH2 hR0 hR (sq_nonneg _)
  have hHr2 : H*R^2 ≤ J := mul_le_mul hH2 hR2 (sq_nonneg _) (sq_nonneg _)
  have hHHr2 : H*H*R^2 ≤ J := by rw [← pow_two]; exact mul_le_mul_of_nonneg_left hR2 (sq_nonneg _)
  have hMul (a t : ℝ) (ha : |a| ≤ H) (ht : |t| ≤ R) : |a*t| ≤ H*R := by
    rw [abs_mul]
    exact mul_le_mul ha ht (abs_nonneg _) hH0
  have hc (i : Fin 3) :
      ‖originalNullModelFiber (r : ℂ) (B : ℂ) (γ : ℂ) (originalNullRealEmbedding p) 0 i‖ ≤
      originalModelBoxSize H R :=
    originalModelBox_fiber_bound r B γ H R hH hR hr hB hγ _
      (by rwa [originalNullRealEmbedding_norm]) 0 (by simp) i
  apply (pi_norm_le_iff_of_nonneg (by unfold originalModelBoxSize; positivity)).mpr
  intro i
  fin_cases i
  · change |r*p.1+B*p.2| ≤ _
    have h := (abs_add _ _).trans (add_le_add (hMul r p.1 hr hs) (hMul B p.2 hB ht))
    rw [hsize]
    linarith only [h,hHR,h1]
  · change |B*p.1+B*γ*p.2^2/2| ≤ _
    have h := (abs_add _ _).trans (add_le_add (hMul B p.1 hB hs)
      (show |B*γ*p.2^2/2| ≤ H*H*R^2/2 by
        rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
        exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul hB hγ (abs_nonneg _) hH0)
          (pow_le_pow_left₀ (abs_nonneg _) ht _) (sq_nonneg _) (mul_nonneg hH0 hH0)) (by norm_num)))
    rw [hsize]
    linarith only [h,hHR,hHHr2,h1]
  · change |originalNullModelCenter r B γ p.1 p.2| ≤ _
    have hcc : originalNullModelFiber (r : ℂ) (B : ℂ) (γ : ℂ) (originalNullRealEmbedding p) 0 0 =
        ((originalNullModelCenter r B γ p.1 p.2 : ℝ) : ℂ) := by
      simp [originalNullModelFiber, originalNullRealEmbedding, originalNullModelCenter]
    have hh := hc (0 : Fin 3)
    rw [hcc, Complex.norm_real, Real.norm_eq_abs] at hh
    exact hh
  · change |γ*p.2| ≤ _
    have h := hMul γ p.2 hγ ht
    rw [hsize]
    linarith only [h,hHR,h1]
  · change |p.1+γ*p.2^2/2| ≤ _
    have h := (abs_add _ _).trans (add_le_add hs (show |γ*p.2^2/2| ≤ H*R^2/2 by
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact div_le_div_of_nonneg_right (mul_le_mul hγ (pow_le_pow_left₀ (abs_nonneg _) ht _)
        (sq_nonneg _) hH0) (by norm_num)))
    rw [hsize]
    linarith only [h,hR',hHr2,h1]
  · change |p.2| ≤ _
    rw [hsize]
    linarith only [ht,hR',h1]

theorem originalModelBox_coefficients_retained {k : ℕ} (F F₀ : CoefficientSpace k)
    (g₀ g₁ : Fin 6 → ℝ) (C₀ C₁ E H δ : ℝ)
    (h0 : 0 ≤ C₀)
    (hmodel : originalUpperCoefficientPullback F₀ g₀ = F₀)
    (hpert : coefficientEuclideanNorm (F-F₀) ≤ δ)
    (hop : ∀ G : CoefficientSpace k,
      coefficientEuclideanNorm (originalUpperCoefficientPullback G (originalUpperAffineComp g₀ g₁)) ≤
        C₀*coefficientEuclideanNorm G)
    (hclose : coefficientEuclideanNorm (originalUpperCoefficientPullback F₀ g₁-F₀) ≤ C₁*E*H) :
    coefficientEuclideanNorm (originalUpperCoefficientPullback F (originalUpperAffineComp g₀ g₁)-F₀) ≤
      C₀*δ+C₁*E*H := by
  apply (coefficientEuclideanNorm_sub_le _ (originalUpperCoefficientPullback F₀ g₁-F₀)).trans
  have he : originalUpperCoefficientPullback F (originalUpperAffineComp g₀ g₁)-F₀-
      (originalUpperCoefficientPullback F₀ g₁-F₀) =
      originalUpperCoefficientPullback (F-F₀) (originalUpperAffineComp g₀ g₁) := by
    rw [originalUpperCoefficientPullback_sub]
    rw [← originalUpperCoefficientPullback_comp F₀, hmodel]
    abel
  rw [he]
  exact add_le_add ((hop (F-F₀)).trans (mul_le_mul_of_nonneg_left hpert h0)) hclose

def originalModelBoxFrameBound (H M : ℝ) : ℝ := 1+3*originalModelBoxSize H (20*M)

def originalModelBoxInverseBound (H M : ℝ) : ℝ :=
  originalModelBoxFrameBound H M * (1+originalModelBoxFrameBound H M)^2

def originalModelBoxPhysicalFactor (H M : ℝ) : ℝ := 3*originalModelBoxInverseBound H M

def originalModelBoxCoefficientFactor (k : ℕ) (C H M : ℝ) : ℝ :=
  C*(3*(1+originalModelBoxInverseBound H M))^(2*k)

theorem originalModelBoxFrameBound_one (H M : ℝ) (hH : 1 ≤ H) (hM : 0 ≤ M) :
    1 ≤ originalModelBoxFrameBound H M := by
  have h : 0 ≤ 3*originalModelBoxSize H (20*M) := by unfold originalModelBoxSize; positivity
  unfold originalModelBoxFrameBound
  linarith

theorem originalModelBoxFrameBound_le_inverse (H M : ℝ) (hH : 1 ≤ H) (hM : 0 ≤ M) :
    originalModelBoxFrameBound H M ≤ originalModelBoxInverseBound H M := by
  have h := originalModelBoxFrameBound_one H M hH hM
  exact le_mul_of_one_le_right (zero_le_one.trans h) (one_le_pow₀ (by linarith))

theorem originalModelBoxPhysicalFactor_one (H M : ℝ) (hH : 1 ≤ H) (hM : 0 ≤ M) :
    1 ≤ originalModelBoxPhysicalFactor H M := by
  have h := (originalModelBoxFrameBound_one H M hH hM).trans
    (originalModelBoxFrameBound_le_inverse H M hH hM)
  unfold originalModelBoxPhysicalFactor
  linarith

theorem originalModelBoxCoefficientFactor_one (k : ℕ) (C H M : ℝ) (hC : 1 ≤ C)
    (hH : 1 ≤ H) (hM : 0 ≤ M) : 1 ≤ originalModelBoxCoefficientFactor k C H M := by
  have h := (originalModelBoxFrameBound_one H M hH hM).trans
    (originalModelBoxFrameBound_le_inverse H M hH hM)
  exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith))

theorem originalModelBox_frame_bounds (r B γ H M : ℝ) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (hr : |r| ≤ H) (hB : |B| ≤ H) (hγ : |γ| ≤ H)
    (b d : OriginalComplexNullParameters → ℂ) (p : OriginalRealNullParameters)
    (hp : ‖p‖ ≤ 20*M) (hc : ‖originalModelBoxCorrection b d p‖ ≤ 1) :
    ‖originalModelBoxActualFrame r B γ b d p‖ ≤ originalModelBoxFrameBound H M ∧
    ‖originalUpperAffineInv (originalModelBoxActualFrame r B γ b d p)‖ ≤ originalModelBoxInverseBound H M := by
  have hH0 : 0 ≤ H := by linarith
  have h0 : 0 ≤ originalModelBoxSize H (20*M) := by unfold originalModelBoxSize; positivity
  have hflow := originalModelBox_modelFrame_bound r B γ H (20*M) hH (by positivity) hr hB hγ p hp
  have hf := originalUpperAffineComp_norm_bound _ _ _ 1 h0 zero_le_one hflow hc
  have hA : ‖originalModelBoxActualFrame r B γ b d p‖ ≤ originalModelBoxFrameBound H M := by
    unfold originalModelBoxFrameBound
    exact hf.trans_eq (by ring)
  exact ⟨hA, originalUpperAffineInv_norm_bound _ _ ((norm_nonneg _).trans hA) hA⟩

def originalModelBoxPhysicalFrame (B : PositiveFrame) (g : Fin 6 → ℝ) : PositiveFrame :=
  ⟨B.val * originalUpperLinearMatrix g, by
    rw [Matrix.det_mul, show (originalUpperLinearMatrix g).det = 1 by
      simp [originalUpperLinearMatrix, Matrix.det_fin_three], mul_one]
    exact B.property⟩

def originalModelBoxPhysicalCenter (q : PhysicalSpace) (B : PositiveFrame) (g : Fin 6 → ℝ) : PhysicalSpace :=
  q+B.val *ᵥ ![g 2,g 4,g 5]

theorem originalModelBox_physical_transport (q : PhysicalSpace) (B : PositiveFrame) (g : Fin 6 → ℝ)
    (H M : ℝ) (hH : 1 ≤ H) (hM : 0 ≤ M)
    (hg : ‖g‖ ≤ originalModelBoxFrameBound H M)
    (hgi : ‖originalUpperAffineInv g‖ ≤ originalModelBoxInverseBound H M)
    (e : Fin 3 → ℝ) (he : HasFrameSingularValues B e) (he₀ : e 0 ≤ e 1) (he₁ : e 1 ≤ e 2) :
    let B' := originalModelBoxPhysicalFrame B g
    let q' := originalModelBoxPhysicalCenter q B g
    let D := originalModelBoxPhysicalFactor H M
    physicalEuclideanNorm q' ≤ physicalEuclideanNorm q+D*matrixFullHSNorm B.val ∧
    matrixFullHSNorm B'.val ≤ D*matrixFullHSNorm B.val ∧ B'.val.det = B.val.det ∧
    ∃ e' : Fin 3 → ℝ, HasFrameSingularValues B' e' ∧ e' 0 ≤ e' 1 ∧ e' 1 ≤ e' 2 ∧
      ∀ i, e i / D ≤ e' i ∧ e' i ≤ D * e i := by
  dsimp only
  let T := originalModelBoxInverseBound H M
  let D := originalModelBoxPhysicalFactor H M
  have hT : 1 ≤ T := (originalModelBoxFrameBound_one H M hH hM).trans
    (originalModelBoxFrameBound_le_inverse H M hH hM)
  have hD : 0 < D := by dsimp [D,originalModelBoxPhysicalFactor]; linarith
  have hgT : ‖g‖ ≤ T := hg.trans (originalModelBoxFrameBound_le_inverse H M hH hM)
  have hv := originalUpper_center_euclidean_bound g T (by linarith) hgT
  have hB := originalUpper_linear_hs_bound g T hT hgT
  have hBi := originalUpper_linear_hs_bound (originalUpperAffineInv g) T hT hgi
  let B' := originalModelBoxPhysicalFrame B g
  obtain ⟨e',_,he'₀,he'₁,he'⟩ := exists_ordered_frameSingularValues B'
  refine ⟨?_,?_,?_,e',he',he'₀,he'₁,?_⟩
  · unfold originalModelBoxPhysicalCenter
    have htriangle (a b : PhysicalSpace) : physicalEuclideanNorm (a+b) ≤
        physicalEuclideanNorm a+physicalEuclideanNorm b := by
      simp only [physicalEuclideanNorm, coordinateL2Norm_eq_norm, map_add]
      exact norm_add_le _ _
    apply (htriangle _ _).trans
    apply add_le_add_left
    apply (physicalEuclideanNorm_mulVec_le_fullHS _ _).trans
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left hv (matrixFullHSNorm_nonneg _)
  · change matrixFullHSNorm (B.val*originalUpperLinearMatrix g) ≤ D*matrixFullHSNorm B.val
    rw [mul_comm D]
    exact (SectionIntervalTransport.matrixFullHSNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hB (matrixFullHSNorm_nonneg _))
  · change (B.val * originalUpperLinearMatrix g).det = B.val.det
    simp [Matrix.det_mul, originalUpperLinearMatrix, Matrix.det_fin_three]
  · exact originalUpper_ordered_physical_singular_values B B' g e e' rfl he he' he₀ he₁ he'₀ he'₁
      D D hD.le hD (by rwa [originalUpper_physical_matrix_fullHS_transpose])
      (by rwa [originalUpper_physical_matrix_fullHS_transpose])

def originalModelBoxOuterPhysicalCondition {k : ℕ} (q : PhysicalSpace) (B : PositiveFrame)
    (e : Fin 3 → ℝ) (F : CoefficientSpace k) (g : Fin 6 → ℝ) (H M C a : ℝ) : Prop :=
  let L := originalModelBoxCoefficientFactor k C H M
  let D := originalModelBoxPhysicalFactor H M
  let q' := originalModelBoxPhysicalCenter q B g
  let B' := originalModelBoxPhysicalFrame B g
  physicalEuclideanNorm q' ≤ physicalEuclideanNorm q +D*matrixFullHSNorm B.val ∧
  matrixFullHSNorm B'.val ≤ D*matrixFullHSNorm B.val ∧ B'.val.det = B.val.det ∧
  (∃ e', HasFrameSingularValues B' e' ∧ e' 0 ≤ e' 1 ∧ e' 1 ≤ e' 2 ∧
    ∀ i, e i / D ≤ e' i ∧ e' i ≤ D*e i) ∧
  (∀ u : PhysicalSpace, (a/(L*D))^2 * physicalEuclideanNorm u^2 ≤
    coefficientEuclideanNorm (directionalCoefficientMap k u (originalUpperCoefficientPullback F g))^2 +
      physicalEuclideanNorm (B'.val *ᵥ u)^2)

theorem originalModelBox_outer_physical {k : ℕ} (q : PhysicalSpace) (B : PositiveFrame) (e : Fin 3 → ℝ)
    (he : HasFrameSingularValues B e) (he₀ : e 0 ≤ e 1) (he₁ : e 1 ≤ e 2) (F : CoefficientSpace k)
    (g : Fin 6 → ℝ) (H M C a : ℝ) (hH : 1 ≤ H) (hM : 0 ≤ M) (hC : 1 ≤ C)
    (hOp : ∀ T : ℝ, 0 ≤ T → ∀ (G : CoefficientSpace k) (h : Fin 6 → ℝ),
      ‖h‖ ≤ T → coefficientEuclideanNorm (originalUpperCoefficientPullback G h) ≤
        C*(3*(1+T))^(2*k)*coefficientEuclideanNorm G)
    (hg : ‖g‖ ≤ originalModelBoxFrameBound H M)
    (hgi : ‖originalUpperAffineInv g‖ ≤ originalModelBoxInverseBound H M)
    (hstop : ∀ u : PhysicalSpace, a^2 * physicalEuclideanNorm u^2 ≤
      coefficientEuclideanNorm (directionalCoefficientMap k u F)^2 + physicalEuclideanNorm (B.val *ᵥ u)^2) :
    originalModelBoxOuterPhysicalCondition q B e F g H M C a := by
  obtain ⟨hcen,hmat,hdet,hshape⟩ := originalModelBox_physical_transport q B g H M hH hM hg hgi e he he₀ he₁
  have hD := originalModelBoxPhysicalFactor_one H M hH hM
  have hL := originalModelBoxCoefficientFactor_one k C H M hC hH hM
  have hT : 1 ≤ originalModelBoxInverseBound H M :=
    (originalModelBoxFrameBound_one H M hH hM).trans (originalModelBoxFrameBound_le_inverse H M hH hM)
  refine ⟨hcen,hmat,hdet,hshape,?_⟩
  exact originalUpper_augmented_stop_transport F B.val g a _ _ hL hD
    (fun G => hOp _ (by linarith) G _ hgi) (originalUpper_linear_hs_bound _ _ hT hgi) hstop

end PaperI
