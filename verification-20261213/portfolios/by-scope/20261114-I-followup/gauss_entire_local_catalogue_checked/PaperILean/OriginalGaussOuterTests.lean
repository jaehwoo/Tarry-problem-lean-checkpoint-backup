import PaperILean.OriginalGaussSmallPhysicalTransport
import PaperILean.PreparedPhysicalNorms

/-! The full augmented norm, full coefficient defect, physical center, ordered
normalized shape and augmented stop stay strictly inside their outer bounds.
The comparison uses the original physical matrix and original full phase. -/
noncomputable section
namespace PaperI
open scoped BigOperators Matrix

def originalGaussAugmentedPullback {k : ℕ} (F : CoefficientSpace k) (q : PhysicalSpace)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (g : Fin 6 → ℝ) : AugmentedState k :=
  (originalUpperCoefficientPullback F g,
    (q + M *ᵥ ![g 2,g 4,g 5], M * originalUpperLinearMatrix g))

private theorem gaussAugmented_norm_blocks {k : ℕ} (F : CoefficientSpace k)
    (q : PhysicalSpace) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    augmentedStateNorm (F,(q,M)) ≤
      coefficientEuclideanNorm F + physicalEuclideanNorm q + matrixFullHSNorm M := by
  have hF := coefficientEuclideanNorm_nonneg F
  have hq := physicalEuclideanNorm_nonneg q
  have hM := matrixFullHSNorm_nonneg M
  apply (sq_le_sq₀ (augmentedStateNorm_nonneg _) (by positivity)).mp
  have he : augmentedStateNorm (F,(q,M))^2 =
      coefficientEuclideanNorm F^2 + physicalEuclideanNorm q^2 + matrixFullHSNorm M^2 := by
    change augmentedStateNorm (F,(q,M))^2 =
      (coefficientEuclideanNorm F)^2 + (physicalEuclideanNorm q)^2 + (matrixFullHSNorm M)^2
    rw [augmentedStateNorm_sq, matrixFullHSNorm_sq,physicalEuclideanNorm,coordinateL2Norm_sq]
  rw [he]
  nlinarith only [mul_nonneg hF hq,mul_nonneg hF hM,mul_nonneg hq hM]

private theorem gaussAugmented_state_components {k : ℕ} (F : CoefficientSpace k)
    (q : PhysicalSpace) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    coefficientEuclideanNorm F ≤ augmentedStateNorm (F,(q,M)) ∧
      matrixFullHSNorm M ≤ augmentedStateNorm (F,(q,M)) := by
  have he : augmentedStateNorm (F,(q,M))^2 =
      (coefficientEuclideanNorm F)^2 + (physicalEuclideanNorm q)^2 + (matrixFullHSNorm M)^2 := by
    rw [augmentedStateNorm_sq,matrixFullHSNorm_sq,physicalEuclideanNorm,coordinateL2Norm_sq]
  constructor
  · apply (sq_le_sq₀ (coefficientEuclideanNorm_nonneg _) (augmentedStateNorm_nonneg _)).mp
    rw [he]
    nlinarith only [sq_nonneg (physicalEuclideanNorm q), sq_nonneg (matrixFullHSNorm M)]
  · apply (sq_le_sq₀ (matrixFullHSNorm_nonneg _) (augmentedStateNorm_nonneg _)).mp
    rw [he]
    nlinarith only [sq_nonneg (physicalEuclideanNorm q), sq_nonneg (coefficientEuclideanNorm F)]

private theorem gaussAugmented_matrix_error (g : Fin 6 → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (hg : ‖g‖ ≤ ε) : matrixFullHSNorm (originalUpperLinearMatrix g - 1) ≤ 3*ε := by
  have hb (i j : Fin 3) : |(originalUpperLinearMatrix g - 1) i j| ≤ ε := by
    have hgi (i : Fin 6) : |g i| ≤ ε := (norm_le_pi_norm g i).trans hg
    fin_cases i <;> fin_cases j <;> simp [originalUpperLinearMatrix,Matrix.one_apply,hε] <;> apply hgi
  apply (sq_le_sq₀ (matrixFullHSNorm_nonneg _) (by positivity)).mp
  rw [matrixFullHSNorm_sq]
  calc
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ε^2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hε).mpr (hb i j)
    _ = _ := by simp; ring

/-- Additive Euclidean error for the literal complete augmented coefficient
vector on one fixed RQ orbit. The constants are independent of the physical
shape or inverse matrix norm. -/
theorem originalGauss_augmented_transport_variation (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (F : CoefficientSpace k) (q : PhysicalSpace) (M : Matrix (Fin 3) (Fin 3) ℝ)
        (g : Fin 6 → ℝ) (H ε : ℝ), 1 ≤ H → 0 ≤ ε → ε ≤ 1 → ‖g‖ ≤ ε →
      augmentedStateNorm (F,(q,M)) ≤ H →
      augmentedStateNorm (originalGaussAugmentedPullback F q M g - (F,(q,M))) ≤ A*H*ε ∧
      coefficientEuclideanNorm (originalUpperCoefficientPullback F g-F) ≤ A*H*ε ∧
      physicalEuclideanNorm (M *ᵥ ![g 2,g 4,g 5]) ≤ A*H*ε ∧
      matrixFullHSNorm (M * originalUpperLinearMatrix g-M) ≤ A*H*ε := by
  obtain ⟨C,hC,hVar⟩ := originalGauss_complete_pullback_variation k
  refine ⟨C+6,by linarith,?_⟩
  intro F q M g H ε hH hε he hg hstate
  have hF := (gaussAugmented_state_components F q M).1.trans hstate
  have hM := (gaussAugmented_state_components F q M).2.trans hstate
  have hcoeff := hVar F H hH hF g 0 (hg.trans he) (by simp)
  rw [originalUpperCoefficientPullback_identity',sub_zero] at hcoeff
  have hc := hcoeff.trans (mul_le_mul_of_nonneg_left hg (by positivity))
  have hcenter : physicalEuclideanNorm (M *ᵥ ![g 2,g 4,g 5]) ≤ 3*ε*H := by
    exact (physicalEuclideanNorm_mulVec_le_fullHS _ _).trans
      ((mul_le_mul hM (originalUpper_center_euclidean_bound g ε hε hg)
        (physicalEuclideanNorm_nonneg _) (by positivity)).trans_eq (by ring))
  have hmatrix : matrixFullHSNorm (M * originalUpperLinearMatrix g-M) ≤ 3*ε*H := by
    rw [show M * originalUpperLinearMatrix g-M = M*(originalUpperLinearMatrix g-1) by
      rw [Matrix.mul_sub,Matrix.mul_one]]
    exact (SectionIntervalTransport.matrixFullHSNorm_mul_le _ _).trans
      ((mul_le_mul hM (gaussAugmented_matrix_error g ε hε hg)
        (matrixFullHSNorm_nonneg _) (by positivity)).trans_eq (by ring))
  have heq : originalGaussAugmentedPullback F q M g - (F,(q,M)) =
      (originalUpperCoefficientPullback F g-F,
        (M *ᵥ ![g 2,g 4,g 5],M*originalUpperLinearMatrix g-M)) := by
    dsimp [originalGaussAugmentedPullback]
    simp only [add_sub_cancel_left]
  rw [heq]
  have hnorm := gaussAugmented_norm_blocks (originalUpperCoefficientPullback F g-F)
    (M *ᵥ ![g 2,g 4,g 5]) (M*originalUpperLinearMatrix g-M)
  have hn : 0 ≤ H*ε := by positivity
  have hfC : C*H*ε ≤ (C+6)*H*ε := by
    rw [mul_assoc,mul_assoc]
    gcongr
    linarith
  have hpC : 3*ε*H ≤ (C+6)*H*ε := by
    rw [show 3*ε*H=3*(H*ε) by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hn
  exact ⟨hnorm.trans (by linarith only [hc,hcenter,hmatrix]),hc.trans hfC,
    hcenter.trans hpC,hmatrix.trans hpC⟩

private theorem gaussLower_threshold (A : ℝ) (hA : 1 ≤ A)
    (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1/4) :
    (1+A*(ε*(1+ε)^2))*(1+3*(ε*(1+ε)^2)) ≤ 1+(32*A+16)*ε := by
  have h0 : 0 ≤ A := by linarith
  have hε' : ε*(1+ε)^2 ≤ 2*ε := by
    calc
      _ ≤ ε*(1+(1/4 : ℝ))^2 := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ ε * (2-(1+(1/4 : ℝ))^2) from
        mul_nonneg hε (by norm_num)]
  have hε'' : (ε*(1+ε)^2)^2 ≤ ε := by
    apply (pow_le_pow_left₀ (by positivity) hε' 2).trans
    have h := mul_le_mul_of_nonneg_right he hε
    nlinarith only [h]
  have h1 := mul_le_mul_of_nonneg_left hε' (show 0 ≤ A+3 by linarith)
  have h2 := mul_le_mul_of_nonneg_left hε'' (show 0 ≤ 3*A by positivity)
  have h3 : 0 ≤ (27*A+10)*ε := mul_nonneg (by positivity) hε
  nlinarith only [h1,h2,h3]

/-- Preservation of the original coefficient vector, model defect,
physical norms, each normalized ordered shape interval and the actual
augmented lower stop, with separated strict outer thresholds. -/
theorem originalGauss_strict_outer_tests (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F Model : CoefficientSpace k)
      (q : PhysicalSpace) (B : PositiveFrame) (e d : Fin 3 → ℝ),
      HasFrameSingularValues B e → e 0 ≤ e 1 → e 1 ≤ e 2 → (∀ i, 0 < d i) →
      ∀ H augOut defectIn defectOut posIn posOut matIn matOut shapeInMin
        shapeOutMin shapeInMax shapeOutMax stopIn stopOut gap ε : ℝ,
      1 ≤ H → 0 < gap → 0 ≤ ε → ε ≤ 1/4 → C*H*ε ≤ gap/2 →
      augmentedStateNorm (F,(q,B.val)) ≤ H → H+gap ≤ augOut →
      coefficientEuclideanNorm (F-Model) ≤ defectIn → defectIn+gap ≤ defectOut →
      physicalEuclideanNorm q ≤ posIn → posIn+gap ≤ posOut →
      matrixFullHSNorm B.val ≤ matIn → matIn+gap ≤ matOut →
      (∀ i, shapeInMin ≤ e i/d i ∧ e i/d i ≤ shapeInMax) → shapeInMax ≤ H →
      0 ≤ shapeOutMin → shapeOutMin+gap ≤ shapeInMin →
      shapeInMax+gap ≤ shapeOutMax →
      0 ≤ stopOut → stopOut+gap ≤ stopIn → stopIn ≤ H →
      (∀ u : PhysicalSpace, stopIn^2 * physicalEuclideanNorm u^2 ≤
        coefficientEuclideanNorm (directionalCoefficientMap k u F)^2 +
          physicalEuclideanNorm (B.val *ᵥ u)^2) →
      ∀ g : Fin 6 → ℝ, ‖g‖ ≤ ε →
      let S := originalGaussAugmentedPullback F q B.val g
      augmentedStateNorm S < augOut ∧ coefficientEuclideanNorm (S.1-Model) < defectOut ∧
      physicalEuclideanNorm S.2.1 < posOut ∧ matrixFullHSNorm S.2.2 < matOut ∧
      S.2.2.det = B.val.det ∧
      (∃ B' : PositiveFrame, B'.val = S.2.2 ∧ ∃ e' : Fin 3 → ℝ,
        HasFrameSingularValues B' e' ∧ e' 0 ≤ e' 1 ∧ e' 1 ≤ e' 2 ∧
        ∀ i, shapeOutMin < e' i/d i ∧ e' i/d i < shapeOutMax) ∧
      ∃ a : ℝ, stopOut < a ∧ ∀ u : PhysicalSpace, a^2 * physicalEuclideanNorm u^2 ≤
        coefficientEuclideanNorm (directionalCoefficientMap k u S.1)^2 +
          physicalEuclideanNorm (S.2.2 *ᵥ u)^2 := by
  obtain ⟨A,hA,hVar⟩ := originalGauss_augmented_transport_variation k
  obtain ⟨D,hD,hStop⟩ := originalGauss_small_augmented_stop k
  let C := max A (32*D+16)
  have hC : 1 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro F Model q B e d he he₀ he₁ hd H augOut defectIn defectOut posIn posOut matIn matOut
    shapeInMin shapeOutMin shapeInMax shapeOutMax stopIn stopOut gap ε hH hgap hε hε4 hεsmall
    hstate hAug hDef hDefGap hPos hPosGap hMat hMatGap hshape hShapeH hShapeOut hShapeMinGap hShapeMaxGap
    hstopOut hstopGap hStopIn hInput g hg S
  obtain ⟨haugvar,hcoeffvar,hposvar,hmatvar⟩ := hVar F q B.val g H ε hH hε (by linarith) hg hstate
  have hBnd : A*H*ε ≤ gap/2 := (by gcongr; exact le_max_left _ _ : A*H*ε ≤ C*H*ε).trans hεsmall
  have hposT : physicalEuclideanNorm S.2.1 ≤ physicalEuclideanNorm q + A*H*ε := by
    change physicalEuclideanNorm (q + B.val *ᵥ ![g 2,g 4,g 5]) ≤ _
    simp only [physicalEuclideanNorm,coordinateL2Norm_eq_norm,map_add]
    simp only [physicalEuclideanNorm,coordinateL2Norm_eq_norm] at hposvar
    exact (norm_add_le _ _).trans (add_le_add_left hposvar _)
  have hmat (M N : Matrix (Fin 3) (Fin 3) ℝ) :
      matrixFullHSNorm (M+N) ≤ matrixFullHSNorm M+matrixFullHSNorm N := by
    let v (T : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 × Fin 3) → ℝ := fun ij => T ij.1 ij.2
    have hv (T : Matrix (Fin 3) (Fin 3) ℝ) : matrixFullHSNorm T = coordinateL2Norm (v T) := by
      unfold matrixFullHSNorm coordinateL2Norm
      rw [Fintype.sum_prod_type]
    rw [hv,hv,hv,show v (M+N)=v M+v N from rfl]
    simp only [coordinateL2Norm_eq_norm,map_add]
    exact norm_add_le _ _
  have hmatT : matrixFullHSNorm S.2.2 ≤ matrixFullHSNorm B.val+A*H*ε := by
    have heq : S.2.2 = B.val+(B.val*originalUpperLinearMatrix g-B.val) := by
      change B.val*originalUpperLinearMatrix g = _
      abel
    rw [heq]
    exact (hmat _ _).trans (add_le_add_left hmatvar _)
  have hdet : S.2.2.det = B.val.det := by
    change (B.val * originalUpperLinearMatrix g).det = B.val.det
    simp [Matrix.det_mul,originalUpperLinearMatrix,Matrix.det_fin_three]
  let B' : PositiveFrame := ⟨S.2.2,hdet.symm ▸ B.property⟩
  obtain ⟨e',_,he'₀,he'₁,he'⟩ := exists_ordered_frameSingularValues B'
  have hShape := (originalGauss_small_physical_transport q B B' g ε hε hg
    e e' rfl he he' he₀ he₁ he'₀ he'₁).2.2
  have hAugsum : augmentedStateNorm S ≤ augmentedStateNorm (F,(q,B.val)) + A*H*ε := by
    have hA := augmentedStateNorm_add_le (F,(q,B.val)) (S-(F,(q,B.val)))
    rw [add_sub_cancel] at hA
    exact hA.trans (add_le_add_left haugvar _)
  have hDefsum : coefficientEuclideanNorm (S.1-Model) ≤ defectIn+A*H*ε := by
    rw [show S.1-Model = (F-Model)+(S.1-F) by abel]
    have hplus (f h : CoefficientSpace k) :
      coefficientEuclideanNorm (f+h) ≤ coefficientEuclideanNorm f+coefficientEuclideanNorm h := by
      simp only [coefficientEuclideanNorm_eq_norm,map_add]
      exact norm_add_le _ _
    exact (hplus _ _).trans (add_le_add hDef hcoeffvar)
  refine ⟨by linarith only [hAugsum,hstate,hAug,hBnd,hgap],
    by linarith only [hDefsum,hDefGap,hBnd,hgap],
    by linarith only [hposT,hPos,hPosGap,hBnd,hgap],
    by linarith only [hmatT,hMat,hMatGap,hBnd,hgap],hdet,
    ⟨B',rfl,e',he',he'₀,he'₁,?_⟩,?_⟩
  · intro i
    let T := 1+3*ε*(1+ε)^2
    have hT : 0 < T := by dsimp [T]; positivity
    have hTle : T ≤ 1+6*ε := by
      dsimp [T]
      have hsq : (1+ε)^2 ≤ 2 := by
        calc
          _ ≤ (1+(1/4 : ℝ))^2 := by gcongr
          _ ≤ _ := by norm_num
      linarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 3*ε by positivity)]
    have hscale : 6*H*ε ≤ gap/2 := by
      apply le_trans _ hεsmall
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (by positivity)) hε
      exact (by linarith : 6 ≤ 32*D+16).trans (le_max_right _ _)
    have his := hshape i
    have hd' := hd i
    have hl : (e i/d i)/T ≤ e' i/d i := by
      have heq : (e i/d i)/T = (e i/T)/d i := by ring
      rw [heq]
      exact div_le_div_of_nonneg_right (hShape i).1 hd'.le
    have hu : e' i/d i ≤ (1+3*ε)*(e i/d i) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hShape i).2 hd'.le
    have hnorm₀ : shapeOutMin ≤ H := by linarith only [his.1,his.2,hShapeMinGap,hShapeH,hgap]
    have hmin : shapeOutMin*T < e i/d i := by
      have hTmul := mul_le_mul_of_nonneg_left hTle hShapeOut
      have hh : shapeOutMin*6*ε ≤ 6*H*ε := by
        rw [mul_comm shapeOutMin 6]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm₀ (by norm_num)) hε
      calc
        _ ≤ shapeOutMin*(1+6*ε) := hTmul
        _ = shapeOutMin+shapeOutMin*6*ε := by ring
        _ ≤ shapeOutMin+6*H*ε := add_le_add_left hh _
        _ < e i/d i := by linarith only [hscale,his.1,hShapeMinGap,hgap]
    have hmax : (1+3*ε)*(e i/d i) < shapeOutMax := by
      have hmul := mul_le_mul_of_nonneg_left his.2 (show 0 ≤ 1+3*ε by positivity)
      have hh : 3*ε*shapeInMax ≤ 6*H*ε := by
        calc
          _ ≤ 3*ε*H := mul_le_mul_of_nonneg_left hShapeH (by positivity)
          _ ≤ _ := by nlinarith only [show 0 ≤ H*ε by positivity]
      nlinarith only [hmul,hh,hscale,hShapeMaxGap,hgap]
    exact ⟨((lt_div_iff₀ hT).mpr hmin).trans_le hl,hu.trans_lt hmax⟩
  · let T := (1+D*(ε*(1+ε)^2))*(1+3*(ε*(1+ε)^2))
    have hT : 0 < T := by dsimp [T]; positivity
    have hDsmall : (32*D+16)*H*ε ≤ gap/2 :=
      (by gcongr; exact le_max_right _ _ : (32*D+16)*H*ε ≤ C*H*ε).trans hεsmall
    have h₁ : stopOut*T ≤ stopOut*(1+(32*D+16)*ε) :=
      mul_le_mul_of_nonneg_left (gaussLower_threshold D hD ε hε hε4) hstopOut
    have h₂ : stopOut*(32*D+16)*ε ≤ (32*D+16)*H*ε := by
      have hstopH : stopOut ≤ H := by linarith only [hstopGap,hStopIn,hgap]
      rw [mul_comm stopOut (32*D+16)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstopH (by positivity)) hε
    have h₃ : stopOut*T < stopIn := by nlinarith only [h₁,h₂,hDsmall,hstopGap,hgap]
    exact ⟨stopIn/T,(lt_div_iff₀ hT).mpr h₃,hStop F B.val g ε stopIn hε hε4 hg hInput⟩

end PaperI
