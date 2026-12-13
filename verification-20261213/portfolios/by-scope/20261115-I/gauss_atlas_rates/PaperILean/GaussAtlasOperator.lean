import PaperILean.GaussAtlasInputBasis

/-! Sup-norm inverse and relative error bounds for the complete actual
coefficient Jacobian. -/

noncomputable section
namespace PaperI.GaussAtlas

open Set Filter Matrix StrongAtlas StrongAtlasActualConstantColumn CollarNet
open IteratedNormalFiltrationBasis (FullIndex)
open scoped BigOperators

private theorem abs_mul_entry_le {I : Type} [Fintype I] (A B : Matrix I I ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b)
    (i j : I) : |(A*B) i j| ≤ (Fintype.card I : ℝ)*a*b := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ z, |A i z * B z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z : I, a*b := Finset.sum_le_sum fun z _ => by
      rw [abs_mul]
      exact mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) ha
    _ = _ := by simp [mul_assoc]

theorem matrix_mulVec_sup_bound {I : Type} [Fintype I] (A : Matrix I I ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ B) (v : I → ℝ) :
    ‖A *ᵥ v‖ ≤ (Fintype.card I : ℝ)*B*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs,Matrix.mulVec,dotProduct]
  calc
    _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : I, B*‖v‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hA _ _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _) hB
    _ = _ := by simp [mul_assoc]

theorem gauss_matrix_inv_entry_bound {I : Type} [Fintype I] [DecidableEq I] :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ e : ℕ, ∀ (A : Matrix I I ℝ) (B δ : ℝ),
      1 ≤ B → 0 < δ → δ ≤ |A.det| → (∀ i j, |A i j| ≤ B) →
      ∀ i j, |A⁻¹ i j| ≤ (1+C*(B+1)^(e+1))/δ := by
  obtain ⟨C,hC,e,hBound⟩ := determinant_abs_entry_bound I
  refine ⟨C,hC,e,?_⟩
  intro A B δ hB hδ hDet hA i j
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h => by
    rw [h,abs_zero] at hDet
    exact (not_le_of_gt hδ hDet)
  have hadj : |A.adjugate i j| ≤ 1+C*(B+1)^(e+1) := by
    rw [Matrix.adjugate_apply]
    apply hBound _ B hB
    intro a b
    by_cases h : a=j
    · subst a
      rw [Matrix.updateRow_self]
      by_cases hb : b=i
      · simpa [Pi.single_apply,hb] using hB
      · simpa [Pi.single_apply,hb] using zero_le_one.trans hB
    · exact (Matrix.updateRow_ne h).symm ▸ hA a b
  rw [Matrix.nonsing_inv_apply A hu,Matrix.smul_apply,smul_eq_mul,Units.val_inv_eq_inv_val,hu.unit_spec,abs_mul,abs_inv]
  have hi : |A.det|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hDet
  rw [div_eq_mul_inv,mul_comm]
  exact mul_le_mul hadj hi (by positivity) (by positivity)

private theorem matrix_operator_relative {I : Type} [Fintype I] (A B : Matrix I I ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (v : I → ℝ) :
    ‖(A*B) *ᵥ v‖ ≤ ((Fintype.card I : ℝ)^2*a*b)*‖v‖ := by
  have h := matrix_mulVec_sup_bound (A*B) ((Fintype.card I : ℝ)*a*b) (by positivity)
    (abs_mul_entry_le A B a b ha hA hB) v
  convert h using 1
  ring

/-- Actual Jacobian inverse and relative error in the complete square
coordinates, on explicitly sized normalized comparison windows. -/
theorem externalGaussJacobian_relative_error (k n : ℕ) (w : Bool) :
    ∃ (D C : ℝ) (d e : ℕ), 1 ≤ D ∧ 1 ≤ C ∧
      ∀ (C₀ Y : FullCoefficients k × Tangent → ℝ) (H : ℝ)
        (W : Set (GaussParameters k (GaussData (2*k)))),
      NormalizedGaussComparison k n C₀ Y H W →
      ∀ q₀ ∈ W, ∀ q ∈ W, ∀ (V : FullIndex k → FullCoefficients k) (Q δ : ℝ),
      1 ≤ Q → (∀ c, ‖V c‖ ≤ Q) → 0 < δ →
      δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k n w C₀ Y q₀ V)| →
      let B := D*H^d*Q
      let E := (1+C*(B+1)^(e+1))/δ
      let J₀ := (externalGaussJacobian k n w C₀ Y q₀ V).submatrix id (coefficientGauge k)
      let J := (externalGaussJacobian k n w C₀ Y q V).submatrix id (coefficientGauge k)
      (∀ v, ‖J₀⁻¹ *ᵥ v‖ ≤ ((Fintype.card (Rows k) : ℝ)*E)*‖v‖) ∧
      (‖q-q₀‖ ≤ (2*((Fintype.card (Rows k) : ℝ)+1)^2*E*B)⁻¹ →
        ∀ v, ‖(J₀⁻¹ * (J-J₀)) *ᵥ v‖ ≤ (1/2:ℝ)*‖v‖) := by
  obtain ⟨D,hD,d,hM⟩ := externalGaussJacobian_uniform_bounds k n w
  obtain ⟨C,hC,e,hI⟩ := gauss_matrix_inv_entry_bound (I := Rows k)
  refine ⟨D,C,d,e,hD,hC,?_⟩
  intro C₀ Y H W hW q₀ hq₀ q hq V Q δ hQ hV hδ hDet B E J₀ J
  have hH := hW.Hbound
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hH)) hQ
  have hE : 0 < E := by dsimp only [E]; positivity
  have hM := hM C₀ Y H W hW q₀ hq₀ q hq V
  have hJ₀ (i j : Rows k) : |J₀ i j| ≤ B :=
    (hM i (coefficientGauge k j)).1.trans (mul_le_mul_of_nonneg_left (hV _) (by positivity))
  have hi (i j : Rows k) : |J₀⁻¹ i j| ≤ E := hI J₀ B δ hB hδ hDet hJ₀ i j
  refine ⟨matrix_mulVec_sup_bound J₀⁻¹ E hE.le hi,?_⟩
  intro hNear v
  let N : ℝ := Fintype.card (Rows k)
  let ε := B*‖q-q₀‖
  have hε : 0 ≤ ε := by positivity
  have hdiff (i j : Rows k) : |(J-J₀) i j| ≤ ε := by
    change |externalGaussJacobian k n w C₀ Y q V i (coefficientGauge k j) -
      externalGaussJacobian k n w C₀ Y q₀ V i (coefficientGauge k j)| ≤ ε
    have h := (hM i (coefficientGauge k j)).2.trans
      (mul_le_mul_of_nonneg_left (hV (coefficientGauge k j)) (by positivity))
    apply h.trans_eq
    dsimp only [ε,B]
    ring
  have hBound := matrix_operator_relative J₀⁻¹ (J-J₀) E ε hE.le hε hi hdiff v
  have hn : 0 ≤ N := by dsimp [N]; positivity
  have hN : N^2 ≤ (N+1)^2 := pow_le_pow_left₀ hn (by linarith) _
  have hNpos : 0 < 2*(N+1)^2*E*B := by positivity
  have hS : ((N+1)^2*E*B)*‖q-q₀‖ ≤ 1/2 := by
    have hNear' : ‖q-q₀‖ ≤ (1:ℝ)/(2*(N+1)^2*E*B) := by simpa only [one_div,N] using hNear
    have h := (le_div_iff₀ hNpos).mp hNear'
    nlinarith only [h]
  have hNE : N^2*E*ε ≤ 1/2 := by
    calc
      _ ≤ (N+1)^2*E*ε := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hE.le) hε
      _ = ((N+1)^2*E*B)*‖q-q₀‖ := by dsimp [ε]; ring
      _ ≤ _ := hS
  exact hBound.trans (mul_le_mul_of_nonneg_right hNE (norm_nonneg _))

end PaperI.GaussAtlas
