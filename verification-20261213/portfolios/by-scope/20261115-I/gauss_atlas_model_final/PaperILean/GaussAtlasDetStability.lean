import PaperILean.GaussAtlasModelCondition

/-! Matrix determinant perturbation with constants depending only on the
finite list dimension. Entry bounds use the supremum norm. -/

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial Matrix StrongAtlas

private def flatten {ι : Type} (M : Matrix ι ι ℝ) : ι × ι → ℝ := fun a => M a.1 a.2

private theorem flatten_bound {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (H : ℝ) (hH : 0 ≤ H)
    (hM : ∀ i j, |M i j| ≤ H) : ‖flatten M‖ ≤ H := by
  apply (pi_norm_le_iff_of_nonneg hH).mpr
  intro i
  simpa only [flatten,Real.norm_eq_abs] using hM i.1 i.2

private def determinantPolynomial (ι : Type) [Fintype ι] [DecidableEq ι] : MvPolynomial (ι × ι) ℝ :=
  (Matrix.of fun i j : ι => X (i,j)).det

private theorem determinantPolynomial_eval {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    eval (flatten M) (determinantPolynomial ι) = M.det := by
  rw [determinantPolynomial,RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  simp [flatten]

theorem determinant_entry_lipschitz (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ M M₀ : Matrix ι ι ℝ, ∀ H ε : ℝ,
      1 ≤ H → 0 ≤ ε → (∀ i j, |M i j| ≤ H) → (∀ i j, |M₀ i j| ≤ H) →
      (∀ i j, |M i j-M₀ i j| ≤ ε) → |M.det-M₀.det| ≤ C*H^d*ε := by
  obtain ⟨C,hC,d,h⟩ := polynomialEvaluation_bounded_Lipschitz (determinantPolynomial ι)
  refine ⟨C,hC,d,?_⟩
  intro M M₀ H ε hH hε hM hM₀ hE
  have hH0 := zero_le_one.trans hH
  have hm := flatten_bound M H hH0 hM
  have hm₀ := flatten_bound M₀ H hH0 hM₀
  have he : ‖flatten M-flatten M₀‖ ≤ ε := flatten_bound (M-M₀) ε hε hE
  have hd := (h H hH (flatten M) (flatten M₀) hm hm₀).2
  rw [determinantPolynomial_eval,determinantPolynomial_eval] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left he (by positivity))

/-- A uniform, quantitative determinant lower bound for all matrices whose
entries lie in the stated perturbation box. -/
theorem determinant_stable_on_entry_box (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ M M₀ : Matrix ι ι ℝ, ∀ H δ ε : ℝ,
      1 ≤ H → 0 < δ → 0 ≤ ε → ε ≤ 1 → C*(H+1)^d*ε ≤ δ/2 →
      δ ≤ |M₀.det| → (∀ i j, |M₀ i j| ≤ H) → (∀ i j, |M i j-M₀ i j| ≤ ε) →
      δ/2 ≤ |M.det| := by
  obtain ⟨C,hC,d,hL⟩ := determinant_entry_lipschitz ι
  refine ⟨C,hC,d,?_⟩
  intro M M₀ H δ ε hH hδ hε hε1 hS hbase hM₀ hE
  have hH1 : 1 ≤ H+1 := by linarith
  have hM (i j) : |M i j| ≤ H+1 := by
    rw [show M i j = (M i j-M₀ i j)+M₀ i j by ring]
    exact (abs_add_le _ _).trans (by linarith [hM₀ i j,hE i j])
  have hbound := hL M M₀ (H+1) ε hH1 hε hM (fun i j => (hM₀ i j).trans (by linarith)) hE
  have htri := abs_sub_abs_le_abs_sub M₀.det M.det
  rw [abs_sub_comm M₀.det M.det] at htri
  linarith only [hbase,htri,hbound,hS]

end PaperI.GaussAtlas
