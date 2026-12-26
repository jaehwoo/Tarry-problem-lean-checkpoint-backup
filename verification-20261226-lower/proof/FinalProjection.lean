import StateNeighborhoods
import MatrixShift
import Tangents
import MinorProjection
import Mathlib.LinearAlgebra.Matrix.ToLin
noncomputable section
namespace PaperII.Regular
open PaperI Finset Matrix

theorem rotate_squares (O : rotationGroup3) (x : Vec) :
    (∑ i, ‖(rotationMatrix O *ᵥ x) i‖^2) = ∑ i, ‖x i‖^2 := by
  have h := rotationMatrix_orthogonal O⁻¹
  rw [rotationMatrix_inv, Matrix.transpose_transpose] at h
  simp only [Real.norm_eq_abs,sq_abs]
  simp only [pow_two]
  change (rotationMatrix O *ᵥ x) ⬝ᵥ (rotationMatrix O *ᵥ x) = x ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]

def centerIndex (i : I) : Out := Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
def angleIndex (ij : I × I) : Out := Sum.inr (Sum.inr (Sum.inr (Sum.inr ij)))

/-- Undo exactly the left orthogonal output identification in II481. -/
def unrotate (O : rotationGroup3) (x : Out → ℝ) : Out → ℝ :=
  Sum.elim (fun i => x (Sum.inl i))
    (Sum.elim (fun i => x (Sum.inr (Sum.inl i))) (Sum.elim (fun i => x (Sum.inr (Sum.inr (Sum.inl i))))
      (Sum.elim (fun i => (rotationMatrix O *ᵥ fun k => x (centerIndex k)) i)
        (fun ij => (rotationMatrix O *ᵥ fun k => x (angleIndex (k,ij.2))) ij.1))))

def fixedOutput (O : rotationGroup3) : (Out → ℝ) →ₗ[ℝ] (Out → ℝ) where
  toFun := unrotate O
  map_add' x y := by
    ext i
    rcases i with i|i|i|i|i <;> simp [unrotate,mulVec,dotProduct,mul_add,sum_add_distrib]
  map_smul' a x := by
    have move (q r : ℝ) : q * (a * r) = a * (q*r) := by ring
    ext i
    rcases i with i|i|i|i|i <;> simp [unrotate,mulVec,dotProduct,move,Finset.mul_sum]

theorem fixed_norm (O : rotationGroup3) (x : Out → ℝ) :
    ‖tensor (fixedOutput O x)‖ = ‖tensor x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖tensor (unrotate O x)‖^2 = _
  simp only [PiLp.norm_sq_eq_of_L2, tensor_get, Fintype.sum_sum_type, unrotate, Sum.elim_inl,
    Sum.elim_inr]
  refine congrArg₂ (· + ·) rfl ?_
  refine congrArg₂ (· + ·) rfl ?_
  refine congrArg₂ (· + ·) rfl ?_
  refine congrArg₂ (· + ·) (rotate_squares O (fun k => x (centerIndex k))) ?_
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => rotate_squares O (fun k => x (angleIndex (k,j)))

open PaperI Matrix

theorem J_unscaled (d : I → ℝ) (r : I → I → ℝ) (F : Jet) {σ : ℝ}
    (hl : Lower (J d r F) σ) (x : Six) :
    σ * ‖tensor x‖ ≤ ‖J d r F (tx x) (ux x)‖ := by
  by_cases he : ‖tensor x‖ = 0
  · rw [he,mul_zero]
    exact norm_nonneg _
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  have h : UnitPair (‖tensor x‖⁻¹ • tx x) (‖tensor x‖⁻¹ • ux x) := by
    unfold UnitPair
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      mul_pow,mul_pow,← mul_add,tangent_sq,← mul_pow,inv_mul_cancel₀ he,one_pow]
  have hn := hl _ _ h
  rw [J_scale,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)] at hn
  rw [mul_comm]
  exact (le_inv_mul_iff₀ hp).mp hn

/-- II520 requires *fixed physical rows*, not a projection of a rotating
output identification. The last twelve output rows are rotated back before
the six rows are chosen. -/
def fixedJacobian (d : I → ℝ) (r : I → I → ℝ) (F : Jet) (O : rotationGroup3) :=
  LinearMap.toMatrix' ((fixedOutput O).comp (JMap d r F))

theorem fixed_norm_J (d : I → ℝ) (r : I → I → ℝ) (F : Jet) (O : rotationGroup3) (x : Six) :
    ‖tensor (fixedJacobian d r F O *ᵥ x)‖ = ‖J d r F (tx x) (ux x)‖ := by
  rw [fixedJacobian, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', LinearMap.comp_apply,
      fixed_norm, ← Jacobian_mul, Jacobian, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

theorem fixed_six_projection (d : I → ℝ) (r : I → I → ℝ) (F : Jet)
    (O : rotationGroup3) {σ : ℝ} (hs : 0 < σ) (hl : Lower (J d r F) σ) :
    ∃ rows : Fin 6 ↪ Out, (σ/51)^6 ≤ |((fixedJacobian d r F O).submatrix rows id).det| := by
  apply six_coordinate_minor _ hs
  intro x
  rw [fixed_norm_J]
  exact J_unscaled d r F hl x

#print axioms fixed_six_projection

open PaperI Matrix Finset

def actual (p : Pose) (y : Result) : Result :=
  tensor (fixedOutput p.2 fun i => y i)

theorem actual_isometry (p : Pose) (x y : Result) :
    ‖actual p x - actual p y‖ = ‖x - y‖ := by
  have h : actual p x - actual p y = tensor (fixedOutput p.2
      ((fun i => x i) - (fun i => y i))) := by
    rw [map_sub]
    ext i
    rfl
  rw [h, fixed_norm]
  have he : tensor ((fun i => x i) - (fun i => y i)) = x-y := by ext; rfl
  rw [he]

theorem out_sup (y : Result) (s : ℝ) (hs : 0 ≤ s) (h : ∀ i, ‖y i‖ ≤ s) :
    ‖y‖ ≤ 51*s := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Out, s^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    _ ≤ (51*s)^2 := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      norm_num [Out,I]
      nlinarith [sq_nonneg s]

theorem entry_shift (E : Sides) (p q : Pose) {s : ℝ} (hs : 0 < s) (hs' : s < 1/10)
    (hq : q ∈ window E p s) (z : Vec) (hz : ∀ k, ‖z k‖ ≤ 1) (i : I) :
    ‖(rotationMatrix q.2 *ᵥ z) i - (rotationMatrix p.2 *ᵥ z) i‖ ≤ 54*s := by
  have he := congrFun (Matrix.sub_mulVec (rotationMatrix q.2) (rotationMatrix p.2) z) i
  rw [Pi.sub_apply] at he
  rw [← he]
  refine (dot_norm (fun k => (rotationMatrix q.2 - rotationMatrix p.2) i k)
    z (18*s) 1 ?_ hz).trans_eq (by ring)
  intro k
  rw [Real.norm_eq_abs]
  exact matrix_shift E p q hs hs' hq i k

theorem delta_J (E : Sides) (p q : Pose) {s : ℝ} (hs : 0 < s) (hs' : s < 1/10)
    (hq : q ∈ window E p s) (f : Jet) (h u : V) (hu : UnitPair h u)
    (he : ∀ i, E.e i ≤ 1) :
    let y := J E.e (shapeRatios E) f h u
    ‖actual q y - actual p y‖ ≤ 2754*s := by
  have hb : ‖h‖ ≤ 1 := by unfold UnitPair at hu; nlinarith [sq_nonneg ‖u‖]
  have hv : ‖u‖ ≤ 1 := by unfold UnitPair at hu; nlinarith [sq_nonneg ‖h‖]
  let y := J E.e (shapeRatios E) f h u
  have h₁ (k : I) : ‖y (centerIndex k)‖ ≤ 1 := by
    change ‖E.e k * h k‖ ≤ 1
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (E.pos k)]
    exact mul_le_one₀ (he k) (norm_nonneg _) ((PiLp.norm_apply_le h k).trans hb)
  have h₂ (k j : I) : ‖y (angleIndex (k,j))‖ ≤ 1 := by
    change ‖omega (shapeRatios E) u (k,j)‖ ≤ 1
    simp only [omega,tensor_get]
    split
    · rename_i hij
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_one₀ (ratios_le E _ _ hij) (norm_nonneg _) ((PiLp.norm_apply_le u _).trans hv)
    split
    · rename_i hij
      rw [norm_mul,norm_neg,Real.norm_eq_abs]
      exact mul_le_one₀ (ratios_le E _ _ hij) (norm_nonneg _) ((PiLp.norm_apply_le u _).trans hv)
    · simp
  have hh : 0 ≤ 54*s := by positivity
  refine (out_sup (actual q y - actual p y) (54*s) hh ?_).trans_eq (by ring)
  intro i
  rcases i with i|i|i|i|i
  · change ‖y (Sum.inl i) - y (Sum.inl i)‖ ≤ 54*s
    simpa using hh
  · change ‖y (Sum.inr (Sum.inl i)) - y (Sum.inr (Sum.inl i))‖ ≤ 54*s
    simpa using hh
  · change ‖y (Sum.inr (Sum.inr (Sum.inl i))) - y (Sum.inr (Sum.inr (Sum.inl i)))‖ ≤ 54*s
    simpa using hh
  · exact entry_shift E p q hs hs' hq (fun k => y (centerIndex k)) h₁ i
  · exact entry_shift E p q hs hs' hq (fun k => y (angleIndex (k,i.2))) (fun k => h₂ k i.2) i.1

/-- II493 in the original physical output, before identifying rotated frames.
The side upper bound is the compact-shape convention II355. -/
theorem physical_differential_control :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (E : Sides), (∀ i, E.e i ≤ 1) →
    ∀ (p q : Pose) (f : Jet) (H K s : ℝ), 0 < s → s < 1/10 →
    1 ≤ H → 1 ≤ K → ‖f.1‖ ≤ H → ‖f.2‖ ≤ K → q ∈ window E p s →
    ∀ h u : V, UnitPair h u →
      let g := pull f (rel (frame E p) (frame E q))
      ‖actual q (J E.e (shapeRatios E) g h u) - actual p (J E.e (shapeRatios E) f h u)‖ ≤
        A*K*H*s := by
  obtain ⟨A,hA,ha⟩ := local_control
  refine ⟨A+2754,by linarith,fun E he p q f H K s hs hs' hH hK hL hQ hq h u hu => ?_⟩
  obtain ⟨_,_,hg⟩ := ha E.e _ (ratios_le E) f _ H K s hH hK hL hQ
    (in_window_relative E p q hs hq) (by linarith)
  let x := J E.e (shapeRatios E) (pull f (rel (frame E p) (frame E q))) h u
  let y := J E.e (shapeRatios E) f h u
  have tr := norm_sub_le (actual q x - actual q y) (actual p y - actual q y)
  have heq : actual q x - actual q y - (actual p y - actual q y) = actual q x - actual p y := by abel
  rw [heq,actual_isometry,norm_sub_rev (actual p y)] at tr
  have hk := one_le_mul_of_one_le_of_one_le hK hH
  refine tr.trans ((add_le_add (hg h u hu) (delta_J E p q hs hs' hq f h u hu he)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right hk hs.le]
#print axioms physical_differential_control
