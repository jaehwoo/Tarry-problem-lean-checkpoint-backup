import ThinSourceNullRQ

/-! I303–340. Nine relative matrix entries and three relative center
coordinates suffice. The inverse bound is imposed at both labels. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
namespace PaperI.Incidence.Grid
open OriginalNets RegularSectionDifferential

def index : ((Fin 3 × Fin 3) ⊕ Fin 3) ≃ Fin 12 :=
  Fintype.equivFinOfCardEq (by simp)

def coords (c : PhysicalSpace) (B : PositiveFrame) (x : PhysicalSpace) (L : PositiveFrame)
    (t : Fin 12) : ℝ :=
  Sum.elim (fun ij => (B.val⁻¹ * L.val) ij.1 ij.2)
    (B.val⁻¹ *ᵥ (x - c)) (index.symm t)

variable {M : ℝ} {c x y : PhysicalSpace} {B L K : PositiveFrame}

theorem coords_bound (hc : ‖B.val⁻¹ * L.val‖ ≤ M)
    (hx : physicalEuclideanNorm (B.val⁻¹ *ᵥ (x - c)) ≤ M) (t : Fin 12) :
    |coords c B x L t| ≤ M := by
  unfold coords
  cases index.symm t with
  | inl ij => exact (matrix_entry_abs_le_opNorm _ ij.1 ij.2).trans hc
  | inr i => exact (physical_abs_apply_le _ i).trans hx

theorem cancel_ref (B L : PositiveFrame) :
    (B.val⁻¹ * L.val)⁻¹ * B.val⁻¹ = L.val⁻¹ := by
  have hb := isUnit_iff_ne_zero.mpr B.property.ne'
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hb, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hb, Matrix.mul_one]

theorem mesh_cost (hM : 2 ≤ M) : M * (3 * (16*M)⁻¹) ≤ 1 := by
  have h : 0 < 16*M := by linarith
  rw [← mul_assoc, mul_inv_le_iff₀ h]
  linarith

theorem linear_bound (hM : 2 ≤ M) (hL : ‖(B.val⁻¹ * L.val)⁻¹‖ ≤ M)
    (hd : ∀ t, |coords c B y K t - coords c B x L t| ≤ (16*M)⁻¹) :
    ‖L.val⁻¹ * K.val‖ ≤ 2 := by
  have h0 : 0 < M := by linarith
  have ha : ‖B.val⁻¹ * K.val - B.val⁻¹ * L.val‖ ≤ 3 * (16*M)⁻¹ := by
    apply matrix_opNorm_le_three_mul_entry_bound _ _ (by positivity)
    intro i j
    simpa only [coords, Equiv.symm_apply_apply, Sum.elim_inl, Matrix.sub_apply]
      using hd (index (.inl (i,j)))
  have he : (B.val⁻¹ * L.val)⁻¹ * (B.val⁻¹ * K.val - B.val⁻¹ * L.val) =
      L.val⁻¹ * K.val - 1 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, cancel_ref,
      ← Matrix.mul_assoc, cancel_ref, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr L.property.ne')]
  have ht : ‖L.val⁻¹ * K.val - 1‖ ≤ 1 := by
    rw [← he]
    exact (norm_mul_le _ _).trans ((mul_le_mul hL ha (norm_nonneg _) h0.le).trans (mesh_cost hM))
  have ho : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ = 1 :=
    orthogonal_matrix_opNorm _ (by simp)
  have h := (norm_add_le (L.val⁻¹ * K.val - 1) 1).trans (add_le_add ht ho.le)
  rwa [sub_add_cancel, one_add_one_eq_two] at h

theorem center_bound (hM : 2 ≤ M) (hL : ‖(B.val⁻¹ * L.val)⁻¹‖ ≤ M)
    (hd : ∀ t, |coords c B y K t - coords c B x L t| ≤ (16*M)⁻¹) :
    physicalEuclideanNorm (L.val⁻¹ *ᵥ (y-x)) ≤ 2 := by
  have h0 : 0 < M := by linarith
  have hp : 0 ≤ (16*M)⁻¹ := by positivity
  have ha : physicalEuclideanNorm (B.val⁻¹ *ᵥ (y-c) - B.val⁻¹ *ᵥ (x-c)) ≤ 3 * (16*M)⁻¹ := by
    have hu := coordinateL2Norm_le_of_component_bound
      (B.val⁻¹ *ᵥ (y-c) - B.val⁻¹ *ᵥ (x-c)) _ hp (fun i => by
        simpa only [coords, Equiv.symm_apply_apply, Sum.elim_inr, Pi.sub_apply]
          using hd (index (.inr i)))
    norm_num only [Fintype.card_fin] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) hp)
  rw [← Matrix.mulVec_sub, sub_sub_sub_cancel_right] at ha
  rw [← cancel_ref B L, ← Matrix.mulVec_mulVec]
  exact (physicalEuclideanNorm_mulVec_le_opNorm _ _).trans
    ((mul_le_mul hL ha (physicalEuclideanNorm_nonneg _) h0.le).trans
      ((mesh_cost hM).trans one_le_two))

theorem close_pair (hM : 2 ≤ M) (hL : ‖(B.val⁻¹ * L.val)⁻¹‖ ≤ M)
    (hK : ‖(B.val⁻¹ * K.val)⁻¹‖ ≤ M)
    (hd : ∀ t, |coords c B y K t - coords c B x L t| ≤ (16*M)⁻¹) :
    ‖L.val⁻¹ * K.val‖ ≤ 2 ∧ ‖(L.val⁻¹ * K.val)⁻¹‖ ≤ 2 ∧
      physicalEuclideanNorm (L.val⁻¹ *ᵥ (y-x)) ≤ 2 := by
  refine ⟨linear_bound hM hL hd, ?_, center_bound hM hL hd⟩
  rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr L.property.ne')]
  exact linear_bound (x:=y) (y:=x) (c:=c) hM hK (fun t => (abs_sub_comm _ _).trans_le (hd t))

#print axioms coords_bound
#print axioms close_pair
end PaperI.Incidence.Grid
