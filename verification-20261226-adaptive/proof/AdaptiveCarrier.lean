import WeightedEstimate

/-! II595–599. Absorb each adaptive radius in its frame before using the
fixed-radius packing and plateau statements. Only positive radii are used. -/
open PaperI PaperII.DifferentialWeight
noncomputable section
namespace PaperII.Adaptive

def carrier (j : Label) : PositiveFrame :=
  if h : 0 < j.ρ then
    ⟨j.ρ • j.B.val, by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact mul_pos (pow_pos h _) j.B.property⟩
  else j.B

theorem carrier_val (j : Label) (h : 0 < j.ρ) :
    (carrier j).val = j.ρ • j.B.val := by
  simp only [carrier, dif_pos h]

theorem carrier_det (j : Label) (h : 0 < j.ρ) :
    (carrier j).val.det = j.ρ^3 * j.B.val.det := by
  rw [carrier_val j h, Matrix.det_smul, Fintype.card_fin]

theorem carrier_ball (j : Label) (t : ℝ) (h : 0 < j.ρ) :
    frameBall j.c t (carrier j).val = frameBall j.c (t*j.ρ) j.B.val := by
  simp only [frameBall, carrier_val j h, Matrix.smul_mulVec_assoc, mul_smul]

theorem carrier_relative (i j : Label) (hi : 0 < i.ρ) (hj : 0 < j.ρ) :
    (carrier i).val⁻¹ * (carrier j).val =
      (j.ρ/i.ρ) • (i.B.val⁻¹ * j.B.val) := by
  have he : (carrier j).val =
      (carrier i).val * ((j.ρ/i.ρ) • (i.B.val⁻¹ * j.B.val)) := by
    rw [carrier_val i hi, carrier_val j hj, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_nonsing_inv_cancel_left i.B.val j.B.val (isUnit_iff_ne_zero.mpr i.B.property.ne'),
      ← mul_smul, div_mul_cancel₀ _ hi.ne']
  rw [he, Matrix.nonsing_inv_mul_cancel_left _ _
    (isUnit_iff_ne_zero.mpr (carrier i).property.ne')]

open scoped Matrix.L2OpNorm

theorem carrier_norm (j : Label) (h : 0 < j.ρ) :
    ‖(carrier j).val‖ = j.ρ * ‖j.B.val‖ := by
  rw [carrier_val j h, norm_smul, Real.norm_eq_abs, abs_of_pos h]

theorem carrier_comparison (i j : Label) (hi : 0 < i.ρ) (hj : 0 < j.ρ)
    {A D : ℝ} (hA : ‖i.B.val⁻¹ * j.B.val‖ ≤ A) (hD : j.ρ ≤ D * i.ρ) :
    ‖(carrier i).val⁻¹ * (carrier j).val‖ ≤ D * A := by
  rw [carrier_relative i j hi hj, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hj hi)]
  exact mul_le_mul ((div_le_iff₀ hi).mpr hD) hA (norm_nonneg _)
    ((div_pos hj hi).le.trans ((div_le_iff₀ hi).mpr hD))

#print axioms carrier_ball
#print axioms carrier_det
#print axioms carrier_relative
#print axioms carrier_norm
#print axioms carrier_comparison
end PaperII.Adaptive
