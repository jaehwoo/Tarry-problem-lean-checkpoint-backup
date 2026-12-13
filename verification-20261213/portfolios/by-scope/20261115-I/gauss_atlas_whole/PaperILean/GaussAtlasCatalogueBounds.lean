import PaperILean.GaussAtlasSeedSelection

/-! Only the separate external centreline enumeration depends on the
strip aspect. The reference-direction mesh has polynomial size in P. -/

noncomputable section
namespace PaperI.GaussAtlas

theorem gauss_reference_mesh_card (A b : ℕ) (P B : ℝ) (hP : 2≤P) (hB : 0≤B) (hBP : B≤P^b) :
    ((stripReferenceCatalogue B (P^A)⁻¹).card : ℝ) ≤ P^(4*(b+A+3)) := by
  have hp : 1≤P := by linarith
  have hpa : 0<P^A := pow_pos (by linarith) _
  have hq : 1≤P^(b+A) := one_le_pow₀ hp
  have h7 : (7:ℝ)≤P^3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hP 3)
  have h := stripReferenceCatalogue_card B (P^A)⁻¹ hB (inv_pos.mpr hpa)
  have hB' : 2*B/(P^A)⁻¹+3 ≤ P^(b+A+3) := by
    rw [div_inv_eq_mul]
    calc
      _ ≤ 2*(P^b*P^A)+3 := by
        rw [← mul_assoc]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBP (by norm_num)) hpa.le) _
      _ = 2*P^(b+A)+3 := by rw [pow_add]
      _ ≤ 7*P^(b+A) := by linarith
      _ ≤ P^3*P^(b+A) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hpos : 0≤2*B/(P^A)⁻¹+3 := by positivity
  exact h.trans ((pow_le_pow_left₀ hpos hB' 4).trans_eq (by rw [← pow_mul,Nat.mul_comm]))

end PaperI.GaussAtlas
