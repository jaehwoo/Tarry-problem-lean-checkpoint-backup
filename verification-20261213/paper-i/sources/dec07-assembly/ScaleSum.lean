import Multiplicity

open Set RegularIntervalPreparation
noncomputable section
namespace PaperI.ShellAssembly.Atlas
variable {k : ℕ} {rows : Fin 5 → AugmentedCoordinateIndex k} {c : RegularClockComponent}
    {q : Fin 5 → ℝ} {M : ℝ} {B : Set (Frame k)} (A : Atlas rows c q M B)

/-- Counts all nonempty dyadic labels, even if they occur at different parameters.
The terminal and fractional slots are accounted for separately by Atlas.total. -/
def dyadicCount (e : ℕ) := {l ∈ A.support | scale l.2 = some e}.ncard

theorem scale_sum {η : ℝ} (hη : 0 < η) :
    Summable (fun e : ℕ => (A.dyadicCount e : ℝ) * ((2:ℝ)^e) ^ (-η)) ∧
    (∑' e : ℕ, (A.dyadicCount e : ℝ) * ((2:ℝ)^e) ^ (-η)) ≤
      (A.size * cap M : ℝ) * (1 - (2:ℝ)^(-η))⁻¹ := by
  let r := (2:ℝ)^(-η)
  have hr : 0 ≤ r := by unfold r; positivity
  have hlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hη)
  have he (e : ℕ) : ((2:ℝ)^e)^(-η) = r^e := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  have hg := (summable_geometric_of_lt_one hr hlt).mul_left (A.size * cap M : ℝ)
  have hle (e : ℕ) : (A.dyadicCount e : ℝ) * ((2:ℝ)^e) ^ (-η) ≤ (A.size * cap M : ℝ) * r^e := by
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
    exact_mod_cast (A.total.2.2.2 e : A.dyadicCount e ≤ A.size * cap M)
  have hs := Summable.of_nonneg_of_le (fun e => by positivity) hle hg
  refine ⟨hs,(hs.tsum_le_tsum hle hg).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr hlt]

#print axioms scale_sum
end PaperI.ShellAssembly.Atlas
