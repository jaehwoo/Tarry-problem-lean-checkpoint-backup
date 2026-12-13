import PaperILean.OriginalWideSeedGrid

namespace PaperI.WideRibbon

/-- The fixed sampled slopes multiply the seed count with no new height factor. -/
theorem wide_seed_slope_card {k a b : ℕ} {P M c H : ℝ} (hk : 1 ≤ k)
    (hM : 0 ≤ M) (hc : 0 < c) (hH : 1 ≤ H)
    (hseed : (2*(M/c)+3)^k ≤ P^a) (T : Finset ℝ) (hT : (T.card:ℝ) ≤ P^b) :
    (Fintype.card (↥(seedGrid k M c H) × ↥T) : ℝ) ≤ P^(a+b)*H^(2*(k:ℝ)-1) := by
  have hExp : ((2*k-1 : ℕ):ℝ) = 2*(k:ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Nat.cast_mul]
  calc
    _ ≤ (((2*(M/c)+3)^k)*H^(2*k-1))*P^b :=
      mul_le_mul (seedGrid_card hk hM hc hH) hT (by positivity) (by positivity)
    _ ≤ (P^a*H^(2*k-1))*P^b := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hseed (by positivity)) ((Nat.cast_nonneg T.card).trans hT)
    _ = _ := by rw [← Real.rpow_natCast H,hExp,pow_add]; ring

end PaperI.WideRibbon
