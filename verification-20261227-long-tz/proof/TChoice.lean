import TSignedCover
import TLayout

/-! II945. Choose the slot precision uniformly over the four model
minors, then absorb the common net and summation factors. -/
noncomputable section
namespace PaperII.FChart

theorem choose_exponents (k : Model → ℕ) (n₀ : ℕ) :
    ∃ n : ℕ, n₀ ≤ n ∧ ∀ P : ℝ, 2 ≤ P → 8 ≤ P^n ∧
      ∀ c, (P^n)⁻¹ ≤ ((P^(k c))⁻¹)^2/16384 := by
  let m := Finset.univ.sup k
  let n := max n₀ (m*2+14)
  have hn : m*2+14 ≤ n := le_max_right _ _
  refine ⟨n,le_max_left _ _,?_⟩
  intro P hP
  have h1 : 1 ≤ P := by linarith
  constructor
  · calc
      (8:ℝ) = 2^3 := by norm_num
      _ ≤ P^3 := pow_le_pow_left₀ (by norm_num) hP _
      _ ≤ P^n := pow_le_pow_right₀ h1 (by omega)
  intro c
  have hk : k c ≤ m := Finset.le_sup (f:=k) (Finset.mem_univ c)
  have h : (P^(k c))^2*16384 ≤ P^n := by
    calc
      _ ≤ (P^(k c))^2*P^14 := mul_le_mul_of_nonneg_left
        ((by norm_num : (16384:ℝ) ≤ 2^14).trans (pow_le_pow_left₀ (by norm_num) hP _))
        (sq_nonneg _)
      _ ≤ P^n := by
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ h1 (by omega)
  rw [inv_pow,div_eq_mul_inv,← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr h

theorem absorb_tz (E : ℝ) (n : ℕ) :
    ∃ s : ℕ, ∀ P : ℝ, 2 ≤ P →
      2^31 * 2 * (P^E*((P^n)^20000)^6) * ((P^n)^29)^46 ≤ P^s := by
  obtain ⟨e,he⟩ := exists_nat_ge E
  refine ⟨32 + (e + n*20000*6) + n*29*46,?_⟩
  intro P hP
  have h1 : 1 ≤ P := by linarith
  have hE : P^E ≤ P^e := (Real.rpow_le_rpow_of_exponent_le h1 he).trans_eq
    (Real.rpow_natCast P e)
  have hc : (2:ℝ)^31*2 ≤ P^32 := by
    rw [← pow_succ]
    exact pow_le_pow_left₀ (by norm_num) hP _
  rw [pow_add,pow_add,pow_add,pow_mul P (n*20000),pow_mul P n 20000,
    pow_mul P (n*29),pow_mul P n 29]
  gcongr

#print axioms choose_exponents
#print axioms absorb_tz
end PaperII.FChart
