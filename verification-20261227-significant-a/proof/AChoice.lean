import AMargins
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.AChart

variable {B H σ : ℝ}

theorem signed_spacing {L : ℝ} (h5 : B^5 ≤ L) (hB : 8 ≤ B) (hH : B ≤ H) (hs : σ*σ = 1) :
    0 < L ∧ 0 < H/L ∧ H/L*4 ≤ H/2 ∧ 8*(H/L)*B^2 ≤ B⁻¹*H ∧ |σ*(H/L)| = H/L := by
  have b : 1 ≤ B := by linarith
  have h : 0 < H := by linarith
  have b0 : 0 < B := by linarith
  have h8 := (hB.trans (le_self_pow₀ b (by decide : 5 ≠ 0))).trans h5
  have l0 : 0 < L := by linarith only [h8]
  have h8' : 8*B^3 ≤ L := by
    calc
      _ ≤ B*B^3 := by gcongr
      _ = B^4 := by ring
      _ ≤ _ := (pow_le_pow_right₀ b (by decide : 4 ≤ 5)).trans h5
  refine ⟨l0,div_pos h l0,?_,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_div_iff₀ l0 (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left h8 h.le]
  · rw [← mul_div_assoc,div_mul_eq_mul_div,inv_mul_eq_div,div_le_div_iff₀ l0 b0]
    nlinarith only [mul_le_mul_of_nonneg_left h8' h.le]
  · have he : |σ| = 1 := by
      rw [← sq] at hs
      rcases sq_eq_one_iff.mp hs with h'|h' <;> simp [h']
    rw [abs_mul,he,one_mul,abs_of_pos (div_pos h l0)]

#print axioms signed_spacing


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

theorem absorb_a (E : ℝ) (n : ℕ) :
    ∃ s : ℕ, ∀ P : ℝ, 2 ≤ P →
      16 * (P^E*((P^n)^2400)^6) * ((P^n)^12)^13 ≤ P^s := by
  obtain ⟨e,he⟩ := exists_nat_ge E
  refine ⟨4 + (e + n*2400*6) + n*12*13,?_⟩
  intro P hP
  have h1 : 1 ≤ P := by linarith
  have hE : P^E ≤ P^e := (Real.rpow_le_rpow_of_exponent_le h1 he).trans_eq
    (Real.rpow_natCast P e)
  have hc : (16:ℝ) ≤ P^4 := by
    exact (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) hP _)
  rw [pow_add,pow_add,pow_add,pow_mul P (n*2400),pow_mul P n 2400,
    pow_mul P (n*12),pow_mul P n 12]
  gcongr

#print axioms choose_exponents
#print axioms absorb_a
end PaperII.AChart

