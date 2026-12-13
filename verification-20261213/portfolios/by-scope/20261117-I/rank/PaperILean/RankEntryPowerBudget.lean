import PaperILean.RankEntryUniformAxis

/-! Uniform polynomial envelopes used to choose the accuracy only after all
normalizing and analytic losses have been fixed. -/

namespace PaperI.RankEntryPowerBudget

def PowerEnvelope (f : ℝ → ℝ) : Prop :=
  (∀ P : ℝ, 2 ≤ P → 0 ≤ f P) ∧ ∃ A : ℕ, ∀ P : ℝ, 2 ≤ P → f P ≤ P^A

theorem constant {a : ℝ} (ha : 0 ≤ a) : PowerEnvelope (fun _ => a) := by
  refine ⟨fun _ _ => ha,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_ge a
  refine ⟨N,fun P hP => hN.trans ?_⟩
  have hn (m : ℕ) : m ≤ 2^m := by
    induction m with
    | zero => decide
    | succ n hi =>
      rw [pow_succ]
      have hpos : 0 < 2^n := by positivity
      omega
  exact (show (N:ℝ) ≤ (2:ℝ)^N by exact_mod_cast hn N).trans
    (pow_le_pow_left₀ (by norm_num) hP _)

theorem variable_envelope : PowerEnvelope id := by
  refine ⟨fun P hP => by dsimp; linarith,1,fun P _ => by simp⟩

theorem add {f g : ℝ → ℝ} (hf : PowerEnvelope f) (hg : PowerEnvelope g) :
    PowerEnvelope (fun P => f P+g P) := by
  obtain ⟨hf0,A,hA⟩ := hf
  obtain ⟨hg0,B,hB⟩ := hg
  refine ⟨fun P hP => add_nonneg (hf0 P hP) (hg0 P hP),max A B+1,?_⟩
  intro P hP
  have hP1 : 1 ≤ P := by linarith
  have hAp := (hA P hP).trans (pow_le_pow_right₀ hP1 (le_max_left A B))
  have hBp := (hB P hP).trans (pow_le_pow_right₀ hP1 (le_max_right A B))
  change f P+g P ≤ P^(max A B+1)
  calc
    _ ≤ 2*P^(max A B) := by linarith
    _ ≤ P*P^(max A B) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by rw [pow_succ,mul_comm]

theorem mul {f g : ℝ → ℝ} (hf : PowerEnvelope f) (hg : PowerEnvelope g) :
    PowerEnvelope (fun P => f P*g P) := by
  obtain ⟨hf0,A,hA⟩ := hf
  obtain ⟨hg0,B,hB⟩ := hg
  refine ⟨fun P hP => mul_nonneg (hf0 P hP) (hg0 P hP),A+B,?_⟩
  intro P hP
  rw [pow_add]
  exact mul_le_mul (hA P hP) (hB P hP) (hg0 P hP) (by positivity)

theorem pow {f : ℝ → ℝ} (hf : PowerEnvelope f) (n : ℕ) :
    PowerEnvelope (fun P => (f P)^n) := by
  obtain ⟨hf0,A,hA⟩ := hf
  refine ⟨fun P hP => pow_nonneg (hf0 P hP) n,A*n,?_⟩
  intro P hP
  rw [pow_mul]
  exact pow_le_pow_left₀ (hf0 P hP) (hA P hP) n

/-- The exact axis accuracy budget can absorb any previously chosen output
power and any prescribed real decay exponent. -/
theorem choose_accuracy (B : ℕ) (hB : 2 ≤ B) (A : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ∃ N : ℕ, ∀ P : ℝ, 2 ≤ P →
      P^A * (((P^B)^(N+8))⁻¹) ≤ P^(-L) ∧ P^A * (((P^B)^(N+8))⁻¹) ≤ 1 := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((A:ℝ)+L)
  refine ⟨N,?_⟩
  intro P hP
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hN' : (A:ℝ)+L ≤ ((B*(N+8) : ℕ):ℝ) := hN.trans (by
    exact_mod_cast (show N ≤ B*(N+8) by nlinarith))
  have he : P^A * (((P^B)^(N+8))⁻¹) = P^((A:ℝ)-((B*(N+8):ℕ):ℝ)) := by
    rw [←pow_mul, ←Real.rpow_natCast P A, ←Real.rpow_natCast P (B*(N+8)),
      ←Real.rpow_neg hP0.le, ←Real.rpow_add hP0]
    ring_nf
  rw [he]
  have hreal := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith : (A:ℝ)-((B*(N+8):ℕ):ℝ) ≤ -L)
  refine ⟨hreal,hreal.trans ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hP1 (neg_nonpos.mpr (by linarith : 0 ≤ L))).trans_eq (Real.rpow_zero P)

end PaperI.RankEntryPowerBudget
