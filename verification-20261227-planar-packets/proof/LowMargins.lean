import MainAssemblyDecember

/-! Paper II 1644, 5116–5136, 5177–5185. Numerical choices only.
The tail estimates and the physical incidence inequality are separate statements. -/
noncomputable section
open PaperI
namespace PaperII.LowDegrees

def stripWidth : ℕ → ℝ
  | 4 => 1
  | 5 => 1/2
  | 6 | 7 | 8 => 1/16
  | _ => 1/4

def surfaceExponent : ℕ → ℝ
  | 4 => 38
  | 5 => 145/2
  | 6 => 513/4
  | 7 => 429/2
  | 8 => 673/2
  | 9 => 1009/2
  | k => (chi k : ℝ) + 7/2

def regularExponent : ℕ → ℝ
  | 4 => 36
  | 5 => 73
  | 6 => 148
  | 7 => 243
  | 8 => 382
  | 9 => 518
  | 10 => 819
  | 11 => 1139
  | 12 => 1544
  | 13 => 2046
  | _ => 0

def middleLoss (k : ℕ) (q : ℝ) : ℝ := if k = 4 then q - 36 else 0

theorem table_margins (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) :
    1/16 ≤ stripWidth k ∧ (chi k : ℝ)+2+stripWidth k ≤ surfaceExponent k ∧
    (5 ≤ k → (chi k : ℝ)+2+stripWidth k ≤ regularExponent k) := by
  interval_cases k <;> norm_num [stripWidth, surfaceExponent, regularExponent, chi, Nat.choose]

theorem eta_exists (k : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) (p : ℝ)
    (hp : (chi k : ℝ)+3 < p) (hp' : p < (chi k : ℝ)+3+stripWidth k) :
    ∃ η : ℝ, 0 < η ∧ (1+η)*(p-1) < surfaceExponent k ∧
      (5 ≤ k → (1+η)*(p-1) < regularExponent k) := by
  obtain ⟨_,hs,hr⟩ := table_margins k hk hk'
  have h : 0 < p-1 := by linarith [Nat.cast_nonneg (α := ℝ) (chi k)]
  obtain ⟨q,hq,hq'⟩ := exists_between (show p-1 < (chi k : ℝ)+2+stripWidth k by linarith)
  refine ⟨q/(p-1)-1, sub_pos.mpr ((one_lt_div h).mpr hq), ?_⟩
  rw [show 1+(q/(p-1)-1) = q/(p-1) by ring, div_mul_cancel₀ _ h.ne']
  exact ⟨hq'.trans_le hs, fun hk5 => hq'.trans_le (hr hk5)⟩

theorem quartic_powers (p η : ℝ) (hp : 38 < p) (hη : 0 < η)
    (hq : (1+η)*(p-1) < 38) :
    let q := (1+η)*(p-1)
    let γ := middleLoss 4 q
    0 < γ ∧ p-(chi 4 : ℝ)-3 = p-38 ∧
      p-(chi 4 : ℝ)-1-γ = 1-η*(p-1) ∧ p-(chi 4 : ℝ)+1 = p-34 ∧
      0 < p-38 ∧ 0 < 1-η*(p-1) ∧ 0 < p-34 := by
  have h : 0 < η*(p-1) := mul_pos hη (by linarith)
  norm_num [middleLoss, show chi 4 = 35 by decide]
  all_goals repeat' apply And.intro
  all_goals linarith

theorem physical_powers (k : ℕ) (p η : ℝ) (hp : (chi k : ℝ)+3 < p)
    (hη : 0 < η) (hq : (1+η)*(p-1) < surfaceExponent k) :
    let γ := middleLoss k ((1+η)*(p-1))
    1 < p ∧ 0 ≤ γ ∧ 0 < p-(chi k : ℝ)-3 ∧
      0 < p-(chi k : ℝ)-1-γ ∧ 0 < p-(chi k : ℝ)+1 := by
  have hp1 : 1 < p := by linarith [Nat.cast_nonneg (α := ℝ) (chi k)]
  refine ⟨hp1, ?_, by linarith, ?_, by linarith⟩
  · by_cases hk : k = 4
    · subst k
      norm_num [show chi 4 = 35 by decide] at hp
      exact (quartic_powers p η hp hη hq).1.le
    · simp [middleLoss, hk]
  · by_cases hk : k = 4
    · subst k
      norm_num [show chi 4 = 35 by decide] at hp
      obtain ⟨_,_,hmid,_,_,hpos,_⟩ := quartic_powers p η hp hη hq
      exact hmid.symm ▸ hpos
    · simp only [middleLoss, if_neg hk]
      linarith

#print axioms table_margins
#print axioms eta_exists
#print axioms quartic_powers
#print axioms physical_powers
end PaperII.LowDegrees
