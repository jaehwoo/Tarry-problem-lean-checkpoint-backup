import PaperILean.CollarNetWhole

namespace PaperI.CollarNet
open scoped BigOperators
noncomputable section

def HasPowerBound (f : ℝ→ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∀ m ≥ (1:ℝ), |f m| ≤ C*m^e

theorem HasPowerBound.const (c : ℝ) : HasPowerBound (fun _ => c) :=
  ⟨|c|, abs_nonneg _, 0, fun _ _ => by simp⟩

theorem HasPowerBound.id : HasPowerBound (fun m => m) :=
  ⟨1, zero_le_one, 1, fun m hm => by simp [abs_of_nonneg (zero_le_one.trans hm)]⟩

theorem HasPowerBound.add {f g : ℝ→ℝ} (hf : HasPowerBound f) (hg : HasPowerBound g) :
    HasPowerBound (fun m => f m+g m) := by
  obtain ⟨A,hA,a,ha⟩ := hf
  obtain ⟨B,hB,b,hb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,max a b,fun m hm => ?_⟩
  apply (abs_add_le _ _).trans
  rw [add_mul]
  exact add_le_add ((ha m hm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (le_max_left _ _)) hA))
    ((hb m hm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (le_max_right _ _)) hB))

theorem HasPowerBound.mul {f g : ℝ→ℝ} (hf : HasPowerBound f) (hg : HasPowerBound g) :
    HasPowerBound (fun m => f m*g m) := by
  obtain ⟨A,hA,a,ha⟩ := hf
  obtain ⟨B,hB,b,hb⟩ := hg
  refine ⟨A*B,mul_nonneg hA hB,a+b,fun m hm => ?_⟩
  rw [abs_mul,pow_add,show A*B*(m^a*m^b)=A*m^a*(B*m^b) by ring]
  exact mul_le_mul (ha m hm) (hb m hm) (abs_nonneg _) (by positivity)

theorem HasPowerBound.pow {f : ℝ→ℝ} (hf : HasPowerBound f) (n : ℕ) :
    HasPowerBound (fun m => f m^n) := by
  obtain ⟨A,hA,a,ha⟩ := hf
  refine ⟨A^n,pow_nonneg hA _,a*n,fun m hm => ?_⟩
  rw [abs_pow,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha m hm) _

theorem implicitBound_power {f : ℝ→ℝ} (hf : HasPowerBound f) (N : ℕ) :
    HasPowerBound (fun m => implicitBound (f m) N) := by
  induction N with
  | zero => exact HasPowerBound.const 1
  | succ N ih =>
    let hP := HasPowerBound.const (partitionBound N)
    let hB := (hP.mul hf).mul (ih.pow N)
    exact ih.add (((HasPowerBound.const ((2:ℝ)^N)).mul
      ((hP.mul ((HasPowerBound.const (N.factorial:ℝ)).mul (hf.pow (N+1)))).mul (hB.pow N))).mul hB)

theorem collar_eqBound_power (N : ℕ) : HasPowerBound (collarEqBound N) := by
  unfold collarEqBound collarTBound collarBBound
  let hi := HasPowerBound.id
  let hc := HasPowerBound.const
  let hP := hc (partitionBound N)
  have hB := (hc 2).add ((hc 2).add ((hc ((2:ℝ)^(N+1))).mul ((hP.mul hi).mul (hc ((2:ℝ)^N)))))
  exact ((hc ((2:ℝ)^(N+1))).mul ((hP.mul ((hP.mul ((hc (N.factorial:ℝ)).mul (hi.pow (N+1)))).mul
    (hi.pow N))).mul (hB.pow N))).add (((hc ((1 + (2:ℝ)^(N+1))^3)).mul hi).mul (hc 5))

theorem collarWidth_power (N : ℕ) : HasPowerBound (collarWidthConstant N) := by
  unfold collarWidthConstant
  let hc := HasPowerBound.const
  let hi := HasPowerBound.id
  have hU := implicitBound_power (hi.add (collar_eqBound_power N)) (N+1)
  have hBB : HasPowerBound (collarBBound N) :=
    (hc ((2:ℝ)^(N+1))).mul (((hc (partitionBound N)).mul hi).mul (hc ((2:ℝ)^N)))
  have hV : HasPowerBound (collarVerticalBound N) :=
    ((hc (partitionBound (N+1))).mul ((hc 2).add hBB)).mul (hU.pow (N+1))
  have hB := (((hc 1).add hU).add hV).pow (N+1)
  exact (hc (partitionBound (N+1))).mul (((hc ((2:ℝ)^(N+1))).mul hB).add hB |>.add
    (((hc ((N+1:ℕ):ℝ)).mul hB).mul hU))

theorem collar_width_loss_polynomial (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∀ M ≥ (1:ℝ),
      collarWidthConstant (2*k-1) ((2:ℝ)^(2*k)*M) ≤ C*M^e := by
  obtain ⟨C,hC,e,he⟩ := collarWidth_power (2*k-1)
  refine ⟨C*((2:ℝ)^(2*k))^e,by positivity,e,fun M hM => ?_⟩
  refine (le_abs_self _).trans ((he _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM)).trans_eq ?_)
  rw [mul_pow,mul_assoc]

/-- Choosing the displayed mesh prefactor to be inverse-polynomial in the
prepared parameter makes the net bound polynomial in that same parameter. -/
theorem collar_grid_loss_polynomial {k : ℕ} {M c : ℝ} (hM : 1 ≤ M) (hc : 0 < c)
    {r : ℕ} (hcr : c⁻¹ ≤ M^r) :
    (2*(M/c)+3)^(4*k+2) ≤ (5:ℝ)^(4*k+2)*M^((r+1)*(4*k+2)) := by
  have h : M/c ≤ M^(r+1) := by
    rw [div_eq_mul_inv,pow_succ,mul_comm (M^r) M]
    exact mul_le_mul_of_nonneg_left hcr (zero_le_one.trans hM)
  have hone : 1 ≤ M^(r+1) := one_le_pow₀ hM
  have he : 2*(M/c)+3 ≤ 5*M^(r+1) := by linarith
  have hpos : 0 ≤ 2*(M/c)+3 := by positivity
  exact (pow_le_pow_left₀ hpos he _).trans_eq (by rw [mul_pow,pow_mul])

end
end PaperI.CollarNet
