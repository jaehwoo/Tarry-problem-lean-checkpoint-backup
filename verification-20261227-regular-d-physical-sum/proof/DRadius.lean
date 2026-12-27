import DSource

/-! II801, II870. The low-cutoff inequality of the given physical
family leaves a strict power margin after the logarithmic cost. -/
noncomputable section
open PaperI PaperI.MainAssemblyDecember Filter
namespace PaperII.DChart

theorem dyadic_decay {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => ((2:ℝ)^(n+1))^(-σ)) := by
  have he (n : ℕ) : ((2:ℝ)^(n+1))^(-σ) = ((2:ℝ)^(-σ))^n * (2:ℝ)^(-σ) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),pow_succ]
  simp_rw [he]
  have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (neg_neg_of_pos hσ)
  exact (summable_geometric_of_lt_one (by positivity) h).mul_right _

theorem summable_of_decay {f : ℕ → ℝ} {σ M R₀ : ℝ}
    (hσ : 0 < σ) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ n : ℕ, R₀ ≤ (2:ℝ)^(n+1) → f n ≤ M*((2:ℝ)^(n+1))^(-σ)) :
    Summable f := by
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^(n+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 1)
  refine ((dyadic_decay hσ).mul_left M).of_norm_bounded_eventually_nat _ ?_
  filter_upwards [ht.eventually_ge_atTop R₀] with n hn
  rw [Real.norm_of_nonneg (hf n)]
  exact h n hn

theorem family_decay {p Ap Bp Cnet : ℝ}
    (D : MainAssemblyDecember.Family 4 p Ap Bp Cnet) (hp : 38 < p) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
      (∀ R : ℝ, 2 ≤ R →
        R^(D.δ*Ap/p-(1-D.δ)*(p-(chi 4:ℝ)-3)/(2*(4:ℝ)*p))*(sourceLogScale 2 R)^(Bp/p)
        ≤ C*R^(-σ)) ∧ Summable (fun n : ℕ => ((2:ℝ)^(n+1))^(-σ)) := by
  let u := p-(chi 4:ℝ)-3
  let σ := (1-D.δ)*u/(8*4*p)
  have hp0 : 0 < p := by linarith
  have hu : 0 < u := by
    norm_num [u, show chi 4 = 35 by decide]
    linarith
  have hδ : 0 < 1-D.δ := by linarith [D.hδ']
  have hσ : 0 < σ := by unfold σ; positivity
  have hlow : D.δ*Ap/p < (1-D.δ)*u/(4*4*p) := by
    simpa only [Nat.cast_ofNat] using D.low
  have he : D.δ*Ap/p-(1-D.δ)*u/(2*4*p)+σ ≤ -σ := by
    have h4 : (1-D.δ)*u/(4*4*p) = 2*σ := by unfold σ; ring
    have h2 : (1-D.δ)*u/(2*4*p) = 4*σ := by unfold σ; ring
    rw [h4] at hlow
    rw [h2]
    linarith
  obtain ⟨C,hC,hlog⟩ := sourceLogScale_rpow_le 2 (Bp/p) σ le_rfl hσ
  refine ⟨σ,hσ,C,hC,?_,dyadic_decay hσ⟩
  intro R hR
  have hR0 : 0 < R := by linarith
  calc
    _ ≤ R^(D.δ*Ap/p-(1-D.δ)*u/(2*4*p))*(C*R^σ) :=
      mul_le_mul_of_nonneg_left (hlog R hR) (Real.rpow_nonneg hR0.le _)
    _ = C*R^(D.δ*Ap/p-(1-D.δ)*u/(2*4*p)+σ) := by
      rw [Real.rpow_add hR0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) he) hC.le

#print axioms dyadic_decay
#print axioms summable_of_decay
#print axioms family_decay
end PaperII.DChart
