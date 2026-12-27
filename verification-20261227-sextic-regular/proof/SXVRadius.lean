import DRadius
import SXVSource

/-! II1285–1301 and II1407. The low-cutoff inequality of the given physical
family leaves a strict power margin after the logarithmic cost. -/
noncomputable section
open PaperI PaperI.MainAssemblyDecember Filter
namespace PaperII.SVChart

theorem family_decay {p Ap Bp Cnet : ℝ}
    (D : MainAssemblyDecember.Family 6 p Ap Bp Cnet) (hp : 129 < p) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
      (∀ R : ℝ, 2 ≤ R →
        R^(D.δ*Ap/p-(1-D.δ)*(p-(chi 6:ℝ)-3)/(2*(6:ℝ)*p))*(sourceLogScale 2 R)^(Bp/p)
        ≤ C*R^(-σ)) ∧ Summable (fun n : ℕ => ((2:ℝ)^(n+1))^(-σ)) := by
  let u := p-(chi 6:ℝ)-3
  let σ := (1-D.δ)*u/(8*6*p)
  have hp0 : 0 < p := by linarith
  have hu : 0 < u := by
    norm_num [u, show chi 6 = 126 by decide]
    linarith
  have hδ : 0 < 1-D.δ := by linarith [D.hδ']
  have hσ : 0 < σ := by unfold σ; positivity
  have hlow : D.δ*Ap/p < (1-D.δ)*u/(4*6*p) := by
    simpa only [Nat.cast_ofNat] using D.low
  have he : D.δ*Ap/p-(1-D.δ)*u/(2*6*p)+σ ≤ -σ := by
    have h4 : (1-D.δ)*u/(4*6*p) = 2*σ := by unfold σ; ring
    have h2 : (1-D.δ)*u/(2*6*p) = 4*σ := by unfold σ; ring
    rw [h4] at hlow
    rw [h2]
    linarith
  obtain ⟨C,hC,hlog⟩ := sourceLogScale_rpow_le 2 (Bp/p) σ le_rfl hσ
  refine ⟨σ,hσ,C,hC,?_,DChart.dyadic_decay hσ⟩
  intro R hR
  have hR0 : 0 < R := by linarith
  calc
    _ ≤ R^(D.δ*Ap/p-(1-D.δ)*u/(2*6*p))*(C*R^σ) :=
      mul_le_mul_of_nonneg_left (hlog R hR) (Real.rpow_nonneg hR0.le _)
    _ = C*R^(D.δ*Ap/p-(1-D.δ)*u/(2*6*p)+σ) := by
      rw [Real.rpow_add hR0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) he) hC.le

#print axioms family_decay
end PaperII.SVChart
