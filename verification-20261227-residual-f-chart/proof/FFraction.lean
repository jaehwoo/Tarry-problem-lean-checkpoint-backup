import FUniform

/-! II926. A power threshold chosen after the short fraction suffices
for the normalized A error. A common integer exponent A covers the
ratio u/v, the implicit constant in the error, and the d,e window.
The extra L can shrink the fraction further when required. -/
noncomputable section
namespace PaperII.FChart

def fractionExponent (A K L : ℕ) := 1+3*A+2*K+L

theorem short_fraction (A K L : ℕ) (P : ℝ) (hP : 2 ≤ P) :
    let k := fractionExponent A K L
    let θ := (P^k)⁻¹
    0 < θ ∧ θ ≤ (P^L)⁻¹ ∧ ∀ u v : ℝ, P^(2*k) ≤ v → u ≤ P^A*v →
      P^A*(θ*u/v + 1/(θ*v)) ≤ ((P^K)⁻¹)^2 / P^A := by
  intro k θ
  have h1 : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  have hθ : 0 < θ := inv_pos.mpr (by positivity)
  have hA : 1 ≤ P^A := one_le_pow₀ h1
  have hL : 1 ≤ P^L := one_le_pow₀ h1
  refine ⟨hθ,inv_anti₀ (by positivity : 0 < P^L)
    (pow_le_pow_right₀ h1 (show L ≤ k by unfold k fractionExponent; omega)),?_⟩
  intro u v hv hu
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have ht : θ*u/v ≤ θ*P^A := by
    rw [div_le_iff₀ hv0,mul_assoc]
    exact mul_le_mul_of_nonneg_left hu hθ.le
  have hs : 1 / (θ*v) ≤ θ := by
    rw [div_le_iff₀ (by positivity : 0 < θ*v),← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (mul_pos hθ hθ).le)
    rw [mul_comm 2,pow_mul]
    unfold θ
    exact le_of_eq (by field_simp; ring)
  calc
    P^A*(θ*u/v + 1/(θ*v)) ≤ P^A*(θ*P^A + θ*P^A) := by
      gcongr
      exact hs.trans (le_mul_of_one_le_right hθ.le hA)
    _ = 2 * (P^A)^2 * θ := by ring
    _ ≤ (P * P^L) * (P^A)^2 * θ := by
      gcongr
      exact hP.trans (le_mul_of_one_le_right hp.le hL)
    _ = ((P^K)⁻¹)^2 / P^A := by
      unfold θ k fractionExponent
      rw [pow_add,pow_add,pow_add,pow_one,mul_comm 3,mul_comm 2 K,pow_mul,pow_mul]
      field_simp; ring

#print axioms short_fraction

theorem parab_short_window :
    ∃ K : ℕ, ∀ A L : ℕ, ∀ P : ℝ, 2 ≤ P →
      let k := fractionExponent A K L
      let θ := (P^k)⁻¹
      0 < θ ∧ θ ≤ (P^L)⁻¹ ∧ ∀ u v : ℝ, P^(2*k) ≤ v → u ≤ P^A*v →
        ∀ h : Fin 4 → Fin 6 → ℝ,
          (∀ t, |h t 0| ≤ P^A*(θ*u/v + 1/(θ*v))) →
          (∀ t, |h t 1 - modelStates .P4 t 1| ≤ (P^K)⁻¹) →
          (∀ t, |h t 2 - modelStates .P4 t 2| ≤ (P^K)⁻¹) →
          (∀ t, |h t 3| ≤ P^A) → (∀ t, |h t 4| ≤ P^A) →
          (∀ t, |h t 5 - modelStates .P4 t 5| ≤ (P^K)⁻¹) →
          expected .P4 / 2 ≤ |(minorMatrix .P4 h).det| := by
  obtain ⟨K,hK⟩ := parab_window
  refine ⟨K,?_⟩
  intro A L P hP k θ
  have hp : 0 < P := by linarith
  obtain ⟨hθ,hL,hw⟩ := short_fraction A K L P hP
  refine ⟨hθ,hL,?_⟩
  intro u v hv hu h ha
  exact hK P hP (P^A) (by positivity) h (fun t => (ha t).trans (hw u v hv hu))

#print axioms parab_short_window
end PaperII.FChart
