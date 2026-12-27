import DAnnular

/-! II801 and II870. Use a common power of R for the original family.
Convergence is stated in the extended nonnegative reals, including the
finiteness of each term. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.DChart

theorem radius_ge_two (n : ℕ) : 2 ≤ (2:ℝ)^(n+1) := by
  simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ))
    (show 1 ≤ n+1 by omega)

theorem dyadic_finite {σ M : ℝ} (hM : 0 ≤ M)
    (hs : Summable (fun n : ℕ => ((2:ℝ)^(n+1))^(-σ)))
    (f : ∀ R : ℝ, 2 ≤ R → ℝ≥0∞)
    (h : ∀ R hR, f R hR ≤ ENNReal.ofReal (M * R^(-σ))) :
    (∑' n : ℕ, f ((2:ℝ)^(n+1)) (radius_ge_two n)) < ⊤ := by
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => h _ (radius_ge_two n)) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs.mul_left M)]
  exact ENNReal.ofReal_lt_top

variable {p U V Z η : ℝ}

def Summed (D : MainAssemblyDecember.Family 4 p U V Z)
    (K : Set PhysicalSpace) (hK : IsCompact K)
    (e : ∀ R hR, Rule D K hK R hR) (σ : ℝ) : Prop :=
  ∀ A c : ℝ, 0 ≤ A → 1 ≤ c → ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f : PhysicalSpace → ℂ), SmoothCompactAmplitude f →
      tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ A) →
      ∀ z : ∀ R hR, Rule D K hK R hR,
        (∀ R hR d Y j, z R hR d Y j → e R hR d Y j) →
        (∀ R hR, annularSize D K hK R hR (z R hR) f c ≤ ENNReal.ofReal (M*R^(-σ))) ∧
        (∑' n : ℕ, annularSize D K hK _ (radius_ge_two n)
          (z _ (radius_ge_two n)) f c) < ⊤

theorem sum_of_allocation
    {T : Parameters 4} {m r a b v l E s : ℕ} {τ β : ℝ}
    (D : MainAssemblyDecember.Family 4 p U V Z)
    (hp : 38 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 38) (hnet : 0 ≤ Z) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (K : Set PhysicalSpace) (hK : IsCompact K)
      {C W B : ℝ}, 0 ≤ B → ∀ e : ∀ R hR, Rule D K hK R hR,
      (∀ R hR, PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR)) →
      Summed D K hK e σ := by
  obtain ⟨σ,hσ,H,hH,hR,hs⟩ := family_decay D hp
  refine ⟨σ,hσ,?_⟩
  intro K hK C W B hB e he A c hA hc
  obtain ⟨M,hM,h⟩ := annular_shape_bound D hp hη hq hnet K hK hB e he A c hA hc
  refine ⟨M*H,mul_nonneg hM hH.le,?_⟩
  intro f hf hK' ha z hz
  have bound (R : ℝ) (hR' : 2 ≤ R) :
      annularSize D K hK R hR' (z R hR') f c ≤ ENNReal.ofReal (M*H*R^(-σ)) := by
    refine (h f hf hK' ha R hR' _ (hz R hR')).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hR R hR') hM
  exact ⟨bound,dyadic_finite (mul_nonneg hM hH.le) hs
    (fun R hR' => annularSize D K hK R hR' (z R hR') f c) bound⟩

#print axioms radius_ge_two
#print axioms dyadic_finite
#print axioms sum_of_allocation
end PaperII.DChart
