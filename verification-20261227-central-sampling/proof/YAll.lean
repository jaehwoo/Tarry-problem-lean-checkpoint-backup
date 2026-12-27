import YCutoff

/-! Apply the combined d, Tz and significant A bounds at every
level. Above the short threshold, only the interchange term is retained. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic PaperII.DChart
open PaperII.FChart (chartPart short_event envelope residualBin)
open scoped Classical
namespace PaperII.YChart

theorem reduce_all (T : Parameters 4) (r a b v E s : ℕ) (SwapPart : SwapRule)
    (hlong : OrdinaryLong T r a b v E SwapPart) :
    ∃ z n l : ℕ, ∀ {κ ρ : Type} {P δ τ β d₁ d₂ : ℝ} {m : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 4) r m a b v 24 τ β P δ F A →
    0 < d₁ → d₁ ≤ 1 → d₁ ≤ d₂ →
    (∀ Y i k, assigned A q ℓ g Y i k → GlobalChart.length i.2 ≤ P^E/d₂) →
    let X := rqPart A q ℓ g S sub j e
    let Y := chartPart A q ℓ g S sub j e .Ty
    coefficientMeasure 4 X ≤ ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(36:ℝ))) +
      coefficientMeasure 4 Y →
    coefficientMeasure 4 X ≤ ENNReal.ofReal ((budget P d₁)^z * ((2:ℝ)^e)^(-(36:ℝ))) +
      coefficientMeasure 4 (SwapPart Y ((2:ℝ)^e) (P^T.grid) (P^n) (P^l)) := by
  obtain ⟨u,d,n,l,hu⟩ := hlong
  let z := max (max s u) ((a+1)*dimension 4 + d*36)
  refine ⟨z+1,n,l,?_⟩
  intro κ ρ P δ τ β d₁ d₂ m F A q ℓ g S sub j e hP hres hd hd' hle hcut X Y hx
  have hQ := budget_ge hP hd hd'
  have h1 : 1 ≤ budget P d₁ := by linarith
  have hH := one_le_pow₀ (n:=e) (show (1:ℝ) ≤ 2 by norm_num)
  by_cases hy : X.Nonempty
  · have hmax := level_cutoff hP hd hle hcut hy
    rcases le_total (P^d) ((2:ℝ)^e) with hl|hs
    · have hy' := hu q ℓ g S sub j e hP hres hl hd hd' hmax
      refine hx.trans ((add_le_add le_rfl hy').trans ?_)
      rw [← add_assoc]
      exact add_le_add (pay_two hP hQ hH (by unfold z; omega) (by unfold z; omega)) le_rfl
    · refine le_trans (short_event (A:=A) q ℓ g S sub j e d hP hs) (le_trans ?_ (le_add_of_nonneg_right (zero_le _)))
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_left₀ (by linarith) hQ _).trans (pow_le_pow_right₀ h1 (by unfold z; omega))
  · rw [Set.not_nonempty_iff_eq_empty.mp hy,MeasureTheory.measure_empty]
    exact bot_le

#print axioms reduce_all

end PaperII.YChart

