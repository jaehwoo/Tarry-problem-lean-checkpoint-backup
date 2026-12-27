import AYReuseTail
import ARankCatalogue
import ACut

/-! II877, II947–974 on the extended nine-entry agenda. The long A estimate consumes its own level
threshold. For shorter levels, use the original event bound. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.DChart (rqPart)
open PaperII.FChart (chartPart short_event)
namespace PaperII.YChart.Reuse

def LongBound (T : Parameters 4) (r a b v : ℕ) : Prop :=
  ∃ s d : ℕ, ∀ {κ ρ : Type} {P δ τ β : ℝ} {m : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ),
    2 ≤ P → Result T (jointAgenda 4) r m a b v 24 τ β P δ F A → P^d ≤ (2:ℝ)^e →
      coefficientMeasure 4 (chartPart A q ℓ g S sub j e .A) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(38:ℝ)))

private theorem combined_A_loss {P H : ℝ} {s t n : ℕ}
    (hp : 2 ≤ P) (hh : 1 ≤ H) (hs : s ≤ n) (ht : t ≤ n) :
    ENNReal.ofReal (P^s * H^(-(36:ℝ))) + ENNReal.ofReal (P^t * H^(-(38:ℝ))) ≤
      ENNReal.ofReal (P^(n+1) * H^(-(36:ℝ))) := by
  have hp1 : 1 ≤ P := by linarith
  have hz := Real.rpow_le_rpow_of_exponent_le hh (by norm_num : -(38:ℝ) ≤ -36)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ P^s * H^(-(36:ℝ)) + P^t * H^(-(36:ℝ)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))
    _ = (P^s + P^t) * H^(-(36:ℝ)) := by ring
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [pow_le_pow_right₀ hp1 hs,pow_le_pow_right₀ hp1 ht,
          mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ P^n)]) (by positivity)

theorem residual_levels (T : Parameters 4) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) (hrank : a ≤ T.rank)
    (hacc : ∀ P : ℝ, 2 ≤ P → (P^v)⁻¹ ≤ ChartSelection.margin 4 (P^a) / 8)
    (hlong : LongBound T r a b v) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ),
      2 ≤ P → Result T (jointAgenda 4) r m a b v 24 τ β P δ F A →
      let V := chartPart A q ℓ g S sub j e
      coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(36:ℝ))) +
          coefficientMeasure 4 (V .Ty) := by
  obtain ⟨t,d,hz⟩ := hlong
  obtain ⟨s,hd⟩ := combined_levels T hU r m a b v hr τ β hrank hacc
  let n := max (max s t) ((a+1)*dimension 4+d*36)
  refine ⟨n+1,?_⟩
  intro κ ρ P δ F A q ℓ g S sub j e hP hres V
  rcases le_total ((2:ℝ)^e) (P^d) with hshort|hl
  · refine (short_event (A:=A) q ℓ g S sub j e d hP hshort).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_right (zero_le _))
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith)
      (by unfold n; omega)) (by positivity)
  · refine (hd q ℓ g S sub j e hP hres).trans (add_le_add_right ?_ _)
    refine (add_le_add (le_refl _) (hz q ℓ g S sub j e hP hres hl)).trans ?_
    exact combined_A_loss hP (one_le_pow₀ (by norm_num))
      (by unfold n; omega) (by unfold n; omega)

#print axioms combined_A_loss
#print axioms residual_levels
end PaperII.YChart.Reuse

