import FResidual

/-! Quantify the determinant margins and net exponent before the
coefficient event. Leave the two later chart measures on the right. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.DChart (rqPart mixedAgenda)
open MeasureTheory
namespace PaperII.FChart

theorem residual_reduction (T : Parameters 4) (f d : ℕ) (t : ℝ) :
    ∃ (k : Model → ℕ) (E : ℝ), (∀ c, Margin c (k c)) ∧ 0 ≤ E ∧
    ∀ {κ ρ : Type} {P δ τ β C B M : ℝ} {r m a b v : ℕ}
      {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ),
      2 ≤ P → 1 ≤ C → 1 ≤ B → 0 ≤ M →
      Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A →
      (∀ Y ∈ S, sub Y j → envelope ((P^a)⁻¹) (P^T.rank) ((P^b)⁻¹)
        (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j))) →
      let H := (2:ℝ)^e
      let V := chartPart A q ℓ g S sub j e
      (P^d < H → SectionCover k f P (P^T.grid) t C H B M (V .Tz)) →
      coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
        if H ≤ P^d then ENNReal.ofReal (P^((a+1)*dimension 4+d*36) * H^(-(36:ℝ)))
        else ENNReal.ofReal (2^31 * M * (P^E*C^6) * B^46 * H^(-(657:ℝ)/17)) +
          coefficientMeasure 4 (V .A) + coefficientMeasure 4 (V .Ty) := by
  obtain ⟨k,E,hk,hE,h⟩ := small_D f T.grid t
  refine ⟨k,E,hk,hE,?_⟩
  intro κ ρ P δ τ β C B M r m a b v F A q ℓ g S sub j e hP hC hB hM hres hd H V hcov
  split
  · next hsmall => exact short_event q ℓ g S sub j e d hP hsmall
  · next hlong =>
      have hH : 1 ≤ H := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      have hK : (P^T.grid : ℝ) ≤ P^(T.grid:ℝ) := by rw [Real.rpow_natCast]
      have hz := h hP (by positivity) hK hC hH hB hM (hcov (lt_of_not_ge hlong))
      rw [split_event q ℓ g S sub j e hres hd]
      exact (measure_union_le _ _).trans (add_le_add_right
        ((measure_union_le _ _).trans (add_le_add_right hz _)) _)

theorem spare_decay {H p : ℝ} (hH : 1 ≤ H) (hp : p < 39) :
    H^(-(657:ℝ)/17) ≤ H^(-(p-1)) ∧ H^(-(657:ℝ)/17) ≤ H^(-(36:ℝ)) :=
  ⟨Real.rpow_le_rpow_of_exponent_le hH (by linarith),
    Real.rpow_le_rpow_of_exponent_le hH (by norm_num)⟩

#print axioms residual_reduction
#print axioms spare_decay
end PaperII.FChart
