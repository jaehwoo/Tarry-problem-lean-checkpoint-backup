import DActualCover

/-! The actual long-section construction and the bounded short range
together give the volume estimate at every positive dyadic level. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical
namespace PaperII.DChart

theorem allocated_tail (T : Parameters 4) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A →
      (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
      ∀ e : ℕ, coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(36:ℝ))) := by
  obtain ⟨k,hk⟩ := uniform_stability
  let n := needed k T.chartPower
  obtain ⟨β₀,hsh⟩ := left_to_sheets (n*24+2)
  obtain ⟨E₀,hvol⟩ := uniform_tail T.grid a (boxPower n) (n*24) 0 β₀ le_rfl
  let E := max (max E₀ (n*24)) ⌈106*(diagPower n+2) + k⌉₊
  have hE : E₀ ≤ E := le_trans (le_max_left _ _) (le_max_left _ _)
  have he : n*24 ≤ E := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK : 106*(diagPower n+2) + k ≤ (E:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨6+E*32,?_⟩
  intro κ ρ P Q δ F A q ℓ g S sub j hP hQ hres hd e
  refine hvol E hE P Q hP hQ A (ℓ (q j)) (g j) e _ ?_ ?_
  · rintro _ ⟨Y,hY,rfl⟩
    have hm := hY.2.2
    rw [FollowLabel.phase_eq] at hm
    exact hm
  · intro hH
    have ha : 0 ≤ diagPower n + 2 := by unfold diagPower; positivity
    exact hsh hk hP hQ ha hK (by positivity) le_rfl
      (actual_cover hP hQ hr hU hres hd he hH.le)

#print axioms allocated_tail
end PaperII.DChart
