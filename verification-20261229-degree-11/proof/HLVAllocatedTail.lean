import HLVLeftSheet
import HLVNetApplication
import HLVActualCover

noncomputable section
namespace PaperII.LVChart

theorem uniform_stability (hTable : Table) : ∃ K : ℕ, Stable K := stable_of_table hTable

#print axioms uniform_stability
end PaperII.LVChart
end

/-! The actual long-section construction and the bounded short range
together give the volume estimate at every positive dyadic level. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.ElevenD
open scoped Classical
namespace PaperII.LVChart

theorem allocated_tail (hTable : Table) (T : Parameters 11) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (mixedAgenda 11) r m a b v 24 τ β P δ F A →
      (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
      ∀ e : ℕ, coefficientMeasure 11 (rqPart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(1139:ℝ))) := by
  obtain ⟨k,hk⟩ := uniform_stability hTable
  let n := needed k T.chartPower
  obtain ⟨β₀,hsh⟩ := left_to_sheets (n*24+2)
  obtain ⟨E₀,hvol⟩ := uniform_tail T.grid a (boxPower n) (n*24) 0 β₀ le_rfl
  let E := max (max E₀ (n*24)) ⌈3003*(diagPower n+2) + k⌉₊
  have hE : E₀ ≤ E := le_trans (le_max_left _ _) (le_max_left _ _)
  have he : n*24 ≤ E := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK : 3003*(diagPower n+2) + k ≤ (E:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨7+E*181,?_⟩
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

/-- II1592–1632 in the original affine coefficient coordinates. -/
theorem original_anchor (hTable : Table) (T : Parameters 11) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop) (j : κ)
      (c : PhysicalSpace) (B M : Matrix (Fin 3) (Fin 3) ℝ),
      IncFrame.Data (ℓ (q j)) c B (g j) M →
      2 ≤ P → Result T (mixedAgenda 11) r m a b v 24 τ β P δ F A →
      (∀ Y ∈ S, sub Y j → dBranch A (ℓ (q j)) (g j) Y) →
      ∀ e : ℕ, coefficientMeasure 11 (affineCoefficientMap 11 c B '' phasePart A q ℓ g S sub j e) ≤
        ENNReal.ofReal (P^s * ((2:ℝ)^e)^(-(1139:ℝ))) := by
  obtain ⟨s,h⟩ := allocated_tail hTable T hU r m a b v hr τ β
  refine ⟨s + 3 * chi 11,?_⟩
  intro κ ρ P δ F A q ℓ g S sub j c B M hf hP hres hd e
  refine (DChart.restricted_anchor hf (phasePart A q ℓ g S sub j e)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h q ℓ g S sub j hP le_rfl hres hd e) (zero_le _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc,mul_comm _ (P^s)]
  apply ENNReal.ofReal_le_ofReal
  have h8 : (8:ℝ) ≤ P^3 :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hP 3)
  rw [pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h8 _) (by positivity))
    (by positivity)

#print axioms original_anchor
end PaperII.LVChart
end
