import PaperILean.CommonNullActualSlotReadout

/-! Bound the literal seed polynomial format over the finite ranked
slots before any dyadic widths, residuals, or original labels are fixed. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MvPolynomial
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem original_precut_seed_sign_budget (hQE : PublishedRealSemialgebraicity)
    {α : Type} [Fintype α] {A : SideGraph α} (hA : HasPolynomialSignDescription A)
    {U : Set (((α ⊕ Unit) ⊕ Fin 4) → ℝ)} (hU : RD U) (V : ℕ) :
    ∃ s D : ℕ, ∀ j : Fin V × Bool, ∀ (p : (α ⊕ Unit) → ℝ)
      (a b : ℝ) (Γ : ℝ → ℝ) (d v : Plane → ℝ) (E : Set Plane),
      graphArc a b Γ⊆E →
      SideReadout (rawSlotMidpoint (RankedFiberCell (scaleBoxFamily A) j.1.val j.2)) p Γ a b →
      (∀ q : Fin 4 → ℝ, Sum.elim p q∈U ↔ q∈ShortProjectionCaps.fieldGraph E d v) →
      ∃ B : Finset (MvPolynomial (Unit ⊕ Fin 4) ℝ), B.card≤s ∧
        (∀ q∈B,q.totalDegree≤D) ∧ PolynomialSignDetermined B
          (originalSeedGraph a b (fun z => (Γ z,z)) d v) := by
  classical
  let M (j : Fin V × Bool) := rawSlotMidpoint (RankedFiberCell (scaleBoxFamily A) j.1.val j.2)
  have hRaw (j : Fin V × Bool) : RD (M j) :=
    rawSlotMidpoint_definable (pre_cut_scaled_slot_formats hQE A hA j.1.val j.2)
  have h (j : Fin V × Bool) := seed_graph_sign_budget hQE (asScalarGraph_definable (hRaw j)) hU
  choose s D h using h
  let S := Finset.univ.sup s
  let D₀ := Finset.univ.sup D
  refine ⟨S,D₀,?_⟩
  intro j p a b Γ d v E hArc hSlot hF
  obtain ⟨B,hB,hD,hGraph⟩ := h j p a b Γ d v E hArc hSlot hF
  refine ⟨B,hB.trans ?_,fun q hq => (hD q hq).trans ?_,hGraph⟩
  · exact Finset.le_sup (f:=s) (Finset.mem_univ j)
  · exact Finset.le_sup (f:=D) (Finset.mem_univ j)

end

end PaperI.CommonNullAssignment
