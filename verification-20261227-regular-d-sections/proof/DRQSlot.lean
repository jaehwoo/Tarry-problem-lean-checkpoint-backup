import DNetApplication
import DSlotActual

/-! II790–799. Recover a prepared signed trace on the actual restricted RQ
image by keeping the phase, its selected mode and its allocated label. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
namespace PaperII.DChart

variable {κ ρ : Type} {r N : ℕ} {K M W L : ℝ} {F : ∀ b : Five 4, Family b K M r N W}

def DSelected (A : Universal F L) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop)
    (j : κ) (n : ℕ) : Prop :=
  ∀ Y ∈ phasePart A q ℓ g S sub j n, ∃ (b : Five 4) (l : (F b).Labels),
    b.1.index = 3 ∧
    input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j) ∈ A.receive ⟨.inr b,l⟩ ∧
    GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some n

theorem representative_pullback (v : Fin 3 → ℝ) (z : Gp) (Y : CoefficientSpace 4) :
    originalUpperCoefficientPullback (FollowLabel.diagonalState v Y).1 z =
      FollowLabel.representative v z Y := by
  change affineCoefficientMap 4 ![z 2,z 4,z 5] (originalUpperLinearMatrix z)
      (affineCoefficientMap 4 0 (Matrix.diagonal v) Y) = _
  rw [affineCoefficientMap_comp, zero_add]
  rfl

theorem rq_slot (A : Universal F L) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop)
    (j : κ) (n m : ℕ) (hK : 1 ≤ K) (h : DSelected A q ℓ g S sub j n)
    (Z : CoefficientSpace 4) (hZ : Z ∈ rqPart A q ℓ g S sub j n) :
    ∃ Y ∈ phasePart A q ℓ g S sub j n, FollowLabel.representative (ℓ (q j)) (g j) Y = Z ∧
      ∃ (b : Five 4) (l : (F b).Labels), b.1.index = 3 ∧
        input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j) ∈ A.receive ⟨.inr b,l⟩ ∧
        GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some n ∧
        ∃ σ f, DTrace K ((2:ℝ)^n) Z σ f ∧
          OnSlot (F b) l (augmentedStateCoordinates 4 (FollowLabel.diagonalState (ℓ (q j)) Y))
            (g j) n m σ f := by
  obtain ⟨Y,hY,rfl⟩ := hZ
  obtain ⟨b,l,hb,hx,he⟩ := h Y hY
  obtain ⟨σ,f,ht,hs⟩ := actual_d_slot A (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) b l n m hK hb hx he
  rw [representative_pullback] at ht
  exact ⟨Y,hY,rfl,b,l,hb,hx,he,σ,f,ht,hs⟩

#print axioms representative_pullback
#print axioms rq_slot
end PaperII.DChart
