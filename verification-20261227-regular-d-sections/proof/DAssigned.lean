import DWitness
import DRQSlot

/-! From short-interval rate comparisons on the actual d allocation
to a finite frame cover of the fixed representative event. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
namespace PaperII.DChart

variable {κ ρ : Type} {r N : ℕ} {R M W L : ℝ} {F : ∀ b : Five 4, Family b R M r N W}

/-- Only the long d branch of the restricted event is involved. One
spacing per row is fixed before varying the phase and the owner. -/
def AssignedRates (K c m : ℕ) (A₀ P : ℝ) (A : Universal F L)
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop)
    (j : κ) (n : ℕ) : Prop :=
  DSelected A q ℓ g S sub j n ∧
  ∃ spacing : Row → ℝ, ∀ Y ∈ phasePart A q ℓ g S sub j n,
    let X := FollowLabel.diagonalState (ℓ (q j)) Y
    ∀ (b : Five 4) (l : (F b).Labels), b.1.index = 3 →
      input X (g j) ∈ A.receive ⟨.inr b,l⟩ →
      GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some n →
      ∀ σ f, OnSlot (F b) l (augmentedStateCoordinates 4 X) (g j) n m σ f →
        ShortRates K c A₀ P ((2:ℝ)^n) spacing f

theorem assigned_cover {K c k m e : ℕ} {A₀ P Q : ℝ}
    {G : ∀ b : Five 4, Family b (P^k) M r N W} {A : Universal G L}
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp}
    {S : Set (CoefficientSpace 4)} {sub : CoefficientSpace 4 → κ → Prop} {j : κ} {n : ℕ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hc : 1 ≤ c) (he : c ≤ e)
    (h : AssignedRates K c m A₀ P A q ℓ g S sub j n) :
    LeftCover K k (9+3*c+c+c) e (c+2) (A₀+2) P Q ((2:ℝ)^n) (rqPart A q ℓ g S sub j n) := by
  obtain ⟨hd,spacing,hr⟩ := h
  apply rates_to_cover hP hQ (one_le_pow₀ (by norm_num)) hc he spacing
  intro Z hZ
  obtain ⟨Y,hY,_,b,l,hb,hx,hl,σ,f,ht,hs⟩ :=
    rq_slot A q ℓ g S sub j n m (one_le_pow₀ (by linarith)) hd Z hZ
  exact ⟨σ,f,ht,hr Y hY b l hb hx hl σ f hs⟩

#print axioms assigned_cover
end PaperII.DChart
