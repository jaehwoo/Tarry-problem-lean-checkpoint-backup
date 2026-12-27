import DAllocatedTail

/-! A full-rank piece has level none. On a specified dyadic level,
restricting to the D mode therefore leaves both the original event and
its RQ image unchanged whenever every allowed five-column mode omits D. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical
namespace PaperII.DChart

variable {κ ρ : Type} {r N : ℕ} {K M W D : ℝ} {F : ∀ z : Five 4, Family z K M r N W}

theorem rqPart_restrict_d (A : Universal F D) (q : κ → ρ)
    (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ)
    (hd : ∀ Y ∈ S, sub Y j → ∀ t : Five 4,
      input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j) ∈ A.E (.inr t) → t.1.index = 3) :
    rqPart A q ℓ g S sub j e =
      rqPart A q ℓ g S (fun Y i => sub Y i ∧ dBranch A (ℓ (q i)) (g i) Y) j e := by
  unfold rqPart
  apply congrArg (Set.image _)
  apply Set.ext
  intro Y
  constructor
  · rintro ⟨hy,hsub,hph⟩
    refine ⟨hy,⟨hsub,?_⟩,hph⟩
    obtain ⟨⟨i,t,l⟩,⟨_,hx⟩,hl⟩ := hph
    cases t with
    | inl f =>
      change (none : Option ℕ) = some e at hl
      exact False.elim (by cases hl)
    | inr t =>
      have ht := A.valid_mode (.inr t) l _ hx
      exact ⟨t,hd Y hy hsub t ht,ht⟩
  · exact fun h => ⟨h.1,h.2.1.1,h.2.2⟩

#print axioms rqPart_restrict_d
end PaperII.DChart
