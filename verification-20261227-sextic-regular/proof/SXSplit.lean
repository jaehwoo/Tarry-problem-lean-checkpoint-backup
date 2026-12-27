import SXFResidual
/-! The full mode has level none. Thus the four regular chart events
already cover every specified level some e. The regular d contribution
can be added to a bound on Tz without changing the assignment. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.SVChart (rqPart)
open MeasureTheory
namespace PaperII.SFChart

theorem split_positive_level {κ ρ : Type} {P δ : ℝ} {T : Parameters 6}
    {r a : ℕ} {F : Charts T r a P δ} (A : Universal F (P^a))
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 6)) (sub : CoefficientSpace 6 → κ → Prop) (j : κ) (e : ℕ) :
    let V := chartPart A q ℓ g S sub j e
    rqPart A q ℓ g S sub j e = V .D ∪ V .Tz ∪ V .A ∪ V .Ty := by
  intro V
  have hs (w) : V w ⊆ rqPart A q ℓ g S sub j e := by
    rintro _ ⟨Y,⟨hy,⟨hsub,_⟩,hph⟩,rfl⟩
    exact ⟨Y,⟨hy,hsub,hph⟩,rfl⟩
  refine Set.Subset.antisymm ?_ (Set.union_subset
    (Set.union_subset (Set.union_subset (hs _) (hs _)) (hs _)) (hs _))
  rintro _ ⟨Y,⟨hy,hsub,hph⟩,rfl⟩
  have hkeep := hph
  obtain ⟨⟨_,t,l⟩,⟨_,hx⟩,hl⟩ := hph
  cases t with
  | inl _ => contradiction
  | inr z =>
    have hv : FollowLabel.representative (ℓ (q j)) (g j) Y ∈ V z.1 :=
      ⟨Y,⟨hy,⟨hsub,z,rfl,A.valid_mode _ l _ hx⟩,hkeep⟩,rfl⟩
    cases hz : z.1 with
    | D => exact Or.inl (Or.inl (Or.inl (hz ▸ hv)))
    | Tz => exact Or.inl (Or.inl (Or.inr (hz ▸ hv)))
    | A => exact Or.inl (Or.inr (hz ▸ hv))
    | Ty => exact Or.inr (hz ▸ hv)


#print axioms split_positive_level
end PaperII.SFChart
