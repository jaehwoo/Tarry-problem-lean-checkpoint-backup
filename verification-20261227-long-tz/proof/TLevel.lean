import TCatalogue
import TJointTail

/-! The full mode has level none. Thus the four regular chart events
already cover every specified level some e. The regular d contribution
can be added to a bound on Tz without changing the assignment. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.DChart (rqPart)
open MeasureTheory
namespace PaperII.FChart

theorem split_positive_level {κ ρ : Type} {P δ : ℝ} {T : Parameters 4}
    {r a : ℕ} {F : Charts T r a P δ} (A : Universal F (P^a))
    (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ) :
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

theorem adjoin_d (T : Parameters 4) (hU : 0 ≤ T.width)
    (r m a b v : ℕ) (hr : 1 ≤ r) (τ β : ℝ) :
    ∃ s : ℕ, ∀ {κ ρ : Type} {P Q δ : ℝ} {F : Charts T r a P δ} {A : Universal F (P^a)}
      (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
      (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ),
      2 ≤ P → P ≤ Q → Result T (jointAgenda 4) r m a b v 24 τ β P δ F A →
      ∀ (e : ℕ) (M : ENNReal), let V := chartPart A q ℓ g S sub j e
        coefficientMeasure 4 (V .Tz) ≤ M →
        coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
          ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(36:ℝ))) + M +
            coefficientMeasure 4 (V .A) + coefficientMeasure 4 (V .Ty) := by
  obtain ⟨s,ht⟩ := joint_d_tail T hU r m a b v hr τ β
  refine ⟨s,?_⟩
  intro κ ρ P Q δ F A q ℓ g S sub j hP hQ hres e M V hm
  have hd : coefficientMeasure 4 (V .D) ≤
      ENNReal.ofReal (Q^s * ((2:ℝ)^e)^(-(36:ℝ))) := by
    unfold V chartPart
    apply ht q ℓ g S _ j hP hQ hres _ e
    rintro Y _ ⟨_,z,hz,hx⟩
    exact ⟨z,by rw [hz]; rfl,hx⟩
  rw [split_positive_level A q ℓ g S sub j e]
  refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
  refine (measure_union_le _ _).trans (add_le_add_right ?_ _)
  exact (measure_union_le _ _).trans (add_le_add hd hm)

#print axioms split_positive_level
#print axioms adjoin_d
end PaperII.FChart
