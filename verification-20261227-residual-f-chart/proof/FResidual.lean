import FAssignment
import FGeometry

/-! II875–879. Exact decomposition of the original RQ event on a
specified dyadic level and a direct estimate at short lengths. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.DChart (rqPart mixedAgenda)
open RegularIntervalPreparation PaperI.FollowLabel
open scoped Classical
namespace PaperII.FChart
variable {κ ρ : Type} {P δ τ β : ℝ} {T : Parameters 4} {r m a b v : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

def chartPart (A : Universal F (P^a)) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop)
    (j : κ) (e : ℕ) (w : RegularClockComponent) : Set (CoefficientSpace 4) :=
  rqPart A q ℓ g S (fun Y i => sub Y i ∧ ∃ z : Five 4, z.1 = w ∧
    input (FollowLabel.diagonalState (ℓ (q i)) Y) (g i) ∈ A.E (.inr z)) j e

theorem split_event (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e : ℕ)
    (hres : Result T (mixedAgenda 4) r m a b v 24 τ β P δ F A)
    (hd : ∀ Y ∈ S, sub Y j → envelope ((P^a)⁻¹) (P^T.rank) ((P^b)⁻¹)
      (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j))) :
    let V := chartPart A q ℓ g S sub j e
    rqPart A q ℓ g S sub j e = V .Tz ∪ V .A ∪ V .Ty := by
  intro V
  have hs (w) : V w ⊆ rqPart A q ℓ g S sub j e := by
    rintro _ ⟨Y,⟨hy,⟨hsub,_⟩,hph⟩,rfl⟩
    exact ⟨Y,⟨hy,hsub,hph⟩,rfl⟩
  refine Set.Subset.antisymm ?_ (Set.union_subset (Set.union_subset (hs _) (hs _)) (hs _))
  rintro _ ⟨Y,⟨hy,hsub,hph⟩,rfl⟩
  let x := input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)
  have hh : secondary (P^T.rank) ((P^b)⁻¹) (current x) := by
    simpa only [x,input,current,state,LinearEquiv.symm_apply_apply] using (hd Y hy hsub).2
  have hkeep := hph
  obtain ⟨⟨i,t,l⟩,⟨_,hx⟩,hl⟩ := hph
  have he := A.valid_mode t l x hx
  have hr := (secondary_assigned hres x t he).mp hh
  cases t with
  | inl f => exact False.elim hr
  | inr z =>
    have hw (w) (hz : z.1 = w) :
        FollowLabel.representative (ℓ (q j)) (g j) Y ∈ V w :=
      ⟨Y,⟨hy,⟨hsub,z,hz,he⟩,hkeep⟩,rfl⟩
    rcases hr with hz|hz|hz
    · exact Or.inl (Or.inl (hw _ hz))
    · exact Or.inl (Or.inr (hw _ hz))
    · exact Or.inr (hw _ hz)

theorem short_event (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 4)) (sub : CoefficientSpace 4 → κ → Prop) (j : κ) (e d : ℕ)
    (hP : 2 ≤ P) (hh : (2:ℝ)^e ≤ P^d) :
    coefficientMeasure 4 (rqPart A q ℓ g S sub j e) ≤
      ENNReal.ofReal (P^((a+1)*dimension 4 + d*36) * ((2:ℝ)^e)^(-(36:ℝ))) := by
  have hsub : rqPart A q ℓ g S sub j e ⊆ Fixed A (ℓ (q j)) (g j) (some e) := by
    rintro _ ⟨Y,hY,rfl⟩
    have hm := hY.2.2
    rw [FollowLabel.phase_eq] at hm
    exact hm
  refine (MeasureTheory.measure_mono hsub).trans
    ((fixed A _ _ _).2.2.trans ((SharpUnion.bounded hP A (g j) _).trans ?_))
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg (by positivity),show (36:ℝ) = ((36:ℕ):ℝ) by norm_num,
    Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),pow_add,pow_mul P d]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) (by positivity)

#print axioms split_event
#print axioms short_event
end PaperII.FChart
