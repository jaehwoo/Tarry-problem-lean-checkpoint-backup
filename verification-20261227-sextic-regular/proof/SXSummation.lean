import SXVLp
import SXVFixedShape
import SXVBorel
import SXPieces

/-! II1300 and II1407. Incidence on the same regular assignment, with
the full length series and the physical annuli summed before choosing
the amplitude. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.CurveSection
open MeasureTheory
open scoped Classical ENNReal
namespace PaperII.SVChart

def RegularSummation (m r a b v : ℕ) (τ β p : ℝ) : Prop :=
    0 < (149-p)/(p-1) ∧ ∀ η : ℝ, 0 < η → η < (149-p)/(p-1) →
    FixedShape m r a b v τ β p ∧
    ∃ T : Parameters 6, ∃ l E s : ℕ, ∃ U V : ℝ,
      (∃ Z : ℝ, 0 < Z ∧ Nonempty (MainAssemblyDecember.Family 6 p U V Z)) ∧
      ∀ {Z : ℝ} (D : MainAssemblyDecember.Family 6 p U V Z), 0 ≤ Z →
        ∃ σ : ℝ, 0 < σ ∧ ∀ (K : Set PhysicalSpace) (hK : IsCompact K),
        ∃ C W B : ℝ, 2 ≤ C ∧ 0 < W ∧ 0 ≤ B ∧
        ∃ e : ∀ R hR, Rule D K hK R hR,
          (∀ R hR, PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR)) ∧
          (∀ R hR d j, MeasurableSet {Y | e R hR d Y j}) ∧
          Summed D K hK e σ ∧
          ∀ f : PhysicalSpace → ℂ, SmoothCompactAmplitude f → tsupport f ⊆ K →
          ∀ c : ℝ, 1 ≤ c →
            (∀ R hR, InLp D K hK R hR (e R hR) f c) ∧
            (∑' n : ℕ, annularSize D K hK _ (radius_ge_two n)
              (e _ (radius_ge_two n)) f c) < ⊤

theorem regular_summation (m r a b v : ℕ) (τ β : ℝ)
    (tail : AnchorEstimate m r a b v τ β)
    (p : ℝ) (hp : 129 < p) (hp' : p < 130) :
    RegularSummation m r a b v τ β p := by
  obtain ⟨hpos,hq⟩ := sextic_interval hp hp'
  refine ⟨hpos,?_⟩
  intro η hη hη'
  refine ⟨fixed_shape m r a b v τ β tail p η hp hη
    (hq η hη hη'),?_⟩
  obtain ⟨T,l,E,s,U,V,⟨Z₀,hZ₀,D₀,_⟩,h⟩ :=
    regular_physical_sum m r a b v τ β tail p η hp hη (hq η hη hη')
  refine ⟨T,l,E,s,U,V,⟨Z₀,hZ₀,⟨D₀⟩⟩,?_⟩
  intro Z D hZ
  obtain ⟨σ,hσ,hh⟩ := h D hZ
  refine ⟨σ,hσ,?_⟩
  intro K hK
  obtain ⟨C,W,B,hC,hW,hB,e,he,hsum⟩ := hh K hK
  have hm' := fun R hR => allocation_measurable (he R hR)
  exact ⟨C,W,B,hC,hW,hB,e,he,hm',hsum,
    hsum.memLp e (fun _ _ _ _ _ h' => h') hm'⟩

#print axioms regular_summation
end PaperII.SVChart

