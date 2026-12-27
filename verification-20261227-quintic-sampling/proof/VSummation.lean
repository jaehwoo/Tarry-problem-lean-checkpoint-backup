import VLp
import VAllocatedMoment
import VBorel

/-! II1092–1104 and II1154. This is the physical-family summation for the branch
selected by the common regular assignment. All constants are fixed before
the amplitudes. The smooth estimate for the entire quintic phase would
also require the rest of the physical incidence bound. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.CurveSection
open MeasureTheory
open scoped Classical ENNReal
namespace PaperII.VChart

theorem regular_d_summation
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p : ℝ) (hp : 73 < p) (hp' : p < 74) :
    0 < (90-p)/(p-1) ∧ ∀ η : ℝ, 0 < η → η < (90-p)/(p-1) →
    FixedShape m r a b v τ β p ∧
    ∃ T : Parameters 5, ∃ l E s : ℕ, ∃ U V : ℝ,
      (∃ Z : ℝ, 0 < Z ∧ Nonempty (MainAssemblyDecember.Family 5 p U V Z)) ∧
      ∀ {Z : ℝ} (D : MainAssemblyDecember.Family 5 p U V Z), 0 ≤ Z →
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
              (e _ (radius_ge_two n)) f c) < ⊤ := by
  obtain ⟨hpos,hq⟩ := quintic_interval hp hp'
  refine ⟨hpos,?_⟩
  intro η hη hη'
  refine ⟨regular_d_allocated_moment hCAD hCell hQE m r a b v τ β hm hr ha p η hp hη
    (hq η hη hη'),?_⟩
  obtain ⟨T,l,E,s,U,V,⟨Z₀,hZ₀,D₀,_⟩,h⟩ :=
    regular_d_physical_sum actual_estimate hCAD hCell hQE m r a b v τ β hm hr ha p η hp hη (hq η hη hη')
  refine ⟨T,l,E,s,U,V,⟨Z₀,hZ₀,⟨D₀⟩⟩,?_⟩
  intro Z D hZ
  obtain ⟨σ,hσ,hh⟩ := h D hZ
  refine ⟨σ,hσ,?_⟩
  intro K hK
  obtain ⟨C,W,B,hC,hW,hB,e,he,hsum⟩ := hh K hK
  have hm' := fun R hR => allocation_measurable (he R hR)
  exact ⟨C,W,B,hC,hW,hB,e,he,hm',hsum,
    hsum.memLp e (fun _ _ _ _ _ h' => h') hm'⟩

#print axioms regular_d_summation
end PaperII.VChart
