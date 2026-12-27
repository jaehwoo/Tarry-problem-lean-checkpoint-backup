import PivotSum

/-! II785–801. At every radius the measurable mask is exactly the
intersection of the source selection and the stated pivot inequality,
with full-rank priority preserved inside the preparation. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.CurveSection
open scoped Classical ENNReal
namespace PaperII.DChart.Pivot

theorem pivot_physical
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : 38 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 38) :
    ∃ T : Parameters 4, ∃ l E s : ℕ, ∃ U V : ℝ,
      (∃ Z : ℝ, 0 < Z ∧ ∃ D : MainAssemblyDecember.Family 4 p U V Z,
        physicalIncidence D (middleLoss 4 ((1+η)*(p-1))) → SmoothUniformBound 4 p) ∧
      ∀ {Z : ℝ} (D : MainAssemblyDecember.Family 4 p U V Z), 0 ≤ Z →
        ∃ σ : ℝ, 0 < σ ∧ ∀ (K : Set PhysicalSpace) (hK : IsCompact K),
        ∃ C W B : ℝ, 2 ≤ C ∧ 0 < W ∧ 0 ≤ B ∧
        ∃ e : ∀ R hR, Rule D K hK R hR,
          (∀ R hR, PivotAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR)) ∧
          Summed D K hK e σ := by
  have hp' : (chi 4 : ℝ)+3 < p := by norm_num [show chi 4 = 35 by decide]; exact hp
  have hq' : (1+η)*(p-1) < surfaceExponent 4 := hq
  obtain ⟨T,l,E,s,U,V,h⟩ :=
    pivot_allocation hCAD hCell hQE m r a b v τ β hm hr ha p η hp' hη hq'
  obtain ⟨Z₀,hZ₀,hsrc⟩ := physical_reduction
  refine ⟨T,l,E,s,U,V,⟨Z₀,hZ₀,hsrc 4 le_rfl p η hp' hη hq' U V⟩,?_⟩
  intro Z D hZ
  obtain ⟨σ,hσ,hd⟩ := pivot_dyadic (T:=T) (m:=m) (r:=r) (a:=a) (b:=b) (v:=v)
    (l:=l) (E:=E) (s:=s) (τ:=τ) (β:=β) D hp hη hq hZ
  refine ⟨σ,hσ,?_⟩
  intro K hK
  obtain ⟨C,W,B,hC,hW,hB,halloc⟩ := h D K hK
  choose e he using halloc
  exact ⟨C,W,B,hC,hW,hB,e,he,hd K hK hB e he⟩

#print axioms pivot_physical

open MeasureTheory

theorem pivot_summation
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p : ℝ) (hp : 38 < p) (hp' : p < 39) :
    0 < (39-p)/(p-1) ∧ ∀ η : ℝ, 0 < η → η < (39-p)/(p-1) →
    ∃ T : Parameters 4, ∃ l E s : ℕ, ∃ U V : ℝ,
      (∃ Z : ℝ, 0 < Z ∧ Nonempty (MainAssemblyDecember.Family 4 p U V Z)) ∧
      ∀ {Z : ℝ} (D : MainAssemblyDecember.Family 4 p U V Z), 0 ≤ Z →
        ∃ σ : ℝ, 0 < σ ∧ ∀ (K : Set PhysicalSpace) (hK : IsCompact K),
        ∃ C W B : ℝ, 2 ≤ C ∧ 0 < W ∧ 0 ≤ B ∧
        ∃ e : ∀ R hR, Rule D K hK R hR,
          (∀ R hR, PivotAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR)) ∧
          (∀ R hR d j, MeasurableSet {Y | e R hR d Y j}) ∧
          Summed D K hK e σ ∧
          ∀ f : PhysicalSpace → ℂ, SmoothCompactAmplitude f → tsupport f ⊆ K →
          ∀ c : ℝ, 1 ≤ c →
            (∀ R hR, InLp D K hK R hR (e R hR) f c) ∧
            (∑' n : ℕ, annularSize D K hK _ (radius_ge_two n)
              (e _ (radius_ge_two n)) f c) < ⊤ := by
  obtain ⟨hpos,hq⟩ := quartic_interval hp hp'
  refine ⟨hpos,?_⟩
  intro η hη hη'
  obtain ⟨T,l,E,s,U,V,⟨Z₀,hZ₀,D₀,_⟩,h⟩ :=
    pivot_physical hCAD hCell hQE m r a b v τ β hm hr ha p η hp hη (hq η hη hη').1
  refine ⟨T,l,E,s,U,V,⟨Z₀,hZ₀,⟨D₀⟩⟩,?_⟩
  intro Z D hZ
  obtain ⟨σ,hσ,hh⟩ := h D hZ
  refine ⟨σ,hσ,?_⟩
  intro K hK
  obtain ⟨C,W,B,hC,hW,hB,e,he,hsum⟩ := hh K hK
  have hm' := fun R hR => pivot_measurable (he R hR)
  exact ⟨C,W,B,hC,hW,hB,e,he,hm',hsum,
    hsum.memLp e (fun _ _ _ _ _ h' => h') hm'⟩

#print axioms pivot_summation
end PaperII.DChart.Pivot
