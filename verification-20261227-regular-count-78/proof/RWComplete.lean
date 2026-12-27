import RWYCentral
import RWVAnchor
import RWSummation
import RWVNormalize
import RWMarginCore
import RWScale
import RWTVariants

/-! II1451 and II1560–1562. Apply both determinant tables in the same
ten-expression preparation. The D tail uses the subfamily on that
preparation, with no second selection of frames. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.WYChart.Swap
open scoped Classical
namespace PaperII.WVChart

theorem simultaneous (hd : Table) (ht : PaperII.WRChart.CorrectTable)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ v₀ : ℕ, ∀ v ≥ v₀, AnchorEstimate m r a b v τ β := by
  have hcat := ordinary_catalogue hd ht (fun _ _ _ _ _ => ∅) hCAD hCell hQE m r a τ β hm hr ha
    (fun T b v e => central_long ht hQE T r a b v e hr ha)
  obtain ⟨b₀,hb⟩ := hcat
  refine ⟨b₀,?_⟩
  intro b h
  obtain ⟨v₀,hv⟩ := hb b h
  refine ⟨v₀,?_⟩
  intro v h'
  obtain ⟨T,c,E,s,_,_,_,_,hw,_,_,_,_,_,_,_,hres⟩ := hv v h'
  obtain ⟨t,htail⟩ := Reuse.joint_d_tail hd T hw.le r (m-1) a b v hr τ β
  refine ⟨T,c,E,s,t,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hsel J ε ℓ c₁ B
  obtain ⟨F,A,q,g,H,hR,hcnt,hdata,hpack,hvol,hcut,hcov⟩ :=
    hres d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hsel
  refine ⟨F,A,q,g,H,hR,hdata,hpack,hcnt,fun Y i j hi => (hcut Y i j hi).2,hcov,?_,?_⟩
  · intro sub j e
    have he := hvol sub j e
    dsimp only at he
    rw [MeasureTheory.measure_empty,add_zero] at he
    exact he
  · intro sub j hs e
    obtain ⟨_,_,hwid⟩ := coarseDyadicShapes_admissible L hL d.val d.property
    exact htail q ℓ g S sub j hP (budget_ge hP (hwid 0).1 (hwid 0).2.2) hR hs e

#print axioms simultaneous
end PaperII.WVChart
end

/-! Paper II, regular degree-eight count (II1425–1562).
Both tail bounds use one prepared catalogue. The three published
inputs are explicit hypotheses of the theorem. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
namespace PaperII.WVChart

theorem regular_count_8
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a : ℕ) (τ β : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ v₀ : ℕ, ∀ v ≥ v₀,
      PreparedRegular m r a b v τ β ∧
      ∀ p : ℝ, 333 < p → p < 334 → RegularSummation m r a b v τ β p := by
  obtain ⟨b₀,hb⟩ := simultaneous exact_table PaperII.WRChart.exact_table
    hCAD hCell hQE m r a τ β hm hr ha
  refine ⟨b₀,?_⟩
  intro b h
  obtain ⟨v₀,hv⟩ := hb b h
  refine ⟨v₀,?_⟩
  intro v h'
  have ht := hv v h'
  exact ⟨prepared_regular ht,fun p hp hp' => regular_summation m r a b v τ β ht p hp hp'⟩

#print axioms regular_count_8
end PaperII.WVChart
end
