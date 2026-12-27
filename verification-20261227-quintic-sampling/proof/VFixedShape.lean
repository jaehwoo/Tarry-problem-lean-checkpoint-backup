import VAllBins
import VIncidencePrice

/-! II1092–1101 and II1154. At each prepared shape the same
assignment supplies the fixed-anchor bound and the integral for
every prescribed nonnegative sequence. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection MeasureTheory
open PaperII.Quartic (budget)
open scoped Classical ENNReal
namespace PaperII.VChart

def FixedShape (m r a b v : ℕ) (τ β p : ℝ) : Prop :=
    ∃ T : Parameters 5, ∃ C : ℝ, ∃ u w l E s : ℕ, 0 < C ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 5)) (sel : CoefficientSpace 5 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ e : CoefficientSpace 5 → ↥J → Prop,
        Realizes T m r a b v l E s τ β d N γ hγ X hX S sel P Λ e ∧
        ∀ sub : CoefficientSpace 5 → ↥J → Prop, (∀ Y ∈ S, ∀ j, sub Y j → e Y j) →
          ∀ b : ↥J → ℝ, (∀ j, 0 ≤ b j) →
          (∫⁻ Y in S, (ENNReal.ofReal (∑ j, if sub Y j then b j * |(B j).det| else 0))^p
            ∂coefficientMeasure 5) ≤
          ENNReal.ofReal (C*P^u*Λ^(p-1)*(1+Real.log (d.val 0)⁻¹)^w *
            ∑ j, b j^p * |(B j).det|^(p-70))

theorem fixed_shape (tail : AnchorEstimate)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v : ℕ) (τ β : ℝ)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : 73 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 89) :
    FixedShape m r a b v τ β p := by
  have hp' : (chi 5 : ℝ)+3 < p := by norm_num [show chi 5 = 70 by decide]; exact hp
  obtain ⟨T,C,u,w,l,E,s,hC,H⟩ := all_bins tail hCAD hCell hQE m r a b v τ β hm hr ha p η hp' hη hq
  refine ⟨T,C,u+w,w,l,E,s,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep J B
  obtain ⟨e,hreal,_,hdom⟩ := H d N γ hγ X hX S sel P Λ hP hΛ hθ hθ' hprep
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2 0
  refine ⟨e,hreal,?_⟩
  intro sub hsub
  exact printed_bound (B:=B) (d₂:=d.val 1) (u:=u) (w:=w) hC.le hP hΛ hd.1 hd.2.2 (hdom sub hsub)

#print axioms fixed_shape
end PaperII.VChart
