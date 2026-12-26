import DLink0
import DLink1
import DLink2
import DLink3
import DLink4
import DModelMoment
import DFrames

/-! The seven complete minors at their literal Supplement rows.
The arity-specific estimates combine on a single regular allocation. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical
namespace PaperII.DChart

theorem table : Table := by
  intro c
  cases c
  · exact PaperI.IntegerRows.BL4.actual_abs_det
  · exact PaperI.IntegerRows.BQ3.actual_abs_det
  · exact PaperI.IntegerRows.BP4.actual_abs_det
  · exact PaperI.IntegerRows.BM5.actual_abs_det
  · exact PaperI.IntegerRows.BL5.actual_abs_det
  · exact PaperI.IntegerRows.BR4.actual_abs_det
  · exact PaperI.IntegerRows.BQ4.actual_abs_det

theorem uniform_stability : ∃ K : ℕ, Stable K := stable_of_table table

theorem regular_d_from_sampling (A₀ : ℝ) (ha₀ : 0 ≤ A₀)
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (m r a b v b₀ d₀ : ℕ) (τ β : ℝ) (hτ : 0 ≤ τ) (Z : Agenda 4)
    (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (p η : ℝ) (hp : (chi 4 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent 4) :
    ∃ K : ℕ, ∃ T : Parameters 4, ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ C : ℝ, ∃ u w : ℕ, 0 < C ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 4)) (sel : CoefficientSpace 4 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T Z r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        ∀ i : RQBins.Bin ε,
        let high := fun Y j => (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4
          (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4
        ∀ sub : CoefficientSpace 4 → ↥J → Prop,
          (∀ Y ∈ S, ∀ j, sub Y j → q j = i ∧ sel Y ⟨d,j.val⟩ ∧ high Y j) →
          (∀ j n, 0 < n → P^d₀ < (2:ℝ)^n →
            SamplingCover K T.grid b₀ e A₀ τ β P (budget P (d.val 0)) ((2:ℝ)^n)
              (rqPart A q ℓ g S sub j n)) →
        Incidence.Estimate (vol B) sub S p
          (price C u w p P Λ (d.val 0) (d.val 1) (middleLoss 4 ((1+η)*(p-1)))) :=
  model_moment table A₀ ha₀ hCAD hCell hQE m r a b v b₀ d₀ τ β hτ Z hm hr ha p η hp hη hs

theorem regular_d_from_frames (a₁ : ℕ) :
    ∃ n₀ : ℕ, ∀ (A₀ : ℝ) (_ : 0 ≤ A₀)
    (_ : PublishedCylindricalInitialBandDecomposition)
    (_ : PublishedFiniteConnectedCover) (_ : PublishedRealSemialgebraicity)
    (m r a b v b₀ d₀ : ℕ) (τ β : ℝ) (_ : 0 ≤ τ) (Z : Agenda 4) (_ : (n₀:ℝ) ≤ β)
    (_ : 1 ≤ m) (_ : 1 ≤ r) (_ : 1 ≤ a)
    (p η : ℝ) (_ : (chi 4 : ℝ)+3 < p) (_ : 0 < η)
    (_ : (1+η)*(p-1) < surfaceExponent 4),
    ∃ K : ℕ, ∃ T : Parameters 4, ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ C : ℝ, ∃ u w : ℕ, 0 < C ∧
      ∀ {L θ : ℝ} {hL : 0 < L} (d : CoarseShapeIndex L hL)
        (N : FineShapeIndex L 1 θ d.val → Finset ↥rotationGroup3)
        (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)
        (S : Set (CoefficientSpace 4)) (sel : CoefficientSpace 4 → CoarseAffineIndex L θ hL → Prop)
        (P Λ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < θ → θ ≤ 1 →
      Incidence.PreparedAt d N γ hγ X hX S sel P Λ →
      let J := fineAffineCatalogue L 1 θ d.val hL N γ hγ X hX
      let ε := RQBins.scaled (d.val 0) 2
      let ℓ := RQBins.bigScale (δ:=d.val 0) (l:=2)
      let c := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
      let B := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a))
        (q : ↥J → RQBins.Bin ε) (g : ↥J → Gp) (H : ↥J → Matrix (Fin 3) (Fin 3) ℝ),
        Result T Z r (m-1) a b v 24 τ β P ε F A ∧
        (∀ j, IncFrame.Data (ℓ (q j)) (c j) (B j) (g j) (H j)) ∧
        BinPacking q g Finset.univ Λ 24 ∧
        ∀ i : RQBins.Bin ε,
        let high := fun Y j => (P^a)⁻¹ ≤ augmentedOrbitSingularValues 4
          (augmentedPullback (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) 4
        ∀ sub : CoefficientSpace 4 → ↥J → Prop,
          (∀ Y ∈ S, ∀ j, sub Y j → q j = i ∧ sel Y ⟨d,j.val⟩ ∧ high Y j) →
          (∀ j n, 0 < n → P^d₀ < (2:ℝ)^n →
            FrameCover K T.grid b₀ e a₁ A₀ P (budget P (d.val 0)) ((2:ℝ)^n)
              (rqPart A q ℓ g S sub j n)) →
        Incidence.Estimate (vol B) sub S p
          (price C u w p P Λ (d.val 0) (d.val 1) (middleLoss 4 ((1+η)*(p-1)))) := by
  obtain ⟨n₀,hc⟩ := cover_of_frames a₁
  refine ⟨n₀,?_⟩
  intro A₀ ha₀ hCAD hCell hQE m r a b v b₀ d₀ τ β hτ Z hβ hm hr ha p η hp hη hs
  obtain ⟨K,T,e₀,h⟩ := regular_d_from_sampling A₀ ha₀ hCAD hCell hQE m r a b v b₀ d₀ τ β hτ Z
    hm hr ha p η hp hη hs
  refine ⟨K,T,e₀,?_⟩
  intro e he
  obtain ⟨C,u,w,hC,hmo⟩ := h e he
  refine ⟨C,u,w,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ1 hprep J ε ℓ c B
  obtain ⟨F,A,q,g,H,hres,hf,hpack,hbin⟩ :=
    hmo d N γ hγ X hX S sel P Λ hP hΛ hθ hθ1 hprep
  refine ⟨F,A,q,g,H,hres,hf,hpack,?_⟩
  intro i high sub hsub hcover
  exact hbin i sub hsub (fun j n hn hl => hc hP hβ (hcover j n hn hl))

#print axioms regular_d_from_frames
#print axioms table
#print axioms uniform_stability
#print axioms regular_d_from_sampling
end PaperII.DChart
