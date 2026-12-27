import DActual
import DAssigned

/-! II790–870. The conditioning losses and the number of additional
nets are uniform across the nine comparisons. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open scoped Classical
namespace PaperII.DChart

theorem regular_d_from_rates (c₀ : ℕ) (hc : 1 ≤ c₀) :
    ∃ n₀ : ℕ, ∀ (A₀ : ℝ) (_ : 0 ≤ A₀)
    (_ : PublishedCylindricalInitialBandDecomposition)
    (_ : PublishedFiniteConnectedCover) (_ : PublishedRealSemialgebraicity)
    (m r a b v d₀ : ℕ) (τ β : ℝ) (_ : 0 ≤ τ) (Z : Agenda 4) (_ : (n₀:ℝ) ≤ β)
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
            AssignedRates K c₀ (m-1) A₀ P A q ℓ g S sub j n) →
        Incidence.Estimate (vol B) sub S p
          (price C u w p P Λ (d.val 0) (d.val 1) (middleLoss 4 ((1+η)*(p-1)))) := by
  obtain ⟨n₀,hcvr⟩ := left_to_sheets (c₀+2)
  refine ⟨n₀,?_⟩
  intro A₀ ha₀ hCAD hCell hQE m r a b v d₀ τ β hτ Z hβ hm hr ha p η hp hη hs
  obtain ⟨K,hk⟩ := uniform_stability
  obtain ⟨T,e₀,h⟩ := d_chart_moment hCAD hCell hQE m r a b v (9+3*c₀+c₀+c₀) d₀ τ β hτ Z
    hm hr ha p η hp hη hs
  refine ⟨K,T,max (max e₀ c₀) ⌈106*(A₀+2) + K⌉₊,?_⟩
  intro e he
  have hK : 106*(A₀+2) + K ≤ (e:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (max_le_iff.mp he).2)
  obtain ⟨he₀,hc₀⟩ := max_le_iff.mp (max_le_iff.mp he).1
  obtain ⟨C,u,w,hC,hmo⟩ := h e he₀
  refine ⟨C,u,w,hC,?_⟩
  intro L θ hL d N γ hγ X hX S sel P Λ hP hΛ hθ hθ1 hprep J ε ℓ c B
  obtain ⟨F,A,q,g,H,hres,hf,hpack,hbin⟩ :=
    hmo d N γ hγ X hX S sel P Λ hP hΛ hθ hθ1 hprep
  refine ⟨F,A,q,g,H,hres,hf,hpack,?_⟩
  intro i high sub hsub hrate
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2 0
  have hQ := budget_ge hP hd.1 hd.2.2
  apply hbin i sub hsub
  intro j n hn hl
  exact hcvr hk hP hQ (by linarith) hK (by positivity) hβ
    (assigned_cover hP hQ hc hc₀ (hrate j n hn hl))

#print axioms regular_d_from_rates
end PaperII.DChart
