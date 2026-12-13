import PaperILean.CommonNullOriginalCapFamily

/-! The strict-short proof's format and multiplicity are uniform over
all indexed band families, including when their number changes with the cut. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory Matrix MvPolynomial
open scoped Matrix.L2OpNorm
open PaperI.BoundedCharacteristic PaperI.CorridorBands
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem uniform_short_branch_of_original_band_family
    (hQQE : PublishedQuantitativeRealQE) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    {α ι : Type} [Fintype α] [DecidableEq ι]
    {A E : ModerateCorridor.SideGraph α} (hE : RD E)
    (d v : (α → ℝ) → Plane → ℝ)
    (hD : RD (selectedFunctionGraph (capOrderedCell E) (fun x => fun _ : Unit =>
      d (x ∘ Sum.inl) (ShortProjectionCaps.planarPoint (x ∘ Sum.inr)))))
    (s D K : ℕ)
    (B : Finset (MvPolynomial (α ⊕ Fin 4) ℝ)) (hB : B.card≤s)
    (hBD : ∀ q∈B,q.totalDegree≤D)
    (hBgraph : PolynomialSignDetermined B (ShortProjectionCaps.jointFieldGraph (capOrderedCell E) d v)) :
    ∃ sOut DOut N : ℕ, ∀ {G : ModerateCorridor.SideGraph α}, RD G →
      ∀ {P m τ M δ Λ ws c CP T U : ℝ} {C Cf H k : ℕ},
      2≤P → 1≤m → 0<τ → τ≤m → (P^K)⁻¹*m≤τ → τ+6*m+1<M → 0≤δ →
      (P^C*δ)*(2*m)≤Real.log 2 → (P^C*δ)*m^3≤1/16 →
      (∀ p,IsOpen (CorridorBands.planeFiber E p)) →
      (∀ p q,q∈CorridorBands.planeFiber E p → ContDiffAt ℝ 1 (d p) q) →
      (∀ p,∃ R,∀ q∈CorridorBands.planeFiber E p,|q.1|≤R ∧ |q.2|≤R) →
      (∀ p,CertificateCellShape (CorridorBands.planeFiber G p) (CorridorBands.planeFiber E p) (d p) ws c CP τ T U) →
      (∀ p,CorridorBands.planeFiber G p⊆CorridorBands.planeFiber A p) →
      ∀ (frame : (α → ℝ) → Plane → Fin 6 → ℝ) (keep : (α → ℝ) → Plane → Prop),
      (∀ p q,q∈CorridorBands.planeFiber E p → keep p q) →
      (∀ p q,q∈CorridorBands.planeFiber A p → ShortProjectionCaps.CertifiedBox P δ M C Cf
        (CorridorBands.planeFiber E p) (d p) (v p) (frame p) q) →
      ∀ (original : Finset ι) (piece : (α → ℝ) → Finset ι) (rep : (α → ℝ) → ι → Plane)
        (fixed : ι → Fin 6 → ℝ) (r : (α → ℝ) → ι → ShortProjectionCaps.AffineMatrix),
      (∀ p,piece p⊆original) → (∀ i,MeasurableSet {p | i∈piece p}) →
      (∀ p i,i∈piece p → rep p i∈CorridorBands.planeFiber G p) →
      (∀ p i,i∈piece p → IsUnit (originalAffineHomogeneousMatrix (fixed i)).det ∧ IsUnit (r p i).det) →
      (∀ p i,i∈piece p → ‖r p i‖≤P^H ∧ ‖(r p i)⁻¹‖≤P^H) →
      (∀ p i,i∈piece p → originalAffineHomogeneousMatrix (frame p (rep p i)) =
        originalAffineHomogeneousMatrix (fixed i)*r p i) →
      ShortProjectionCaps.OriginalPacking original (originalAffineHomogeneousMatrix ∘ fixed) Λ k →
      let J := actualShortFamily G τ
      ∃ flow : projectionDomain J → Plane → ℝ → ℝ,
        (∀ p : projectionDomain J,ShortProjectionCaps.PhaseCap P m τ Λ K k Cf H sOut DOut N
          (CorridorBands.planeFiber E p.val) (CorridorBands.planeFiber G p.val)
          (d p.val) (v p.val) (keep p.val) (flow p) (piece p.val) (rep p.val)) ∧
        ∃ tag : (α → ℝ) → ℝ × ℝ × ℝ × ℝ × ℝ,
          Measurable tag ∧ ∀ p : projectionDomain J,
            tag p.val=ShortProjectionCaps.capTag m (CorridorBands.planeFiber G p.val) (flow p) := by
  obtain ⟨sOut,DOut,N,hCaps⟩ := ShortProjectionCaps.short_projection_caps hQQE hCell hHardt hQE s D K
  refine ⟨sOut,DOut,N,?_⟩
  intro G hG P m τ M δ Λ ws c CP T U C Cf H k hP hm hτ hτm hWidth hM hδ hs hs₃ hOpen hReg hBound hShape hSub
    frame keep hKeep hBox original piece rep fixed r hPiece hMeas hRep hInv hR hNorm hPack
  dsimp only
  let J := actualShortFamily G τ
  let O := capOrderedCell E
  have hJR : RD J := actualShortFamily_definable hG τ
  have hJF : HasPolynomialSignDescription J := hQE.finite_sign_description _ hJR
  have hOF : HasPolynomialSignDescription O := hQE.finite_sign_description _ (capOrderedCell_definable hE)
  have hO (p : α → ℝ) : ShortProjectionCaps.planeFiber O p=CorridorBands.planeFiber E p :=
    capOrderedCell_fiber E p
  have hJ (p : projectionDomain J) := original_short_family_scope hShape hSub p
  have hWhere (p : projectionDomain J) (i : ι) (hi : i∈piece p.val) :
      rep p.val i∈ShortProjectionCaps.planeFiber J p.val := (hJ p).1.symm ▸ hRep p.val i hi
  have hOpen' (p : α → ℝ) : IsOpen (ShortProjectionCaps.planeFiber O p) := (hO p).symm ▸ hOpen p
  have hReg' (p : α → ℝ) (q : Plane) (hq : q∈ShortProjectionCaps.planeFiber O p) :
      ContDiffAt ℝ 1 (d p) q := hReg p q (hO p ▸ hq)
  have hBound' (p : projectionDomain J) : ∃ R,∀ q∈ShortProjectionCaps.planeFiber O p.val,|q.1|≤R ∧ |q.2|≤R :=
    (hO p.val).symm ▸ hBound p.val
  have hKeep' (p : α → ℝ) (q : Plane) (hq : q∈ShortProjectionCaps.planeFiber O p) : keep p q :=
    hKeep p q (hO p ▸ hq)
  have hBox' (p : projectionDomain J) (q : Plane) (hq : q∈CorridorBands.planeFiber A p.val) :
      ShortProjectionCaps.CertifiedBox P δ M C Cf (ShortProjectionCaps.planeFiber O p.val) (d p.val) (v p.val) (frame p.val) q :=
    (hO p.val).symm ▸ hBox p.val q hq
  have cap := hCaps hP hm hτ hτm hWidth hM hδ hs hs₃ O J hOF hJF d v hD hOpen' hReg'
    (CorridorBands.planeFiber A) frame keep hKeep' hBound' hBox'
    (fun p => (hJ p).2.1) (fun p => (hJ p).2.2.1) (fun p => (hJ p).2.2.2)
    (fun p => ShortProjectionCaps.specialize_actual_field_graph B hB hBD hBgraph p.val)
    (fun p => piece p.val) (fun p => rep p.val) (originalAffineHomogeneousMatrix ∘ fixed)
    (fun p => r p.val) (fun i => measurable_subtype_coe (hMeas i)) hWhere
    (fun p i hi => hInv p.val i hi) (fun p i hi => hR p.val i hi) (fun p i hi => hNorm p.val i hi)
    (fun p => restrict_original_packing (hPiece p.val) hPack)
  obtain ⟨F,hF,tag,hTag,hExact⟩ := extend_actual_cap_tag hQE hJR cap
  refine ⟨F,?_,tag,hTag,?_⟩
  · intro p
    have h := hF p
    rwa [hO p.val,(hJ p).1] at h
  · intro p
    rw [hExact p,(hJ p).1]

end

end PaperI.CommonNullAssignment
