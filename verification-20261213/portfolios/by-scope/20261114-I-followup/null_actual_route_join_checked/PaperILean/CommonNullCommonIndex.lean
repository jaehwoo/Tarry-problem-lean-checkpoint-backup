import PaperILean.CommonNullPhaseCases

/-! The first-eligible partition and cap tags use the same original
indices and the same selected branch throughout the coefficient family. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory Matrix
open scoped Matrix.L2OpNorm
open PaperI.BoundedCharacteristic PaperI.CorridorBands
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem restrict_original_packing {ι : Type} [DecidableEq ι]
    {labels piece : Finset ι} {orig : ι → ShortProjectionCaps.AffineMatrix} {Λ : ℝ} {k : ℕ}
    (hp : piece⊆labels) (h : ShortProjectionCaps.OriginalPacking labels orig Λ k) :
    ShortProjectionCaps.OriginalPacking piece orig Λ k := by
  classical
  refine ⟨h.nonnegative,?_⟩
  intro i hi R hR
  apply le_trans _ (h.count i (hp hi) R hR)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hp)

def restrict_model_neighborhoods {ι : Type} [DecidableEq ι]
    {labels piece : Finset ι} {rep : ι → Plane} {orig : ι → ShortProjectionCaps.AffineMatrix}
    {E : Set Plane} {d : Plane → ℝ} {P : ℝ} {r a f : ℕ}
    (hp : piece⊆labels) (h : BandModelNeighborhoods labels rep orig E d P r a f) :
    BandModelNeighborhoods piece rep orig E d P r a f where
  radius := h.radius
  area := h.area
  frameBound := h.frameBound
  box := h.box
  radius_pos := h.radius_pos
  area_pos := h.area_pos
  radius_inv := h.radius_inv
  area_inv := h.area_inv
  frame_lb := h.frame_lb
  frame_ub := h.frame_ub
  box_inside i hi := h.box_inside i (hp hi)
  box_measurable i hi := h.box_measurable i (hp hi)
  area_lower i hi := h.area_lower i (hp hi)
  area_upper i hi := h.area_upper i (hp hi)
  relative i hi j hj := h.relative i (hp hi) j (hp hj)

private theorem core_closure_in_outer {A E : Set Plane} {d : Plane → ℝ}
    (buf : ∀ p∈closure A,HasACBuffer E d p 1) : closure A⊆E := by
  intro p hp
  by_contra h
  have hpath : ACPath (fun _ => p) 0 := by
    refine ⟨fun _ => 0,intervalIntegrable_const,fun _ => le_rfl,?_⟩
    simp
  have h := buf p hp 0 (fun _ => p) ⟨le_rfl,rfl,hpath,by simp,h⟩
  simp [acLength] at h

/-- This is the actual common index choice of I1202, with the original
pre-cut slot attached to each element. -/
theorem original_common_band_indices
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    {α ι : Type} [Fintype α] [DecidableEq ι]
    (A E : ModerateCorridor.SideGraph α) (hA : HasPolynomialSignDescription A)
    (d : (α → ℝ) → Plane → ℝ) (hD : HasPolynomialSignDescription (fieldGraph d))
    (C₀ cutPower : ℝ) (hC₀ : 0≤C₀) (ratePow : ℕ) :
    ∃ V : ℕ, ∃ k : ℕ, ∀ {P τ c CP T : ℝ},
      2≤P → 1≤τ → 0<c → c≤1/4 → 2≤CP → 2≤T → c⁻¹+CP≤P^cutPower →
      ∀ (labels : Finset ι) (rep : (α → ℝ) → ι → Plane),
      (∀ i,Measurable (fun p => rep p i)) →
      (∀ p i,i∈labels → rep p i∈CorridorBands.planeFiber A p) →
      (∀ p q,q∈CorridorBands.planeFiber A p → |q.1|+|q.2|+|d p q|≤T) →
      (∀ p,∀ q∈closure (CorridorBands.planeFiber A p),HasACBuffer (CorridorBands.planeFiber E p) (d p) q 1) →
      (∀ p,ContinuousOn (d p) (CorridorBands.planeFiber E p)) →
      (∀ p q,q∈CorridorBands.planeFiber A p → ∃ u : ℝ,
        HasDerivAt (fun y => d p (y,q.2)) u q.1 ∧ |u|≤P^ratePow) →
      ∃ B : CertificateBandTemplate (α ⊕ Unit), Nonempty (BandedSlotProvenance (scaleBoxFamily A) B V) ∧
        (B.count : ℝ)≤P^k*(1+Real.log T)^k ∧
        (∀ p,CertificateBandCertification B (Sum.elim p (fun _ => T))
          (CorridorBands.planeFiber A p) (CorridorBands.planeFiber E p) (d p) (widthCutoff P τ C₀) c CP τ T (P^ratePow)) ∧
        ∃ piece : (α → ℝ) → Fin B.count → Finset ι,
          (∀ p i,i∈labels ↔ ∃! j,i∈piece p j) ∧
          (∀ i j,MeasurableSet {p | i∈piece p j}) ∧
          (∀ p j,piece p j⊆labels) ∧
          (∀ p j i,i∈piece p j → rep p i∈CorridorBands.planeFiber (actualBandFamily B T j) p) ∧
          (∀ p j, piece p j = @Finset.filter ι
            (fun i => FirstEligible Fin.val (fun (q : α → ℝ) i j =>
              rep q i∈CorridorBands.planeFiber (actualBandFamily B T j) q) p i j) (Classical.decPred _) labels) ∧
          ∀ p (scale : Fin B.count → NullScale) (η : ℝ),0<η →
            (∑ j ∈ Finset.univ.filter (fun j => (piece p j).Nonempty), (scale j).S ^ (-η))≤P^k*(1+Real.log T)^k := by
  obtain ⟨V,C,_,hBand⟩ := scale_box_certificate_slot_provenance hCell hHardt hQE hNash A hA d hD C₀ cutPower hC₀
  obtain ⟨k,hk⟩ := uniform_constant_le_power C
  refine ⟨V,k+2,?_⟩
  intro P τ c CP T hP hτ hc hc₁ hCP hT hCPpow labels rep hRep hMem hBound hBuf hCont hDeriv
  classical
  have hP₁ : 1≤P := by linarith
  obtain ⟨B,hProv,hBc,hBand'⟩ := hBand P τ c CP T hP₁ hτ hc hc₁ hCP hT hCPpow
  let cut (p : α → ℝ) : (α ⊕ Unit) → ℝ := Sum.elim p (fun _ => T)
  have hA' (p : α → ℝ) := core_closure_in_outer (hBuf p)
  have hCert (p : α → ℝ) := hBand' p (P^ratePow) (CorridorBands.planeFiber E p) (by positivity)
    (fun q hq => ⟨by linarith [hBound p q hq,abs_nonneg q.2,abs_nonneg (d p q)],
      by linarith [hBound p q hq,abs_nonneg q.1,abs_nonneg (d p q)]⟩) (hA' p) (hCont p)
    (by
      have h : MapsTo (d p) (CorridorBands.planeFiber A p) (Icc (-T) T) := fun q hq =>
        abs_le.mp (by linarith [hBound p q hq,abs_nonneg q.1,abs_nonneg q.2])
      have hh := h.closure_of_continuousOn ((hCont p).mono (hA' p))
      rw [isClosed_Icc.closure_eq] at hh
      exact fun q hq => abs_le.mpr (hh hq))
    (hDeriv p)
  have hBcount : (B.count : ℝ)≤P^(k+2)*(1+Real.log T)^(k+2) := by
    let x := 1+Real.log T
    have hx : 1≤x := by dsimp [x]; linarith [Real.log_nonneg (show (1:ℝ)≤T by linarith)]
    calc
      _ ≤ C*(P*x)^2 := hBc
      _ ≤ P^k*(P*x)^2 := mul_le_mul_of_nonneg_right (hk _ hP) (sq_nonneg _)
      _ = P^(k+2)*x^2 := by rw [pow_add,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (by positivity)
  let rep' (p : (α ⊕ Unit) → ℝ) := rep (p ∘ Sum.inl)
  have hRep' (i : ι) : Measurable (fun p => rep' p i) :=
    (hRep i).comp (measurable_pi_lambda _ fun a => measurable_pi_apply (Sum.inl a))
  have hCut : Measurable cut := by
    apply measurable_pi_lambda
    rintro (z | z)
    · exact measurable_pi_apply z
    · exact measurable_const
  let piece (p : α → ℝ) (j : Fin B.count) :=
    originalPieces B.toJointBandTemplate labels rep' (fun _ _ _ => True) (cut p) j
  refine ⟨B,hProv,hBcount,hCert,piece,?_,?_,?_,?_,?_,?_⟩
  · intro p i
    apply originalPieces_membership
    intro s hs
    obtain ⟨l,hl,_⟩ := ((hCert p).exact (rep p s)).mp (hMem p s hs)
    exact ⟨l,trivial,hl⟩
  · intro i j
    exact hCut (originalPieces_borel B.toJointBandTemplate labels rep' (fun _ _ _ => True) hRep'
      (fun _ _ => by simp) i j)
  · exact fun _ _ => Finset.filter_subset _ _
  · intro p j i hi
    rw [actualBandFamily_fiber]
    exact (Finset.mem_filter.mp hi).2.1.2
  · intro p j
    ext i
    simp only [piece,originalPieces,Finset.mem_filter,FirstEligible,true_and,rep',cut,Sum.elim_comp_inl,
      actualBandFamily_fiber]
  · intro p scale η hη
    exact (activePieces_weight B.toJointBandTemplate labels rep' (fun _ _ _ => True) (cut p) scale hη).trans hBcount

end

end PaperI.CommonNullAssignment
