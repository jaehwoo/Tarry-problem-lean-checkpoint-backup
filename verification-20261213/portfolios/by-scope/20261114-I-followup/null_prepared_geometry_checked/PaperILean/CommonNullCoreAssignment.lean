import PaperILean.CommonNullPreparedImage
import PaperILean.CommonNullSlotProvenance

/-! Derive the exact first-eligible original-index partition of the
supplied buffered null core and the source count and inverse-area budget. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps

noncomputable section

private theorem phase_closure_subset {A E : Set Plane} {d : Plane → ℝ}
    (hbuf : ∀ q∈closure A,HasACBuffer E d q 1) : closure A⊆E := by
  intro q hq
  by_contra hne
  have hpath : ACPath (fun _ => q) 0 := by
    refine ⟨fun _ => 0,intervalIntegrable_const,fun _ => le_rfl,?_⟩
    simp
  have h := hbuf q hq 0 (fun _ => q) ⟨le_rfl,rfl,hpath,by simp,hne⟩
  simp [acLength] at h

/-- The part of I1200 independent of geometric preparation. Scales are
introduced only for the inverse-power assertion on this actual partition. -/
theorem actual_core_original_partition
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedPiecewiseNashExtensions)
    {α ι : Type} [Fintype α] [DecidableEq ι]
    (A E : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)) (hA : HasPolynomialSignDescription A)
    (d : (α → ℝ) → Plane → ℝ) (hD : HasPolynomialSignDescription (fieldGraph d))
    (C₀ cutPower : ℝ) (hC₀ : 0≤C₀) (derivativePow coordinatePow : ℕ) :
    ∃ k : ℕ, ∀ (P T τ c CP d₁ : ℝ),
      2≤P → 2≤T → 1≤τ → 0<c → c≤1/4 → 2≤CP → c⁻¹+CP≤P^cutPower →
      0<d₁ → d₁≤1 → T≤P^coordinatePow*d₁⁻¹ →
      ∀ (labels : Finset ι) (rep : (α → ℝ) → ι → Plane),
      (∀ p,∀ q∈CorridorBands.planeFiber A p, |q.1|+|q.2|+|d p q|≤T) →
      (∀ p i, i∈labels → rep p i∈CorridorBands.planeFiber A p) →
      (∀ i,Measurable (fun p => rep p i)) →
      (∀ p q,q∈closure (CorridorBands.planeFiber A p) → HasACBuffer (CorridorBands.planeFiber E p) (d p) q 1) →
      (∀ p,ContinuousOn (d p) (CorridorBands.planeFiber E p)) →
      (∀ p q,q∈CorridorBands.planeFiber A p → ∃ u : ℝ,
        HasDerivAt (fun y => d p (y,q.2)) u q.1 ∧ |u|≤P^derivativePow) →
      ∃ B : CertificateBandTemplate (α ⊕ Unit),
        let cut : (α → ℝ) → ((α ⊕ Unit) → ℝ) := fun p => Sum.elim p (fun _ => T)
        (B.count : ℝ)≤P^k*(1+Real.log T)^k ∧
        (∀ p,CertificateBandCertification B (cut p) (CorridorBands.planeFiber A p) (CorridorBands.planeFiber E p)
          (d p) (widthCutoff P τ C₀) c CP τ T (P^derivativePow)) ∧
        ∃ pieces : (α → ℝ) → Fin B.count → Finset ι,
          (∀ p i,i∈labels ↔ ∃! j,i∈pieces p j) ∧
          (∀ i j,MeasurableSet {p | i∈pieces p j}) ∧
          (∀ p j, pieces p j = @Finset.filter ι
            (fun i => FirstEligible Fin.val (fun (q : α → ℝ) i j => rep q i ∈ B.toJointBandTemplate.piece (cut q) j)
              p i j) (Classical.decPred _) labels) ∧
          (∀ p (scale : Fin B.count → NullScale) (η : ℝ),0<η →
            (∑ j ∈ Finset.univ.filter (fun j => (pieces p j).Nonempty), (scale j).S ^ (-η))≤P^k*(1+Real.log T)^k) ∧
          Real.log T≤(coordinatePow+1 : ℝ)*(1+Real.log P+Real.log d₁⁻¹) := by
  obtain ⟨C,_,hB⟩ := scale_box_certificate_band_partition hCell hHardt hQE hNash A hA d hD C₀ cutPower hC₀
  obtain ⟨k,hk⟩ := uniform_constant_le_power C
  refine ⟨k+2,?_⟩
  intro P T τ c CP d₁ hP hT hτ hc hc₁ hCP hCPpow hD₁ hD₂ hCoord labels rep hBound hMem hRep hBuf hCont hDeriv
  classical
  have hP₁ : 1≤P := by linarith
  obtain ⟨B,hBcount,hBand⟩ := hB P τ c CP T hP₁ hτ hc hc₁ hCP hT hCPpow
  let cut (p : α → ℝ) : (α ⊕ Unit) → ℝ := Sum.elim p (fun _ => T)
  have hClause (p : α → ℝ) := hBand p (P^derivativePow) (CorridorBands.planeFiber E p)
    (by positivity) (fun q hq => by
      have h := hBound p q hq
      exact ⟨by linarith [abs_nonneg q.2,abs_nonneg (d p q)],by linarith [abs_nonneg q.1,abs_nonneg (d p q)]⟩)
    (phase_closure_subset (hBuf p)) (hCont p)
    (by
      have h1 : MapsTo (d p) (CorridorBands.planeFiber A p) (Icc (-T) T) := fun q hq =>
        abs_le.mp (by linarith [hBound p q hq,abs_nonneg q.1,abs_nonneg q.2])
      have h2 := h1.closure_of_continuousOn ((hCont p).mono (phase_closure_subset (hBuf p)))
      rw [isClosed_Icc.closure_eq] at h2
      exact fun q hq => abs_le.mpr (h2 hq)) (hDeriv p)
  have hC : (B.count : ℝ)≤P^(k+2)*(1+Real.log T)^(k+2) := by
    let x := 1+Real.log T
    have hx : 1≤x := by dsimp [x]; linarith [Real.log_nonneg (show (1:ℝ)≤T by linarith)]
    calc
      _ ≤ C*(P*x)^2 := hBcount
      _ ≤ P^k*(P*x)^2 := mul_le_mul_of_nonneg_right (hk _ hP) (sq_nonneg _)
      _ = P^(k+2)*x^2 := by rw [pow_add,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (by positivity)
  let R (p : (α ⊕ Unit) → ℝ) := rep (p ∘ Sum.inl)
  have hR (i : ι) : Measurable (fun p => R p i) :=
    (hRep i).comp (measurable_pi_lambda _ fun a => measurable_pi_apply (Sum.inl a))
  have hc' : Measurable cut := by
    apply measurable_pi_lambda
    rintro (a | a)
    · exact measurable_pi_apply a
    · exact measurable_const
  let pieces (p : α → ℝ) (j : Fin B.count) := originalPieces B.toJointBandTemplate labels R (fun _ _ _ => True) (cut p) j
  refine ⟨B,hC,hClause,pieces,?_,?_,?_,?_,?_⟩
  · intro p i
    apply originalPieces_membership
    intro j hj
    obtain ⟨l,hl,_⟩ := ((hClause p).exact (rep p j)).mp (hMem p j hj)
    exact ⟨l,trivial,hl⟩
  · intro i j
    exact hc' (originalPieces_borel B.toJointBandTemplate labels R (fun _ _ _ => True) hR
      (fun _ _ => by simp) i j)
  · intro p j
    ext i
    simp only [pieces,originalPieces,Finset.mem_filter,FirstEligible,true_and,R,cut,Sum.elim_comp_inl]
  · intro p scale η hη
    exact (activePieces_weight B.toJointBandTemplate labels R (fun _ _ _ => True) (cut p) scale hη).trans hC
  · have hInv : 1≤d₁⁻¹ := (one_le_inv₀ hD₁).mpr hD₂
    exact rq_window_log_bound hP hT hInv hCoord

end

end PaperI.CommonNullAssignment
