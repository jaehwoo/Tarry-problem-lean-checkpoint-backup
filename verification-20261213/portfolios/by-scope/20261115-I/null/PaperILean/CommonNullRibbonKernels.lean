import PaperILean.CommonNullFamily
import PaperILean.CommonNullRibbonFormat

/-! Source-level ribbon dispatch from the pre-cut slot graphs to the
literal original-phase certificates. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
open PaperI.GoodStrips PaperI.Preparation PaperII.EndpointRangesWhole

noncomputable section

theorem original_precut_moderate_kernel
    (hDD : PublishedEquispacedDividedDifferenceMeanValue) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    {k : ℕ} (hk : 1≤k) {σ ι : Type} [Finite σ] [DecidableEq ι]
    (F : OriginalNullFamily k σ)
    (N K mPow scalePow ratePow widthPow sizePow coordPow compPow Cf normPow rPow aPow fPow packPow : ℕ)
    (C₀ cutPow : ℝ) (hC₀ : 0≤C₀)
    {L R : SideGraph (NullScalarParameters k σ ⊕ Unit)} (hL : NullDefinable L) (hR : NullDefinable R) :
    ∃ e fs fd : ℕ, ∀ {P m τ M δ T d₁ c CP cR Λ U B : ℝ}
      (Q : OriginalNullScaleInput P m τ M δ T d₁ c CP cR C₀ cutPow K mPow scalePow ratePow widthPow sizePow coordPow)
      {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane} {fixed : ι → Fin 6 → ℝ}
      (X : OriginalNullModelInput F P δ M T Λ U B ratePow compPow Cf normPow rPow aPow fPow packPow labels rep fixed)
      (p : NullScalarParameters k σ → ℝ) {C : Set Plane},
      (W : ActualBandedCorridor C (F.E p) (F.slope p) (widthCutoff P τ C₀) c CP τ T (P^ratePow)) →
      τ≤W.b-W.a → (∃ n j,W.index=.large n j ∧ ∀ pos,j≠.high pos) → C⊆F.A p →
      SideReadout L (Sum.elim p (fun _ : Unit => T)) W.left W.a W.b →
      SideReadout R (Sum.elim p (fun _ : Unit => T)) W.right W.a W.b →
      ∀ (piece : Finset ι), piece⊆X.active p → (∀ i∈piece,rep p i∈C) →
      let h := literalModerateH c CP W.w₀ τ T W.index
      Nonempty (OriginalRibbonBandResult (p ∘ Sum.inl) P Λ U B N e ratePow compPow fs fd
        (F.E p) (F.root p) (F.slope p) (F.rate p) (F.retains p) piece (rep p) fixed .moderateRibbon
        (lowerDyadicScale (geomLength W.w₀ (W.b-W.a) h),lowerDyadicScale (geomWidth W.w₀ (W.b-W.a) h))) := by
  obtain ⟨e,hPrep⟩ := prepare_literal_original_moderate_ribbon hDD hCell hHardt hQE hNash hPiece hk
    (ι:=ι) N scalePow ratePow widthPow compPow rPow aPow fPow packPow
    (precutSideReindex_definable hL) (precutSideReindex_definable hR) (nullReferenceRelation_definable F.root_definable)
  obtain ⟨fs,fd,hFmt⟩ := original_ribbon_sign_budget hQE (cellCurveGraphs_definable hL hR 2)
  refine ⟨e,fs,fd,?_⟩
  intro P m τ M δ T d₁ c CP cR Λ U B Q labels rep fixed X p C W hLong hLarge hCore hL' hR'
    piece hp hrep h
  obtain ⟨n,j,hidx,hNot⟩ := hLarge
  have hP := Q.P_ge
  have hP₁ : 1≤P := by linarith
  have hτ : 1≤τ := (one_le_pow₀ hP₁).trans Q.cutoff_lower
  have hm : 1≤m := hτ.trans Q.cutoff_le
  have hM : 1≤M := by linarith [Q.buffer]
  have hws : 0<widthCutoff P τ C₀ := mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
  have hRates (q : Plane) (hq : q∈C) := X.original_rates hP₁ Q.δ_le p q (hCore hq)
  have hCD := moderate_data_of_literal_band W hidx hNot hP hτ hLong hws Q.low_pos Q.low_upper
    Q.cutoff_lower Q.ws_scale Q.high_scale Q.wpos Q.wupper Q.wInv hCore (X.buffer_one hM p)
    (fun q hq => X.outer_bounds p q (X.closure_outer (by linarith) p (subset_closure hq)))
    (fun q hq => (hRates q hq).1) (fun q hq => (hRates q hq).2.1) (fun q hq => (hRates q hq).2.2)
  obtain ⟨J,hPitch,hBreadth⟩ := hPrep hCD (X.outer_open p) (X.root_smooth p) X.U_nonnegative X.B_nonnegative
    (nullReferenceParameters p T) (precutSideReindex_read hL') (precutSideReindex_read hR')
    (nullReferenceRelation_realize (F.root_exact p) T) (X.original_window p) (X.curvature_window p)
    (X.retains p) piece (rep p) fixed (fun i hi => W.represented ▸ hrep i hi)
    (fun i hi => X.fixed_comparison p i (hp hi)) (restrict_model_neighborhoods hp (X.original_model p))
    (restrict_original_packing (hp.trans (X.active_subset p)) X.packing)
  refine ⟨⟨W.a,W.b,W.left,W.right,F.A p,W.w₀,h,cR,J,ribbon_certificate_scale_agreement J.original,hPitch,hBreadth,
    hCD.cell_in_outer,fun q hq => X.retains p q (hCD.cell_in_outer hq),?_,Or.inl rfl⟩⟩
  rw [J.actual_patch]
  exact hFmt (Sum.elim p (fun _ : Unit => T)) W.a W.b (cR*W.w₀) (corridorMid W.left W.right)
    (cellCurveGraphs_readout hL' hR' 2)

theorem original_precut_narrow_kernel
    (hDD : PublishedEquispacedDividedDifferenceMeanValue) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    {k : ℕ} (hk : 1≤k) {σ ι : Type} [Finite σ] [DecidableEq ι]
    (F : OriginalNullFamily k σ)
    (N K mPow scalePow ratePow widthPow sizePow coordPow compPow Cf normPow rPow aPow fPow packPow : ℕ)
    (C₀ cutPow : ℝ)
    {M₀ : SideGraph (NullScalarParameters k σ ⊕ Unit)} (hM₀ : NullDefinable M₀) :
    ∃ e fs fd : ℕ, ∀ {P m τ M δ T d₁ c CP cR Λ U B : ℝ}
      (Q : OriginalNullScaleInput P m τ M δ T d₁ c CP cR C₀ cutPow K mPow scalePow ratePow widthPow sizePow coordPow)
      {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane} {fixed : ι → Fin 6 → ℝ}
      (X : OriginalNullModelInput F P δ M T Λ U B ratePow compPow Cf normPow rPow aPow fPow packPow labels rep fixed)
      (p : NullScalarParameters k σ → ℝ) {a b : ℝ} {Γ : ℝ → ℝ},
      let l := narrowLeft Γ τ
      let r := narrowRight Γ τ
      let C := graphCorridor a b l r
      CellData P τ a b τ (1/2) cR T scalePow ratePow widthPow l r C (F.E p) (F.slope p) →
      τ≤b-a → SideReadout M₀ (Sum.elim p (fun _ : Unit => T)) Γ a b →
      ∀ piece : Finset ι, piece⊆X.active p → (∀ i∈piece,rep p i∈C) →
      Nonempty (OriginalRibbonBandResult (p ∘ Sum.inl) P Λ U B N e ratePow compPow fs fd
        (F.E p) (F.root p) (F.slope p) (F.rate p) (F.retains p) piece (rep p) fixed .verticalRibbon
        (lowerDyadicScale (b-a),lowerDyadicScale τ)) := by
  obtain ⟨e,hPrep⟩ := prepare_literal_original_narrow_ribbon hDD hCell hHardt hQE hNash hPiece hk
    (ι:=ι) N scalePow ratePow widthPow compPow rPow aPow fPow packPow
    (precutSideReindex_definable hM₀) (nullReferenceRelation_definable F.root_definable)
  obtain ⟨fs,fd,hFmt⟩ := original_ribbon_sign_budget hQE (asScalarGraph_definable hM₀)
  refine ⟨e,fs,fd,?_⟩
  intro P m τ M δ T d₁ c CP cR Λ U B Q labels rep fixed X p a b Γ l r C hCD hH hΓ piece hp hrep
  obtain ⟨J,hPatch,hTag,hPitch,hBreadth,_⟩ := hPrep hCD hH (X.outer_open p) (X.root_smooth p)
    X.U_nonnegative X.B_nonnegative (nullReferenceParameters p T) (precutSideReindex_read hΓ)
    (nullReferenceRelation_realize (F.root_exact p) T) (X.original_window p) (X.curvature_window p)
    (X.retains p) piece (rep p) fixed hrep (fun i hi => X.fixed_comparison p i (hp hi))
    (restrict_model_neighborhoods hp (X.original_model p)) (restrict_original_packing (hp.trans (X.active_subset p)) X.packing)
  have hmid : corridorMid l r=Γ := midpoint_of_narrow_sides Γ τ
  have hScale := (narrow_geometry_exact_scales (show 0<τ by linarith [hCD.unit_scales.1]) hH).1
  have hJ : ∃ J' : JointRibbonCertificate P Λ (P^(max ratePow compPow)) e N (a:=a) (b:=b) (w:=τ)
      (h:=1/2) (cP:=cR) l r (F.E p) C (F.root p) (F.slope p) (F.rate p)
      (F.retains p) piece (rep p) fixed
      (ribbonScalarRoster (p ∘ Sum.inl) (F.root p) (F.slope p) (corridorMid l r)
        (nullNormalScalar (p ∘ Sum.inl) (F.root p) 0 (ModerateCorridor.point (corridorMid l r) ((a+b)/2,0))))
      (ribbonScalarBudgets k ratePow P τ U (geomLength τ (b-a) (1/2)) B),
      J'.prepared.longitudinal=b-a ∧ J'.prepared.transverse=2*(cR*τ) := by
    have he : ribbonScalarRoster (p ∘ Sum.inl) (F.root p) (F.slope p) (corridorMid l r)
        (nullNormalScalar (p ∘ Sum.inl) (F.root p) 0 (ModerateCorridor.point (corridorMid l r) ((a+b)/2,0))) =
        ribbonScalarRoster (p ∘ Sum.inl) (F.root p) (F.slope p) Γ
          (nullNormalScalar (p ∘ Sum.inl) (F.root p) 0 (ModerateCorridor.point Γ ((a+b)/2,0))) := by rw [hmid]
    have hf : ribbonScalarBudgets k ratePow P τ U (geomLength τ (b-a) (1/2)) B=
        ribbonScalarBudgets k ratePow P τ U (b-a) B := by rw [hScale]
    have hJdata : ∃ JJ : JointRibbonCertificate P Λ (P^(max ratePow compPow)) e N (a:=a) (b:=b) (w:=τ)
        (h:=1/2) (cP:=cR) l r (F.E p) C (F.root p) (F.slope p) (F.rate p)
        (F.retains p) piece (rep p) fixed
        (ribbonScalarRoster (p ∘ Sum.inl) (F.root p) (F.slope p) Γ
          (nullNormalScalar (p ∘ Sum.inl) (F.root p) 0 (ModerateCorridor.point Γ ((a+b)/2,0))))
        (ribbonScalarBudgets k ratePow P τ U (b-a) B),
        JJ.prepared.longitudinal=b-a ∧ JJ.prepared.transverse=2*(cR*τ) := ⟨J,hPitch,hBreadth⟩
    rw [he,hf]
    exact hJdata
  obtain ⟨J',hPitch',hBreadth'⟩ := hJ
  have hTag' := ribbon_certificate_scale_agreement J'.original
  have hTag'' : (J'.original.L,J'.original.W)=(lowerDyadicScale (b-a),lowerDyadicScale τ) := by
    have hW := (narrow_geometry_exact_scales (show 0<τ by linarith [hCD.unit_scales.1]) hH).2
    simpa only [hScale,hW] using hTag'
  refine ⟨⟨a,b,l,r,C,τ,1/2,cR,J',hTag'',hPitch',hBreadth',hCD.cell_in_outer,
    fun q hq => X.retains p q (hCD.cell_in_outer hq),?_,Or.inr ⟨rfl,hH,?_⟩⟩⟩
  · rw [J'.actual_patch,hmid]
    exact hFmt (Sum.elim p (fun _ : Unit => T)) a b (cR*τ) Γ (fun z hz y => hΓ z hz y)
  · change (J'.prepared.patch.asVertical).route=.verticalRibbon
    rw [J'.actual_patch]
    rfl

end

end PaperI.CommonNullAssignment
