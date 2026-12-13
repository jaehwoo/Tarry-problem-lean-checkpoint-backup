import PaperILean.Nov18CollarPointwise
import PaperILean.Nov18CollarUniformAssignedReadout

noncomputable section
namespace PaperI.CollarVolume

open Set MeasureTheory CommonNullAssignment BoundedCharacteristic OriginalHaarWindowMeasures
open scoped ContDiff

/-- A cap or transverse slot in the actual assignment supplies the complete
fixed-label phase record on the same certificate and its own scale tag. -/
theorem assigned_collar_phase {k m : ℕ} {ι : Type} [DecidableEq ι]
    {F : CoefficientSpace k} {P Λ δ U B : ℝ} {z rate sizePow K g pp sp : ℕ}
    {E : Set Plane} {c d v : Plane → ℝ} {keep : Plane → Prop}
    {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    {route : CertificateRoute} {tag : ℝ × ℝ}
    (hP : 1≤P) (i : ι) (hi : i∈labels)
    (hRead : AssignedUniformParabolicReadout F P Λ δ U B (2*k+1) z rate sizePow K E c d v keep labels rep fixed route tag)
    (hr : route=.cap ∨ route=.transverseCollar)
    (sheet : CollarH3.NullSheetData m F E c d P pp sp)
    (hU : 0≤U ∧ U≤P^g) (hB : 0≤B ∧ B≤P^g) :
    let u := z+(sizePow+1)+K+g
    ∃ e≤z, ∃ es≤z, ∃ fs≤z, ∃ fd≤z,
      Nonempty (OriginalCollarPhase (ι:=ι) m F (fixed i) P tag.1 δ e es rate fs fd u pp sp) := by
  obtain ⟨e,he,es,hes,fs,hfs,fd,hfd,Q,h⟩ := hRead hr
  let u := z+(sizePow+1)+K+g
  have hQ : Q.scale.L=tag.1 := congrArg Prod.fst Q.tag_eq
  have hpow {n : ℕ} (hn : n≤u) : P^n≤P^u := pow_le_pow_right₀ hP hn
  have hlocal : P^g≤P^u := hpow (by dsimp [u]; omega)
  have hK : P^K≤P^u := hpow (by dsimp [u]; omega)
  exact ⟨e,he,es,hes,fs,hfs,fd,hfd,⟨{
    Λ := Λ, U := U, Cyy := B, E := E, c := c, d := d, v := v, retain := keep
    labels := labels, rep := rep, fixed := fixed, index := i, index_mem := hi, index_frame := rfl
    route := route, tag := tag, Q := Q, length_eq := hQ
    prep_bound := h.constant.2.trans (hpow (by dsimp [u]; omega))
    genuine_length := hQ ▸ h.longBound.trans
      (mul_le_mul_of_nonneg_right (hpow (by dsimp [u]; omega)) h.len.le)
    width_lower := (inv_anti₀ (pow_pos (lt_of_lt_of_le zero_lt_one hP) K) hK).trans h.widthBound
    seed_smooth := h.seedSmooth, slope_smooth := h.slopeSmooth, rate_smooth := h.rateSmooth
    openE := sheet.openE, smooth := sheet.smooth, U_nonneg := hU.1, Cyy_nonneg := hB.1
    U_bound := hU.2.trans hlocal, Cyy_bound := hB.2.trans hlocal
    root := sheet.root, null := sheet.null, pivot_lower := sheet.pivot_lower, pivot_upper := sheet.pivot_upper
    coefficient_bound := sheet.coeff, curvature_upper := sheet.curvature_upper, mixed_lower := sheet.mixed_lower }⟩⟩


/-- Coefficient-volume estimate directly on the actual phasewise assignment.
The piece and parameter may vary over the fixed original label. -/
theorem assigned_collar_volume {k : ℕ} (hk : 9≤k) (z rate sizePow K g pp sp wc : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hH : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    ∃ defect loss : ℕ, ∀ m : ℕ, 2≤m → m≤k/2 →
      ∀ {σ ι : Type} [DecidableEq ι] {P L δ M T Λ U B d₁ : ℝ}, 2≤P → 1≤L → δ≤(P^defect)⁻¹ →
      ∀ (F : OriginalNullFamily k σ) {cmp cf norm rp ap fp pack coord : ℕ}
      {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane} {fixed : ι → Fin 6 → ℝ}
      {X : OriginalNullModelInput F P δ M T Λ U B rate cmp cf norm rp ap fp pack labels rep fixed}
      (S : OriginalCommonNullAssignment F P δ M T Λ U B d₁ (2*k+1) z rate cmp cf norm rp ap fp pack coord labels rep fixed X),
      AssignmentHasUniformParabolicReadout S sizePow K →
      U≤P^g → B≤P^g →
      ∀ (i : ι) (E : Set (CoefficientSpace k)),
      (∀ J∈E, ∃ p : NullScalarParameters k σ → ℝ, ∃ j : Fin S.bands.count,
        p ∘ Sum.inl=J ∧ i∈S.piece p j ∧ (S.route j p=.cap ∨ S.route j p=.transverseCollar) ∧
        (S.tag j p).1=L ∧ CollarH3.NullSheetData m (p ∘ Sum.inl) (F.E p) (F.root p) (F.slope p) P pp sp) →
      (∀ J∈E, coefficientEuclideanNorm (originalUpperCoefficientPullback J (fixed i))≤P^wc) →
      (∀ J∈E, (P^wc)⁻¹≤originalHaarPhysicalLeastSingularValue .H3 (originalUpperCoefficientPullback J (fixed i))) →
      volume E ≤ ENNReal.ofReal (P^loss*L^(-CollarExponentMargins.beta k m)) ∧
      CollarExponentMargins.beta k m =
        SurfaceExponentMargins.scalarH (k-m+2)+CollarExponentMargins.chiR k-
        CollarExponentMargins.chiR (k-m+2)-6*(k:ℝ)-2 ∧
      CollarExponentMargins.chiR k+4 ≤ CollarExponentMargins.beta k m := by
  obtain ⟨defect,loss,h⟩ := supplied_collar_volume hk z rate (z+(sizePow+1)+K+g) pp sp wc
    hCell hPath hHardt hQE hNash hPiece hH hQQE
  refine ⟨defect,loss,?_⟩
  intro m hm hmk σ ι _ P L δ M T Λ U B d₁ hP hL hδ F cmp cf norm rp ap fp pack coord labels rep fixed X S hS hU hB i E hMember hNorm hPivot
  apply h m hm hmk (ι:=ι) hP hL hδ (fixed i) E _ hNorm hPivot
  intro J hJ
  obtain ⟨p,j,rfl,hi,hr,hs,hSheet⟩ := hMember J hJ
  rw [← hs]
  exact assigned_collar_phase (by linarith) i hi (hS p j ⟨i,hi⟩) hr hSheet
    ⟨X.U_nonnegative,hU⟩ ⟨X.B_nonnegative,hB⟩

end PaperI.CollarVolume
