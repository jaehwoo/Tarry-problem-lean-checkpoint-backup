import PaperILean.Nov18CollarAssignedPhase
import PaperILean.Nov18SurfaceScaleTransfer

noncomputable section
namespace PaperI.SurfaceAssembly

open Set MeasureTheory BoundedCharacteristic CommonNullAssignment CollarVolume SurfaceExponentMargins

/-- The positive assigned area and aspect specify both coordinates of the scale tag. -/
theorem collar_tag_of_area_aspect {l w L W : ℝ} (hl : 0<l) (hw : 0<w) (hL : 0<L) (hW : 0<W)
    (hA : l*w=L*W) (hK : l/w=L/W) : l=L ∧ w=W := by
  have h : l^2=L^2 := calc
    l^2=(l*w)*(l/w) := by field_simp; ring
    _=(L*W)*(L/W) := by rw [hA,hK]
    _=L^2 := by field_simp; ring
  have he : l=L := by nlinarith [sq_nonneg (l-L)]
  rw [he] at hA
  exact ⟨he,mul_left_cancel₀ hL.ne' hA⟩

/-- Both parabolic routes at fixed assigned area and geometric aspect, pooled
over all slots of one original fixed label and normal order. -/
theorem common_assigned_collar_piece {k : ℕ} (hk : 10≤k) (z rate sizePow K g pp sp wc b : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hH : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    ∃ defect loss : ℕ, ∀ m : ℕ, 2≤m → m≤k/2 →
      ∀ {σ ι : Type} [DecidableEq ι] {P δ M T Λ U B d₁ m₀ : ℝ}, 2≤P → δ≤(P^defect)⁻¹ → 1≤m₀ → m₀≤P^b →
      ∀ (F : OriginalNullFamily k σ) {cmp cf norm rp ap fp pack coord : ℕ}
      {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane} {fixed : ι → Fin 6 → ℝ}
      {X : OriginalNullModelInput F P δ M T Λ U B rate cmp cf norm rp ap fp pack labels rep fixed}
      (R : OriginalCommonNullAssignment F P δ M T Λ U B d₁ (2*k+1) z rate cmp cf norm rp ap fp pack coord labels rep fixed X),
      AssignmentHasUniformParabolicReadout R sizePow K →
      (∀ p j, (R.piece p j).Nonempty → (R.route j p=.cap ∨ R.route j p=.transverseCollar) →
        (R.tag j p).2=roundedDyadicScale m₀) →
      U≤P^g → B≤P^g →
      ∀ (i : ι) (A : NullScale) (E : Set (CoefficientSpace k)),
      (∀ J∈E, ∃ p : NullScalarParameters k σ → ℝ, ∃ j : Fin R.bands.count,
        p ∘ Sum.inl=J ∧ i∈R.piece p j ∧ (R.route j p=.cap ∨ R.route j p=.transverseCollar) ∧
        (R.tag j p).1*(R.tag j p).2=A.S ∧ (R.tag j p).1/(R.tag j p).2=A.K ∧
        CollarH3.NullSheetData m (p ∘ Sum.inl) (F.E p) (F.root p) (F.slope p) P pp sp) →
      (∀ J∈E, coefficientEuclideanNorm (originalUpperCoefficientPullback J (fixed i))≤P^wc) →
      (∀ J∈E, (P^wc)⁻¹≤originalHaarPhysicalLeastSingularValue .H3 (originalUpperCoefficientPullback J (fixed i))) →
      volume E ≤ ENNReal.ofReal (P^loss*A.S^(-((chi k:ℝ)+4))) ∧
      volume E ≤ ENNReal.ofReal (P^loss*A.S^(-(chi k:ℝ)-7/2)*A.K^(-(1/2:ℝ))) := by
  have h9 : 9≤k := by omega
  obtain ⟨d,c,H⟩ := assigned_collar_volume h9 z rate sizePow K g pp sp wc hCell hPath hHardt hQE hNash hPiece hH hQQE
  refine ⟨d,c+(b+1)*(chi k+4),?_⟩
  intro m hm hmk σ ι _ P δ M T Λ U B d₁ m₀ hP hδ hm₀ hb F cmp cf norm rp ap fp pack coord labels rep fixed X R hRead hWidth hU hB i A E hMem hN hV
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  have hTag (p : NullScalarParameters k σ → ℝ) (j : Fin R.bands.count) (hi : i∈R.piece p j)
      (hs : (R.tag j p).1*(R.tag j p).2=A.S) (ha : (R.tag j p).1/(R.tag j p).2=A.K) :
      (R.tag j p).1=A.L ∧ (R.tag j p).2=A.W := by
    obtain ⟨C⟩ := R.certificate p j ⟨i,hi⟩
    rw [← C.tag_eq] at hs ha ⊢
    exact collar_tag_of_area_aspect (zero_lt_one.trans_le C.scale.L_one) (zero_lt_one.trans_le C.scale.W_one)
      (zero_lt_one.trans_le A.L_one) (zero_lt_one.trans_le A.W_one) hs ha
  have hw : A.W≤P^(b+1) := by
    obtain ⟨J,hJ⟩ := hE
    obtain ⟨p,j,_,hi,hr,hs,ha,_⟩ := hMem J hJ
    rw [← (hTag p j hi hs ha).2,hWidth p j ⟨i,hi⟩ hr]
    exact rounded_local_width hP hm₀ hb
  have h := H m hm hmk hP A.L_one hδ F R hRead hU hB i E (by
    intro J hJ
    obtain ⟨p,j,hJ,hi,hr,hs,ha,hSheet⟩ := hMem J hJ
    exact ⟨p,j,hJ,hi,hr,(hTag p j hi hs ha).1,hSheet⟩) hN hV
  have hArea := h.1.trans (ENNReal.ofReal_le_ofReal
    (collar_assigned_area (c:=c) h9 hm (by omega) hP A.L_one A.W_one hw))
  refine ⟨hArea,hArea.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (assigned_aspect A.W_one A.ordered k) (by positivity)

end PaperI.SurfaceAssembly
