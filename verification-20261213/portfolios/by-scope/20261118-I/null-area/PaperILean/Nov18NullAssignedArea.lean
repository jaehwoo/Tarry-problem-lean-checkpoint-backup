import PaperILean.Nov18OriginalNullEvents
import PaperILean.Nov18RibbonBoundedArea
import PaperILean.Nov18CommonNullSlotReadout

noncomputable section
namespace PaperI.SurfaceAssembly
open Set MeasureTheory BoundedCharacteristic CommonNullAssignment CommonTail CollarVolume SurfaceExponentMargins
open scoped ENNReal

/-- The coefficient set of one *original* null assignment and a fixed original
label, with every phasewise slot at the specified area and geometric aspect. -/
theorem null_assigned_area {k : ℕ} {ι : Type} [DecidableEq ι] (hk : 10≤k)
    (z rt cp sizePow K g pp sp wc b : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hH : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    ∃ defect loss : ℕ, ∀ m : ℕ, 2≤m → m≤k/2 →
      ∀ {σ : Type} {P δ M T Λ U B d₁ m₀ : ℝ}, 2≤P → δ≤(P^defect)⁻¹ → 1≤m₀ → m₀≤P^b →
      ∀ (F : OriginalNullFamily k σ) {cf norm rp ap fp pack coord : ℕ}
      {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane} {fixed : ι → Fin 6 → ℝ}
      {X : OriginalNullModelInput F P δ M T Λ U B rt cp cf norm rp ap fp pack labels rep fixed}
      (R : OriginalCommonNullAssignment F P δ M T Λ U B d₁ (2*k+1) z rt cp cf norm rp ap fp pack coord labels rep fixed X),
      AssignmentHasUniformParabolicReadout R sizePow K →
      (∀ p j, (R.piece p j).Nonempty → (R.route j p=.cap ∨ R.route j p=.transverseCollar) →
        (R.tag j p).2=roundedDyadicScale m₀) →
      U≤P^g → B≤P^g →
      ∀ (source : Set (NullScalarParameters k σ → ℝ)) (i : ι) (A : NullScale),
      (∀ p∈source, CollarH3.NullSheetData m (p ∘ Sum.inl) (F.E p) (F.root p) (F.slope p) P pp sp) →
      let E := originalNullEvent R source i A (fun _ => True)
      (∀ J∈E, coefficientEuclideanNorm (originalUpperCoefficientPullback J (fixed i))≤P^wc) →
      (∀ J∈E, (P^wc)⁻¹≤originalHaarPhysicalLeastSingularValue .H0 (originalUpperCoefficientPullback J (fixed i))) →
      (∀ J∈E, (P^wc)⁻¹≤originalHaarPhysicalLeastSingularValue .H3 (originalUpperCoefficientPullback J (fixed i))) →
      volume E≤ENNReal.ofReal (P^loss*A.S^(-((chi k:ℝ)+4))) := by
  classical
  obtain ⟨d,c,hC⟩ := common_assigned_collar_piece hk z rt sizePow K g pp sp wc b hCell hPath hHardt hQE hNash hPiece hH hQQE
  obtain ⟨ws,wd,hW⟩ := uniform_original_pivot_windows k .H0 hQE
  obtain ⟨v,hV⟩ := ribbon_bounded_fixed_label_area (ι:=ι) hk hCell hPath hH hHardt hQE hQQE hNash hPiece
    z rt cp g pp sp ws wd wc
  refine ⟨d,max c v+1,?_⟩
  intro m hm hmk σ P δ M T Λ U B d₁ m₀ hP hδ hm₀ hb F cf norm rp ap fp pack coord labels rep fixed X R hRead hWidth hU hB source i A hSheet E hNorm h0 h3
  let C := originalNullEvent R source i A parabolicRoute
  let V := originalNullEvent R source i A (fun r => ¬parabolicRoute r)
  let W := originalPivotWindow (k:=k) .H0 (P^wc) (P^wc)⁻¹
  let pull := fun J : CoefficientSpace k => originalUpperCoefficientPullback J (fixed i)
  have hUnion : E=C∪V := original_null_event_split R source i A
  have hCE : C⊆E := hUnion ▸ subset_union_left
  have hVE : V⊆E := hUnion ▸ subset_union_right
  have hcap := (hC m hm hmk hP hδ hm₀ hb F R hRead hWidth hU hB i A C
    (fun _ hJ => original_parabolic_event_members R hSheet hJ) (fun J hJ => hNorm J (hCE hJ))
    (fun J hJ => h3 J (hCE hJ))).1
  have hsub : pull '' V⊆ribbonNormalizedBoundedEvent m z rt cp g pp sp (fixed i) i P A.S A.K W := by
    rintro _ ⟨J,hJ,rfl⟩
    have hWJ : pull J∈W := ⟨hNorm J (hVE hJ),h0 J (hVE hJ)⟩
    obtain ⟨p,hp,j,rfl,hi,ht,hr⟩ := hJ
    rcases original_null_slot_readout R hRead hWidth p j i hi with ⟨hc,_⟩ | ⟨e,he,fs,hs,fd,hd,Y,hTag,_,_⟩
    · exact False.elim (hr hc)
    · let Z : OriginalRibbonPhase (ι:=ι) m (p ∘ Sum.inl) (fixed i) P e rt cp fs fd g pp sp :=
        { Λ := Λ, U := U, Cyy := B, E := F.E p, c := F.root p, d := F.slope p, v := F.rate p,
          retain := F.retains p, labels := R.piece p j, rep := rep p, fixed := fixed, index := i,
          index_mem := hi, index_frame := rfl, tag := R.tag j p, route := R.route j p,
          Q := Y, sheet := hSheet p hp, U_nonneg := X.U_nonnegative, Cyy_nonneg := X.B_nonnegative,
          U_bound := hU, Cyy_bound := hB }
      have hg := Z.mem_ribbonNormalizedBoundedEvent he hs hd hWJ
      have hL : Y.scale.L=A.L := congrArg Prod.fst (hTag.trans ht)
      have hw : Y.scale.W=A.W := congrArg Prod.snd (hTag.trans ht)
      change pull (p ∘ Sum.inl) ∈ribbonNormalizedBoundedEvent m z rt cp g pp sp (fixed i) i P Y.scale.S Y.scale.K W at hg
      simpa only [NullScale.S,NullScale.K,hL,hw] using hg
  obtain ⟨atoms,hs,hd,hf,hMeas⟩ := hW (P^wc) (P^wc)⁻¹
  have hneg : P^(-(wc:ℝ))=(P^wc)⁻¹ := by rw [Real.rpow_neg (by linarith : 0≤P),Real.rpow_natCast]
  have hR := hV m hm hmk (K:=A.K) hP A.S_one (fixed i) i W atoms hMeas hs hd hf
    (fun J hj => by rw [Real.rpow_natCast]; exact hj.1) (fun J hj => hneg ▸ hj.2)
  have hver : volume V≤_ := (WideRibbon.original_upper_pullback_volume (fixed i) V).symm.le.trans ((measure_mono hsub).trans hR)
  have hs0 := Real.rpow_nonneg (zero_le_one.trans A.S_one) (-((chi k:ℝ)+4))
  have hp1 : 1≤P := by linarith
  have hh (a : ℕ) (ha : a≤max c v) : P^a*A.S^(-((chi k:ℝ)+4))≤P^(max c v)*A.S^(-((chi k:ℝ)+4)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 ha) hs0
  rw [hUnion]
  refine (measure_union_le C V).trans ((add_le_add (hcap.trans (ENNReal.ofReal_le_ofReal (hh c (le_max_left _ _))))
    (hver.trans (ENNReal.ofReal_le_ofReal (hh v (le_max_right _ _))))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),pow_succ]
  apply ENNReal.ofReal_le_ofReal
  nlinarith only [mul_nonneg (sub_nonneg.mpr hP) (mul_nonneg (pow_nonneg (zero_le_one.trans hp1) (max c v)) hs0)]

end PaperI.SurfaceAssembly
