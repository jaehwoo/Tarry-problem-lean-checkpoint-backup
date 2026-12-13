import PaperILean.OrderMPointFactor

/-! Fixed shear sections of the null Haar product. The complete square slice
map and its selected free coefficient domain may depend on the shear. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PaperI.OrderMIncidence

open OrderMSlice NormalFibers OriginalHaarWindowMeasures
open I2385ProductHaar (Quad Triple)

private def frameQuad (w : FrameSpace) : Quad := (w 3, (w 1, (w 2,w 0)))
private def quadFrame (u : Quad) : FrameSpace := ![u.2.2.2, u.2.1, u.2.2.1, u.1]

private def frameQuadEquiv : FrameSpace ≃ᵐ Quad where
  toFun := frameQuad
  invFun := quadFrame
  left_inv w := by ext i; fin_cases i <;> rfl
  right_inv u := by rcases u with ⟨d,a,b,c⟩; rfl
  measurable_toFun := by
    change Measurable frameQuad
    unfold frameQuad
    fun_prop
  measurable_invFun := by rw [measurable_pi_iff]; intro i; fin_cases i <;> simp [quadFrame] <;> fun_prop

private theorem frameQuad_preserves : MeasurePreserving frameQuad := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3
  let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  let e'' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
  let e''' := MeasurableEquiv.funUnique (Fin 1) ℝ
  have p := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 3
  have p' := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 1
  have p'' := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 1
  have p''' := volume_preserving_funUnique (Fin 1) ℝ
  have hp := ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (((MeasurePreserving.id (volume : Measure ℝ)).prod
        (((MeasurePreserving.id (volume : Measure ℝ)).prod p''').comp p'')).comp p')).comp p
  have he : Prod.map id (Prod.map id (Prod.map id e''' ∘ e'') ∘ e') ∘ e = frameQuad := by
    funext w
    rfl
  rw [← he]
  exact hp

private theorem parameterMono {U V K : Type*} [MeasureSpace U] [MeasureSpace V] [MeasureSpace K]
    [SFinite (volume : Measure V)] [SFinite (volume : Measure K)]
    (S : Set (U × (V × K))) (hS : MeasurableSet S)
    (A : Set U) (hA : MeasurableSet A)
    (C : Set V) (hC : MeasurableSet C)
    (H : ℝ≥0∞)
    (hdom : ∀ p ∈ S, p.1 ∈ A ∧ p.2.1 ∈ C)
    (hh : ∀ u ∈ A, ∀ v ∈ C, (volume : Measure K) {w | (u,v,w) ∈ S} ≤ H) :
    volume S ≤ volume A * volume C * H := by
  change ((volume : Measure U).prod (volume : Measure (V × K))) S ≤ _
  rw [Measure.prod_apply hS]
  have houter : ∀ u : U,
      (volume : Measure (V × K)) ((Prod.mk u) ⁻¹' S) ≤ A.indicator (fun _ => volume C * H) u := by
    intro u
    by_cases hu : u ∈ A
    · rw [Set.indicator_of_mem hu]
      change ((volume : Measure V).prod (volume : Measure K)) ((Prod.mk u) ⁻¹' S) ≤ _
      rw [Measure.prod_apply (measurable_prodMk_left hS)]
      have hin : ∀ v : V, (volume : Measure K) ((Prod.mk v) ⁻¹' ((Prod.mk u) ⁻¹' S)) ≤
          C.indicator (fun _ => H) v := by
        intro v
        by_cases hv : v ∈ C
        · rw [Set.indicator_of_mem hv]
          exact hh u hu v hv
        · rw [Set.indicator_of_not_mem hv]
          have hz : ((Prod.mk v) ⁻¹' ((Prod.mk u) ⁻¹' S)) = ∅ := by
            apply Set.eq_empty_iff_forall_not_mem.mpr
            intro w hw
            exact hv (hdom (u,v,w) hw).2
          rw [hz, measure_empty]
      exact (lintegral_mono hin).trans_eq ((lintegral_indicator_const hC H).trans (mul_comm _ _))
    · rw [Set.indicator_of_not_mem hu]
      have hz : (Prod.mk u) ⁻¹' S = ∅ := by
        apply Set.eq_empty_iff_forall_not_mem.mpr
        intro v hv
        exact hu (hdom (u,v) hv).1
      rw [hz, measure_empty]
  exact (lintegral_mono houter).trans_eq ((lintegral_indicator_const hA _).trans (by ac_rfl))

private def coordinates {U : Type*} [MeasurableSpace U] :
    ((U × FrameSpace) × Center) ≃ᵐ ℝ × (U × (Center × Triple)) where
  toFun p := (p.1.2 3, p.1.1, p.2, (p.1.2 1, p.1.2 2, p.1.2 0))
  invFun p := ((p.2.1, quadFrame (p.1, p.2.2.2)), p.2.2.1)
  left_inv p := by
    change ((p.1.1, quadFrame (frameQuad p.1.2)), p.2) = p
    rw [show quadFrame (frameQuad p.1.2) = p.1.2 from frameQuadEquiv.left_inv _]
  right_inv p := by rcases p with ⟨d,u,v,a,b,c⟩; rfl
  measurable_toFun := by
    change Measurable (fun p : ((U × FrameSpace) × Center) =>
      (p.1.2 3, p.1.1, p.2, (p.1.2 1, p.1.2 2, p.1.2 0)))
    fun_prop
  measurable_invFun := by
    have h : Measurable quadFrame := frameQuadEquiv.symm.measurable
    exact (measurable_snd.fst.prodMk (h.comp (measurable_fst.prodMk measurable_snd.snd.snd))).prodMk
      measurable_snd.snd.fst

private theorem coordinates_preserves {U : Type*} [MeasureSpace U]
    [SFinite (volume : Measure U)] : MeasurePreserving (coordinates (U := U)) := by
  let μU : Measure U := volume
  let μR : Measure ℝ := volume
  let μC : Measure Center := volume
  let μK : Measure Triple := volume
  let μW : Measure FrameSpace := volume
  have h0 : MeasurePreserving (Prod.map (Prod.map id frameQuad) id)
        ((μU.prod μW).prod μC) ((μU.prod (μR.prod μK)).prod μC) :=
    ((MeasurePreserving.id μU).prod frameQuad_preserves).prod (MeasurePreserving.id μC)
  have h1 := measurePreserving_prodAssoc μU (μR.prod μK) μC
  have h2 := (MeasurePreserving.id μU).prod (measurePreserving_prodAssoc μR μK μC)
  have h3 := (MeasurePreserving.id μU).prod
    ((MeasurePreserving.id μR).prod
      (Measure.measurePreserving_swap (μ := μK) (ν := μC)))
  have h4 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μU μR (μC.prod μK))
  have h5 := (Measure.measurePreserving_swap (μ := μU) (ν := μR)).prod
    (MeasurePreserving.id (μC.prod μK))
  have h6 := measurePreserving_prodAssoc μR μU (μC.prod μK)
  have hp := h6.comp (h5.comp (h4.comp (h3.comp (h2.comp (h1.comp h0)))))
  exact hp

private theorem volume_haar_h3_subset {k : ℕ} (W : Set (CoefficientSpace k)) (hW : MeasurableSet W)
    (J : CoefficientSpace k) (v : Center) (t : ℝ) (C : ℝ≥0∞)
    (hH : ∀ g₀, subgroupHaar .H3 (orbitCosetWindow .H3 W J g₀ false) ≤ C) :
    (volume : Measure Triple) {w |
      originalUpperCoefficientPullback J (originalUpperAffineInv
        (haarFrame .null (quadFrame (t,w)) v)) ∈ W} ≤ C := by
  let g₀ := originalUpperAffineComp (I2385ProductHaar.shear t) (seed .null v)
  let Z := inverseWindow W J g₀ true
  have hZ := measurable_inverseWindow W hW J g₀ true
  have hK : MeasurableSet (originalHaarSubgroupSet .H3) :=
    ((isClosed_eq (continuous_apply 3) continuous_const).inter
      ((isClosed_eq (continuous_apply 4) continuous_const).inter
        (isClosed_eq (continuous_apply 5) continuous_const))).measurableSet
  let L := {w : Triple | originalUpperCoefficientPullback J (originalUpperAffineInv
    (haarFrame .null (quadFrame (t,w)) v)) ∈ W}
  let R := I2385ProductHaar.h3Coordinates ⁻¹' (Z ∩ originalHaarSubgroupSet .H3)
  have hR : MeasurableSet R := I2385ProductHaar.continuous_h3Coordinates.measurable (hZ.inter hK)
  have he : L = I2385ProductHaar.fiberShear (-t) ⁻¹' R := by
    ext w
    have hc : body .null (quadFrame (t,w)) = originalUpperAffineComp
        (I2385ProductHaar.h3Coordinates (I2385ProductHaar.fiberShear (-t) w))
        (I2385ProductHaar.shear t) := by
      change I2385ProductHaar.h0Coordinates (t,w) =
        I2385ProductHaar.rightProduct (t,I2385ProductHaar.fiberShear (-t) w)
      rw [I2385ProductHaar.rightProduct_eq]
      rcases w with ⟨a,b,c⟩
      simp [I2385ProductHaar.productShear, I2385ProductHaar.fiberShear]
    change originalUpperCoefficientPullback J (originalUpperAffineInv
      (originalUpperAffineComp (body .null (quadFrame (t,w))) (seed .null v))) ∈ W ↔ _
    change _ ↔ I2385ProductHaar.h3Coordinates (I2385ProductHaar.fiberShear (-t) w) ∈
      (Z ∩ originalHaarSubgroupSet .H3)
    rw [hc, originalUpperAffineComp_assoc]
    have hmem : I2385ProductHaar.h3Coordinates (I2385ProductHaar.fiberShear (-t) w) ∈
        originalHaarSubgroupSet .H3 :=
      I2385ProductHaar.h3Coordinates_mem _
    exact (and_iff_left hmem).symm
  change (volume : Measure Triple) L ≤ C
  rw [he, (I2385ProductHaar.measurePreserving_fiberShear (-t)).measure_preimage hR.nullMeasurableSet]
  change (volume : Measure Triple) (I2385ProductHaar.h3Coordinates ⁻¹'
    (Z ∩ originalHaarSubgroupSet .H3)) ≤ C
  rw [← Measure.map_apply I2385ProductHaar.continuous_h3Coordinates.measurable (hZ.inter hK)]
  exact (inverseWindow_le_orbit .H3 W J g₀ true).trans (hH _)


theorem parameterized_shear_measure_le {k : ℕ} (r : Fin 4 ↪ MonomialIndex k)
    (S : Set (Parameters r)) (hS : MeasurableSet S)
    (A : ℝ → Set (FreeCoordinates r)) (V : Set Center) (hV : MeasurableSet V)
    (W : Set (CoefficientSpace k)) (hW : MeasurableSet W)
    (I : Set ℝ) (hI : MeasurableSet I)
    (C CA : ℝ≥0∞)
    (hA : ∀ t ∈ I, MeasurableSet (A t))
    (hvol : ∀ t ∈ I, volume (A t) ≤ CA)
    (hdom : ∀ p ∈ S, p.1.2 3 ∈ I ∧ p.1.1 ∈ A (p.1.2 3) ∧ p.2 ∈ V)
    (hw : ∀ p ∈ S, (haarIncidence .null r p).1 ∈ W)
    (hHaar : ∀ J g₀, subgroupHaar .H3 (orbitCosetWindow .H3 W J g₀ false) ≤ C) :
    volume S ≤ (volume : Measure ℝ) I * CA * volume V * C := by
  let E := coordinates (U := FreeCoordinates r)
  let S' := E '' S
  have hm : MeasurableSet S' := E.measurableSet_image.mpr hS
  have hmeas : (volume : Measure (ℝ × (FreeCoordinates r × (Center × Triple)))) S' =
      (volume : Measure (Parameters r)) S := by
    rw [← (coordinates_preserves (U := FreeCoordinates r)).measure_preimage hm.nullMeasurableSet]
    exact congrArg volume (E.injective.preimage_image _)
  rw [← hmeas]
  change ((volume : Measure ℝ).prod (volume : Measure (FreeCoordinates r × (Center × Triple)))) S' ≤ _
  rw [Measure.prod_apply hm]
  have hbound (t : ℝ) :
      (volume : Measure (FreeCoordinates r × (Center × Triple))) ((Prod.mk t) ⁻¹' S') ≤
        I.indicator (fun _ => CA * volume V * C) t := by
    have hp (u : FreeCoordinates r × (Center × Triple)) :
        (Prod.mk t) u ∈ S' ↔ ((u.1, quadFrame (t,u.2.2)), u.2.1) ∈ S := by
      change (t,u) ∈ E '' S ↔ E.symm (t,u) ∈ S
      constructor
      · intro h
        obtain ⟨p, hp, he⟩ := h
        rw [← he, E.symm_apply_apply]
        exact hp
      · intro h
        exact ⟨_, h, E.apply_symm_apply _⟩
    by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem ht]
      have hVt (p : FreeCoordinates r × (Center × Triple)) (hp' : p ∈ (Prod.mk t) ⁻¹' S') :
          p.1 ∈ A t ∧ p.2.1 ∈ V :=
        (hdom _ ((hp p).mp hp')).2
      have hFt (u : FreeCoordinates r) (_hu : u ∈ A t) (v : Center) (_hv : v ∈ V) :
          (volume : Measure Triple) {w | (u,v,w) ∈ (Prod.mk t) ⁻¹' S'} ≤ C := by
        have hsub : {w : Triple | (u,v,w) ∈ (Prod.mk t) ⁻¹' S'} ⊆ {w |
            originalUpperCoefficientPullback (zeroNormal r u)
              (originalUpperAffineInv (haarFrame .null (quadFrame (t,w)) v)) ∈ W} := by
          intro w hw'
          have hx := hw _ ((hp (u,v,w)).mp hw')
          rw [haarIncidence_coefficients] at hx
          exact hx
        exact (measure_mono hsub).trans (volume_haar_h3_subset W hW _ v t C (hHaar _))
      exact (parameterMono _ (measurable_prodMk_left hm) _ (hA t ht) V hV C hVt hFt).trans
        (by gcongr; exact hvol t ht)
    · rw [Set.indicator_of_not_mem ht]
      have hz : (Prod.mk t) ⁻¹' S' = (∅ : Set (FreeCoordinates r × (Center × Triple))) := by
        apply Set.eq_empty_iff_forall_not_mem.mpr
        intro u hu
        exact ht (hdom _ ((hp u).mp hu)).1
      rw [hz, measure_empty]
  exact (lintegral_mono hbound).trans_eq ((lintegral_indicator_const hI _).trans (by ac_rfl))

/-- I2387's actual raw three-column minor. It is taken from the full null
Jacobian with the three upper-left rows and columns, in source order. -/
theorem null_h3_raw_minor {k m : ℕ} (hm : 2 ≤ m) (J : CoefficientSpace k) :
    ((ordinaryJacobian (rawTransverse .null m J) 0).submatrix
      (Fin.castLE (by decide : 3 ≤ 4)) (Fin.castLE (by decide : 3 ≤ 4))).det =
      (κAt m J) ^ 3 := by
  have he : rawTransverse .null m J = normalizationEquationsII (originalNormalPolynomial J (m - 1)) 0 0 := by
    exact (null_parentRows_action J m).trans
      (NullGraphRawConstraints.bracketedRawNullConstraints_eq J m hm)
  rw [he, ordinaryJacobian_normalizationEquationsII]
  have hx : firstAt (originalNormalPolynomial J (m - 1)) 0 0 0 0 = κAt m J := by
    unfold firstAt valueAt κAt
    have hz : (![0, 0, 0] : PhysicalSpace) = 0 := by ext i; fin_cases i <;> rfl
    rw [hz, ← originalNormalPolynomial_succ, show m - 1 + 1 = m by omega,
      ← originalNormalPhase_eq_eval]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  norm_num [normalizationMatrix, hx, Fin.castLE]
  ring

end PaperI.OrderMIncidence
