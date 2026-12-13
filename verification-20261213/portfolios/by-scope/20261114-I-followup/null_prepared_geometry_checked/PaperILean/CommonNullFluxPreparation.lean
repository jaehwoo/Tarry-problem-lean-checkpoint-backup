import PaperILean.CommonNullFluxJets
import PaperILean.ParabolicCollarArea

/-! One actual good set for the finite flux lists and its image area. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory FirstOrder
open scoped Topology ContDiff ENNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.Preparation PaperI.GoodStrips
open PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

def fluxHomeomorph {α : ℝ → ℝ} {a b : ℝ} {pos : Bool} (e : UnitFluxData α a b pos) :
    Ioo a b ≃ₜ Ioo 0 (flux α a b) :=
  (Homeomorph.setCongr e.property.1.symm).trans
    (e.val.toHomeomorphSourceTarget.trans (Homeomorph.setCongr e.property.2.1))

theorem fluxHomeomorph_apply {α : ℝ → ℝ} {a b : ℝ} {pos : Bool} (e : UnitFluxData α a b pos)
    (z : Ioo a b) : (fluxHomeomorph e z).val = e.val z := rfl

theorem fluxHomeomorph_inverse_apply {α : ℝ → ℝ} {a b : ℝ} {pos : Bool} (e : UnitFluxData α a b pos)
    (s : Ioo 0 (flux α a b)) : ((fluxHomeomorph e).symm s).val = e.val.symm s := rfl

theorem unit_flux_nonzero {α : ℝ → ℝ} {z : ℝ} {pos : Bool} (h : residualSign (α z) pos) :
    α z ≠ 0 := by
  cases pos
  · exact (show α z<0 from h).ne
  · exact (show 0<α z from h).ne'

theorem prepare_actual_flux_list
    (hDD : PublishedEquispacedDividedDifferenceMeanValue) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    {σ ι : Type} [Finite σ] [Fintype ι] (N : ℕ)
    (F : ι → Set ((σ ⊕ Fin 3) → ℝ)) (A : Set ((σ ⊕ Fin 3) → ℝ))
    (hF : ∀ i, RD (F i)) (hA : RD A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : σ → ℝ) (f : ι → Plane → ℝ) (B : ι → ℝ)
      {α : ℝ → ℝ} {a b u v : ℝ} {pos : Bool},
      (hi : IntervalIntegrable α volume a b) → (hc : ContDiffOn ℝ ∞ α (Ioo a b)) →
      (hs : ∀ z ∈ Ioo a b, residualSign (α z) pos) → (e : UnitFluxData α a b pos) →
      0 < flux α a b → u < v →
      (∀ i, ContDiffOn ℝ ∞ (f i) (Ioo a b ×ˢ Ioo u v)) →
      (∀ i, RealizesOn (F i) p (f i) (Ioo a b ×ˢ Ioo u v)) →
      RealizesOn A p (fun q => α q.1) (Ioo a b ×ˢ Ioo u v) →
      (∀ i q, q ∈ Ioo a b ×ˢ Ioo u v → |f i q| ≤ B i) →
      ∃ G : Set Plane, MeasurableSet G ∧ G ⊆ Ioo 0 (flux α a b) ×ˢ Ioo u v ∧
        ENNReal.ofReal (((flux α a b)*(v-u))/2) ≤ volume G ∧
        ∀ q ∈ G, ∀ i n m, n+m ≤ N →
          |mixedJet (fluxPush e.val.symm (f i)) n m q| ≤ C*B i/((flux α a b)^n*(v-u)^m) := by
  classical
  let J := fun j : PositiveJetIndex ι N => fluxJetGraph (F j.val.1) A j.val.2.1.val j.val.2.2.val
  obtain ⟨C,hC,hprep⟩ := preparation_flux_fixed_format hDD hCell hHardt hQE N (1/2)
    (by norm_num) J (fun j => fluxJetGraph_definable (hF j.val.1) hA _ _)
  refine ⟨C,hC,?_⟩
  intro p f B α a b u v pos hi hc hs e hell huv hsm hgraph ha hamp
  let Ω := Ioo a b ×ˢ Ioo u v
  let Ω' := Ioo 0 (flux α a b) ×ˢ Ioo u v
  let F' i := fluxPush e.val.symm (f i)
  let eq := fluxHomeomorph e
  have hSm := flux_inverse_smooth hi hc hs e
  have hmap (q : Plane) (hq : q∈Ω') : (e.val.symm q.1,q.2)∈Ω := by
    have h := e.val.map_target (show q.1∈e.val.target by rw [e.property.2.1]; exact hq.1)
    exact ⟨by simpa only [e.property.1] using h,hq.2⟩
  have hGsm (i : ι) : ContDiffOn ℝ ∞ (F' i) Ω' :=
    (hsm i).comp ((hSm.comp contDiff_fst.contDiffOn (fun _ hq => hq.1)).prodMk contDiff_snd.contDiffOn) hmap
  have hGamp (i : ι) (q : Plane) (hq : q∈Ω') : |F' i q| ≤ B i := hamp i _ (hmap q hq)
  have hGgraph (j : PositiveJetIndex ι N) (z : ℝ) (hz : z∈Ioo a b) (y : ℝ) (hy : y∈Ioo u v) (V : ℝ) :
      Sum.elim p ![z,y,V] ∈ J j ↔ V=positiveJet F' j ((eq ⟨z,hz⟩).val,y) := by
    have hsign (q : Plane) (hq : q∈Ω) : α q.1≠0 := unit_flux_nonzero (hs q.1 hq.1)
    have hreal := fluxJetGraph_realizes (isOpen_Ioo.prod isOpen_Ioo) (hgraph j.val.1) ha hsign
      j.val.2.1.val j.val.2.2.val (z,y) ⟨hz,hy⟩ V
    refine hreal.trans ?_
    have hPoint : ((eq ⟨z,hz⟩).val,y) ∈ Ω' := ⟨(eq ⟨z,hz⟩).property,hy⟩
    have hEq := actual_mixed_flux_jet hi hc hs e (f j.val.1) (hsm j.val.1) j.val.2.1.val j.val.2.2.val hPoint
    change mixedJet (F' j.val.1) j.val.2.1.val j.val.2.2.val ((eq ⟨z,hz⟩).val,y) =
      originalFluxJet α (f j.val.1) j.val.2.1.val j.val.2.2.val (e.val.symm ((eq ⟨z,hz⟩).val),y) at hEq
    have hId : e.val.symm ((eq ⟨z,hz⟩).val) = z := by
      rw [show (eq ⟨z,hz⟩).val = e.val z from fluxHomeomorph_apply e ⟨z,hz⟩]
      exact e.val.left_inv (by rw [e.property.1]; exact hz)
    rw [hId] at hEq
    unfold positiveJet
    rw [hEq]
  obtain ⟨G,hGm,hG,hBad,hJets⟩ := hprep p F' B a b 0 (flux α a b) u v eq hell huv hGsm hGamp hGgraph
  simp only [sub_zero] at hBad hJets
  refine ⟨G,hGm,hG,?_ ,hJets⟩
  have hVol : volume Ω' = ENNReal.ofReal ((flux α a b)*(v-u)) := by
    simp only [Ω',Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,sub_zero]
    rw [ENNReal.ofReal_mul hell.le]
  have hVFin : volume Ω' ≠ ⊤ := hVol ▸ ENNReal.ofReal_ne_top
  have hFin : volume G ≠ ⊤ := ne_top_of_le_ne_top hVFin (measure_mono hG)
  have hDiffFin : volume (Ω' \ G) ≠ ⊤ := ne_top_of_le_ne_top hVFin (measure_mono diff_subset)
  have hAdd := measure_diff_add_inter (μ := (volume : Measure Plane)) Ω' hGm
  rw [inter_eq_right.mpr hG] at hAdd
  have hside : 0 ≤ v-u := sub_nonneg.mpr huv.le
  have hSum : (volume (Ω' \ G)).toReal+(volume G).toReal = (flux α a b)*(v-u) := by
    rw [← ENNReal.toReal_add hDiffFin hFin,hAdd,hVol,ENNReal.toReal_ofReal (mul_nonneg hell.le hside)]
  have hB := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) hell.le) hside)] at hB
  apply (ENNReal.ofReal_le_iff_le_toReal hFin).2
  linarith only [hSum,hB]

private theorem measurable_image_nondegenerate {s : Set Coordinates} (hs : MeasurableSet s)
    {f : Coordinates → Coordinates} {L : Coordinates → Coordinates →L[ℝ] Coordinates}
    (hL : ∀ x∈s, HasFDerivAt f (L x) x) (hdet : ∀ x∈s, (L x).det≠0) :
    MeasurableSet (f '' s) := by
  obtain ⟨r,hr,_,hcover,hinj⟩ := exists_measurable_injective_partition_of_det_ne_zero f s hs L hL hdet
  have him (i : ℕ) : MeasurableSet (f '' r i) := by
    apply measurable_image_of_fderivWithin (f' := L) (hr i) ?_ (hinj i)
    intro x hx
    apply (hL x ?_).hasFDerivWithinAt
    rw [← hcover]
    exact mem_iUnion_of_mem i hx
  rw [← hcover,image_iUnion]
  exact MeasurableSet.iUnion him

/-- Det-and-multiplicity comparison on the prepared subset, in ordinary
physical plane area. -/
theorem prepared_collar_image_area {a b w : ℝ} {G : Set Coordinates}
    (hGm : MeasurableSet G) (hG : G ⊆ fluxRectangle a b w)
    (f : Coordinates → Coordinates) (J : Coordinates → Coordinates →L[ℝ] Coordinates)
    (hJ : ∀ p ∈ fluxRectangle a b w, HasFDerivAt f (J p) p)
    (hdet : ∀ p ∈ fluxRectangle a b w, (1/2 : ℝ) ≤ (J p).det)
    (N : ℕ) (hN : ∀ y, Finite {x | x ∈ fluxRectangle a b w ∧ f x=y} ∧
      Nat.card {x | x ∈ fluxRectangle a b w ∧ f x=y} ≤ N) :
    MeasurableSet ((MeasurableEquiv.finTwoArrow : Coordinates ≃ᵐ Plane) '' (f '' G)) ∧
      volume G ≤ (2*(N : ℝ≥0∞)) * volume ((MeasurableEquiv.finTwoArrow : Coordinates ≃ᵐ Plane) '' (f '' G)) := by
  have him := measurable_image_nondegenerate hGm (fun p hp => hJ p (hG hp))
    (fun p hp => (show 0 < (J p).det from lt_of_lt_of_le (by norm_num) (hdet p (hG hp))).ne')
  have hN' (y : Coordinates) : Finite {x | x ∈ G ∧ f x=y} ∧ Nat.card {x | x ∈ G ∧ f x=y} ≤ N := by
    let g : {x | x ∈ G ∧ f x=y} → {x | x ∈ fluxRectangle a b w ∧ f x=y} :=
      fun x => ⟨x.val,⟨hG x.property.1,x.property.2⟩⟩
    have hg : Function.Injective g := fun _ _ h => Subtype.ext
      (congrArg (fun u : {x | x ∈ fluxRectangle a b w ∧ f x=y} => u.val) h)
    haveI := (hN y).1
    haveI := Finite.of_injective g hg
    exact ⟨inferInstance,(Nat.card_le_card_of_injective _ hg).trans (hN y).2⟩
  have hlow := finite_multiplicity_measure_le volume f G (f '' G) hGm him
    (fun _ hp => mem_image_of_mem f hp) J (fun p hp => hJ p (hG hp)) (1/2) (by norm_num)
    (fun p hp => (hdet p (hG hp)).trans (le_abs_self _)) N hN'
  have hc : (N : ℝ≥0∞) / ENNReal.ofReal (1/2) = 2 * N := by
    have hd' : (ENNReal.ofReal (1/2))⁻¹ = 2 := by
      rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 1/2)]
      norm_num
    rw [div_eq_mul_inv, hd', mul_comm]
  rw [hc] at hlow
  let pl : Coordinates ≃ᵐ Plane := MeasurableEquiv.finTwoArrow
  have hM := pl.measurableEmbedding.measurableSet_image.mpr him
  refine ⟨hM,?_⟩
  have hV := (volume_preserving_finTwoArrow ℝ).measure_preimage hM.nullMeasurableSet
  change volume (pl ⁻¹' (pl '' (f '' G))) = volume (pl '' (f '' G)) at hV
  rw [preimage_image_eq _ pl.injective] at hV
  exact hV ▸ hlow

end

end PaperI.CommonNullAssignment
