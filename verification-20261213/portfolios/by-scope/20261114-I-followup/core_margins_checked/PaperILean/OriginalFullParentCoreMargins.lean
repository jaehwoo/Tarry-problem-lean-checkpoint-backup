import PaperILean.OriginalFullParentCore
import PaperILean.OriginalStoppedParameterOrder

/-! Move from the explicitly safe model-box tests to preannounced wider
outer thresholds, preserving the original equations and normalized pivots. -/

noncomputable section
namespace PaperI.FullParentCore
open Set MeasureTheory FirstOrder
open scoped Matrix ENNReal Classical
open PaperI.BoundedCharacteristic
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

structure CoreWindowSlack (Ws Wo : CoreOuterThresholds) (ε : ℝ) (scale : Fin 3 → ℝ) : Prop where
  defect : Ws.defect+ε≤Wo.defect
  slope : Ws.slope+ε≤Wo.slope
  pivot : Wo.pivot+ε≤Ws.pivot
  center : Ws.center+ε≤Wo.center
  matrix : Ws.matrix+ε≤Wo.matrix
  stop : Ws.stop+ε≤Wo.stop
  additionalStop : Wo.additionalStop+ε≤Ws.additionalStop
  determinant : Ws.determinant=Wo.determinant
  scalePositive : ∀ i, 0<scale i
  singularLow : ∀ i, Wo.lo i+ε*scale i≤Ws.lo i
  singularHigh : ∀ i, Ws.hi i+ε*scale i≤Wo.hi i

theorem coreOuterFrame_preannounced_margin {k : ℕ} {F : CoefficientSpace k} {n : ℕ}
    {q : PhysicalSpace} {C : PositiveFrame} {H ε : ℝ} {Ws Wo : CoreOuterThresholds} {scale : Fin 3 → ℝ}
    (hε : 0<ε) (h : CoreWindowSlack Ws Wo ε scale) (hP : 0<Ws.stop) (hS : 0≤Wo.additionalStop)
    {g : Fin 6 → ℝ} (hg : CoreOuterFrame F n q C Ws H g) : CoreOuterFrame F n q C Wo H g := by
  let J := originalUpperCoefficientPullback F g
  let p := originalModelBoxPhysicalCenter q C g
  let B := originalModelBoxPhysicalFrame C g
  obtain ⟨hr,hs,hn,hm,⟨D,hD,hDef⟩,hc,hA,hdet,⟨e,he,h01,h12,hsv⟩,hStop,hExtra⟩ := hg
  have hwp : Wo.pivot≤Ws.pivot := by linarith only [h.pivot,hε]
  have hS' : Wo.additionalStop≤Ws.additionalStop := by linarith only [h.additionalStop,hε]
  have hInv := original_augmentedTranslationStopped_mono hP (show Ws.stop≤Wo.stop by linarith only [h.stop,hε])
    (J,p,B.val) hStop
  refine ⟨hr,hs.trans (by linarith only [h.slope,hε]),hwp.trans hn,?_,
    ⟨D,hD,hDef.trans (by linarith only [h.defect,hε])⟩,hc.trans (by linarith only [h.center,hε]),
    hA.trans (by linarith only [h.matrix,hε]),hdet.trans h.determinant,⟨e,he,h01,h12,?_⟩,hInv,?_⟩
  · exact (mul_le_mul_of_nonneg_right hwp (abs_nonneg _)).trans hm
  · intro i
    have hLow := h.singularLow i
    have hUp := h.singularHigh i
    have hε' := mul_pos hε (h.scalePositive i)
    exact ⟨(show Wo.lo i≤Ws.lo i by linarith only [hLow,hε']).trans (hsv i).1,
      (hsv i).2.trans (by linarith only [hUp,hε'])⟩
  · intro u
    have hw := (sq_le_sq₀ hS (hS.trans hS')).mpr hS'
    exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans (hExtra u)

theorem HasLiftedACBuffer.enlarge {S E E' : Set (Fin 6 → ℝ)} {p : Fin 6 → ℝ} {M : ℝ}
    (hEE' : E⊆E') (h : HasLiftedACBuffer S E p M) : HasLiftedACBuffer S E' p M := by
  intro T v hT hZ hc hAC hv hOut
  have hOut' : v T ∉ E := fun h => hOut (hEE' h)
  have hl := h T v hT hZ hc hAC hv hOut'
  have hTime : liftedExitTime E T v≤liftedExitTime E' T v := by
    unfold liftedExitTime
    apply le_csInf (show (Icc (0:ℝ) T ∩ v ⁻¹' E'ᶜ).Nonempty from ⟨T,⟨⟨hT,le_rfl⟩,hOut⟩⟩)
    intro t ht
    exact csInf_le ⟨0,fun r (hr : r ∈ Icc (0:ℝ) T ∩ v ⁻¹' Eᶜ) => hr.1.1⟩
      (show t ∈ Icc (0:ℝ) T ∩ v ⁻¹' Eᶜ from ⟨ht.1,fun h => ht.2 (hEE' h)⟩)
  exact hl.trans (lintegral_mono_set (Ioc_subset_Ioc_right hTime))

theorem anchoredOuterBoxCertificate_enlarge {k : ℕ} {D : CoreModelDatum k} {F : CoefficientSpace k} {n : ℕ}
    {q : PhysicalSpace} {C : PositiveFrame} {H M ε : ℝ} {Ws Wo : CoreOuterThresholds}
    {g : Fin 6 → ℝ} {scale : Fin 3 → ℝ}
    (hε : 0<ε) (h : CoreWindowSlack Ws Wo ε scale) (hP : 0<Ws.stop) (hS : 0≤Wo.additionalStop)
    (hg : anchoredOuterBoxCertificate D F n q C Ws H M g) : anchoredOuterBoxCertificate D F n q C Wo H M g := by
  intro p hp
  obtain ⟨u,hu,hf⟩ := hg p hp
  exact ⟨u,hu,coreOuterFrame_preannounced_margin hε h hP hS hf⟩

theorem projectionFiber_quantifiedCore_eq_anchors {k : ℕ} {n : ℕ} {q : PhysicalSpace} {C : PositiveFrame}
    {H M δ ε : ℝ} {Ws Wo : CoreOuterThresholds} {S : Set ((MonomialIndex k ⊕ Fin 6) → ℝ)}
    {scale : Fin 3 → ℝ}
    (F : CoefficientSpace k) (hε : 0<ε) (h : CoreWindowSlack Ws Wo ε scale) (hP : 0<Ws.stop) (hS : 0≤Wo.additionalStop)
    (hcert : ∀ g, Sum.elim F g ∈ S → ∀ D : CoreModelDatum k, CoreInnerModelAt D F n H δ g →
      anchoredOuterBoxCertificate D F n q C Ws H M g) :
    projectionFiber (projectionDomain (quantifiedCoreRelation n q C Wo H M δ S)) F =
      {g | Sum.elim F g ∈ S ∧ ∃ D, CoreInnerModelAt D F n H δ g} :=
  quantifiedCore_fiber_eq n q C Wo H M δ S F (fun g hg D hd =>
    anchoredOuterBoxCertificate_enlarge hε h hP hS (hcert g hg D hd))

theorem original_core_box_strict_margin {k : ℕ} {F : CoefficientSpace k} {n : ℕ}
    {q : PhysicalSpace} {C : PositiveFrame} {H ε : ℝ} {Ws Wo : CoreOuterThresholds}
    {scale : Fin 3 → ℝ} (hε : 0<ε) (h : CoreWindowSlack Ws Wo ε scale) {g : Fin 6 → ℝ}
    (hg : CoreOuterFrame F n q C Ws H g) :
    let J := originalUpperCoefficientPullback F g
    let B := originalModelBoxPhysicalFrame C g
    |g 3| < Wo.slope ∧ Wo.pivot < |originalNormalPhase J (n+1) 0| ∧
    (∃ D : CoreModelDatum k, D.conditioned n H ∧ coefficientEuclideanNorm (J-D.phase)<Wo.defect) ∧
    physicalEuclideanNorm (originalModelBoxPhysicalCenter q C g)<Wo.center ∧ matrixFullHSNorm B.val<Wo.matrix ∧
    (∃ e : Fin 3 → ℝ, HasFrameSingularValues B e ∧ e 0≤e 1 ∧ e 1≤e 2 ∧
      ∀ i, Wo.lo i<e i ∧ e i<Wo.hi i) := by
  obtain ⟨_,hs,hn,_,⟨D,hD,hDef⟩,hc,hA,_,⟨e,he,h01,h12,hsv⟩,_,_⟩ := hg
  dsimp only
  refine ⟨hs.trans_lt (by linarith only [h.slope,hε]),(by linarith only [h.pivot,hε,hn]),
    ⟨D,hD,hDef.trans_lt (by linarith only [h.defect,hε])⟩,hc.trans_lt (by linarith only [h.center,hε]),
    hA.trans_lt (by linarith only [h.matrix,hε]),e,he,h01,h12,?_⟩
  intro i
  have hLow := h.singularLow i
  have hHigh := h.singularHigh i
  have hε' := mul_pos hε (h.scalePositive i)
  exact ⟨(show Wo.lo i<Ws.lo i by linarith only [hLow,hε']).trans_le (hsv i).1,
    (hsv i).2.trans_lt (by linarith only [hHigh,hε'])⟩

end PaperI.FullParentCore
