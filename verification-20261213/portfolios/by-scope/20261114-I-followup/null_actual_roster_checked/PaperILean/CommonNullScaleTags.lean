import PaperILean.CommonNullOriginalCapFamily
import PaperILean.CommonNullCanonicalRoute
import PaperILean.CommonNullRibbonPrepared

/-! The four geometric assignments use one measured branch and scale tag
for each actual cell, with the exact open-interval loft and flux. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

abbrev CapTuple := ℝ × ℝ × ℝ × ℝ × ℝ

def capTagLong (t : CapTuple) : ℝ := t.2.2.2.1
def capTagWide (t : CapTuple) : ℝ := t.2.2.2.2

def certifiedScaleTag (r : CertificateRoute) (H w m ell h narrowW : ℝ) (cap : CapTuple) : ℝ × ℝ :=
  match r with
  | .cap => (capTagLong cap,capTagWide cap)
  | .transverseCollar => (roundedDyadicScale (max m ell),roundedDyadicScale m)
  | .verticalRibbon => (lowerDyadicScale H,lowerDyadicScale narrowW)
  | .moderateRibbon => (lowerDyadicScale (geomLength w H h),lowerDyadicScale (geomWidth w H h))

theorem certifiedScaleTag_borel {α : Type} [MeasurableSpace α]
    (route : α → CertificateRoute) (hr : ∀ x,MeasurableSet {p | route p=x})
    (H w ell h : α → ℝ) (hH : Measurable H) (hw : Measurable w) (he : Measurable ell) (hh : Measurable h)
    (m narrowW : ℝ) (cap : α → CapTuple) (hc : Measurable cap) :
    Measurable (fun p => certifiedScaleTag (route p) (H p) (w p) m (ell p) (h p) narrowW (cap p)) := by
  classical
  have hL : Measurable (fun p => geomLength (w p) (H p) (h p)) := hw.max (hH.max (hh.mul hH))
  have hW : Measurable (fun p => geomWidth (w p) (H p) (h p)) := (hw.mul hH).div hL
  have hCapL : Measurable (capTagLong ∘ cap) := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc)))
  have hCapW : Measurable (capTagWide ∘ cap) := measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hc)))
  have hM := ((lowerDyadicScale_measurable.comp hL).prodMk (lowerDyadicScale_measurable.comp hW))
  have hN : Measurable (fun p => (lowerDyadicScale (H p),lowerDyadicScale narrowW)) :=
    (lowerDyadicScale_measurable.comp hH).prodMk measurable_const
  have hTr : Measurable (fun p => (roundedDyadicScale (max m (ell p)),roundedDyadicScale m)) :=
    (roundedDyadicScale_measurable.comp (measurable_const.max he)).prodMk measurable_const
  have hC := hCapL.prodMk hCapW
  let sC := {p | route p=CertificateRoute.cap}
  let sT := {p | route p=CertificateRoute.transverseCollar}
  let sR := {p | route p=CertificateRoute.verticalRibbon}
  let output := sC.piecewise (fun p => (capTagLong (cap p),capTagWide (cap p)))
    (sT.piecewise (fun p => (roundedDyadicScale (max m (ell p)),roundedDyadicScale m))
      (sR.piecewise (fun p => (lowerDyadicScale (H p),lowerDyadicScale narrowW))
        (fun p => (lowerDyadicScale (geomLength (w p) (H p) (h p)),lowerDyadicScale (geomWidth (w p) (H p) (h p))))))
  have h : Measurable output := Measurable.piecewise (hr .cap) hC
    (Measurable.piecewise (hr .transverseCollar) hTr (Measurable.piecewise (hr .verticalRibbon) hN hM))
  convert h using 1
  funext p
  cases e : route p <;> simp [certifiedScaleTag,Set.piecewise,output,sC,sT,sR,e]

theorem exact_signed_flux_of_borel_residual {a b : ℝ} {f g : ℝ → ℝ} (hab : a≤b)
    (h : EqOn f g (Ioo a b)) : flux f a b=flux g a b := by
  unfold flux
  apply intervalIntegral.integral_congr_ae_restrict
  change ∀ᵐ x ∂volume.restrict (uIoc a b), |f x|=|g x|
  rw [uIoc_of_le hab,← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall fun x hx => congrArg abs (h hx)

theorem narrow_geometry_exact_scales {w a b : ℝ} (hw : 0<w) (ht : w≤b-a) :
    geomLength w (b-a) (1/2)=b-a ∧ geomWidth w (b-a) (1/2)=w := by
  have hH : 0<b-a := hw.trans_le ht
  have hGeom : geomLength w (b-a) (1/2)=b-a := by
    unfold geomLength
    rw [max_eq_left (show (1/2:ℝ)*(b-a)≤b-a by linarith),max_eq_right ht]
  refine ⟨hGeom,?_⟩
  unfold geomWidth
  rw [hGeom,mul_div_cancel_right₀ _ hH.ne']

theorem ribbon_certificate_scale_agreement {ι : Type} [DecidableEq ι]
    {P A a b w h cP Λ : ℝ} {e N : ℕ} {l r : ℝ → ℝ} {core E : Set Plane} {c d : Plane → ℝ}
    {labels : Finset ι} {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    (M : ModerateCertificate P e N A a b w h cP Λ l r core E c d labels rep fixed) :
    (M.L,M.W) = (lowerDyadicScale (geomLength w (b-a) h),lowerDyadicScale (geomWidth w (b-a) h)) := by
  rw [lowerDyadicScale_of_window M.long_dyadic,lowerDyadicScale_of_window M.short_dyadic]

end

end PaperI.CommonNullAssignment
