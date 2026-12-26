import ThinPivotNullGraph
import PaperILean.OriginalFullParentCoreAssembly
import PaperILean.OriginalNormalGraphSmooth
import PaperILean.Nov18CollarGoodEndpoint

/-! Smoothness of a continuous selected null direction on an open sheet.
The denominator below is twice the mixed curvature at the reference
point. The argument also covers vanishing graphYY. -/
noncomputable section
namespace PaperI.Incidence
open PaperII.QuarticConnection CollarH3 Filter Set Topology
open scoped ContDiff

variable {p : Plane}

private theorem smooth_nonzero_of_sq {f : Plane → ℝ} (hc : ContinuousAt f p)
    (hn : f p ≠ 0) (hs : ContDiffAt ℝ ∞ (fun x => (f x)^2) p) : ContDiffAt ℝ ∞ f p := by
  have hr := hs.sqrt (pow_ne_zero 2 hn)
  rcases lt_or_gt_of_ne hn with h|h
  · apply hr.neg.congr_of_eventuallyEq
    filter_upwards [hc.eventually_lt continuousAt_const h] with x hx
    change f x = -Real.sqrt ((f x)^2)
    rw [Real.sqrt_sq_eq_abs,abs_of_neg hx,neg_neg]
  · apply hr.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt hc h] with x hx
    exact (Real.sqrt_sq hx.le).symm

private theorem quadratic_identity {a b c d : ℝ} (h : c + 2*d*b + d^2*a = 0) :
    (b + d*a)^2 = b^2 - a*c := by
  linear_combination a*h

private theorem shift_identity {a b c d t : ℝ} (h : c + 2*d*b + d^2*a = 0)
    (hn : b+d*a+(b+t*a) ≠ 0) :
    d = t - (c+2*t*b+t^2*a)/(b+d*a+(b+t*a)) := by
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,div_eq_iff hn]
  linear_combination h

private theorem smooth_quadratic {A B C d : Plane → ℝ}
    (ha : ContDiffAt ℝ ∞ A p) (hb : ContDiffAt ℝ ∞ B p) (hc : ContDiffAt ℝ ∞ C p)
    (hd : ContinuousAt d p) (hn : B p + d p*A p ≠ 0)
    (hr : ∀ᶠ x in 𝓝 p, C x + 2*d x*B x + (d x)^2*A x = 0) :
    ContDiffAt ℝ ∞ d p := by
  let m := fun x => B x + d x*A x
  have hm : ContDiffAt ℝ ∞ m p := by
    apply smooth_nonzero_of_sq (hb.continuousAt.add (hd.mul ha.continuousAt)) hn
    apply ((hb.pow 2).sub (ha.mul hc)).congr_of_eventuallyEq
    filter_upwards [hr] with x hx
    exact quadratic_identity hx
  let t := d p
  have hs : ContDiffAt ℝ ∞ (fun x => m x + (B x + t*A x)) p :=
    hm.add (hb.add (contDiffAt_const.mul ha))
  have h0 : m p + (B p + t*A p) ≠ 0 := by
    change m p + m p ≠ 0
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hn
  have hu : ContDiffAt ℝ ∞ (fun x => C x + 2*t*B x + t^2*A x) p :=
    (hc.add (contDiffAt_const.mul hb)).add (contDiffAt_const.mul ha)
  apply (contDiffAt_const (c:=t) |>.sub (hu.div hs h0)).congr_of_eventuallyEq
  filter_upwards [hr,hs.continuousAt.eventually_ne h0] with x hx he
  exact shift_identity hx he

private theorem smooth_partial {c : Plane → ℝ} (hc : ContDiffAt ℝ ∞ c p) (v : Plane) :
    ContDiffAt ℝ ∞ (graphPartial c v) p :=
  (hc.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem sheet_slope_smooth {k m pp sp : ℕ} {P : ℝ} {F : CoefficientSpace k}
    {E : Set Plane} {c d : Plane → ℝ}
    (hP : 0 < P) (hs : NullSheetData m F E c d P pp sp) (hd : ContinuousOn d E) :
    ContDiffOn ℝ ∞ d E := by
  intro p hp
  have he := hs.openE.mem_nhds hp
  have hc := hs.smooth.contDiffAt he
  have hy : ContDiffAt ℝ ∞ (graphY c) p := smooth_partial hc _
  have hz : ContDiffAt ℝ ∞ (graphZ c) p := smooth_partial hc _
  have hm : mixedCurvature c d p ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity) (hs.mixed_lower p hp))
  have hq : ∀ᶠ x in 𝓝 p, graphZZ c x + 2*d x*graphYZ c x + (d x)^2*graphYY c x = 0 :=
    (hs.openE.eventually_mem hp).mono hs.null
  exact (smooth_quadratic (A:=graphYY c) (B:=graphYZ c) (C:=graphZZ c)
    (smooth_partial hy _) (smooth_partial hy _) (smooth_partial hz _)
    (hd.continuousAt he) hm hq).contDiffWithinAt

theorem sheet_rate_smooth {k m pp sp : ℕ} {P : ℝ} {F : CoefficientSpace k}
    {E : Set Plane} {c d : Plane → ℝ}
    (hP : 0 < P) (hs : NullSheetData m F E c d P pp sp) (hd : ContinuousOn d E) :
    ContDiffOn ℝ ∞ (nullRate d) E := by
  intro p hp
  have h := (sheet_slope_smooth hP hs hd).contDiffAt (hs.openE.mem_nhds hp)
  have hu : ContDiffAt ℝ ∞ (fun x => (d x,(1:ℝ))) p := h.prodMk contDiffAt_const
  exact ((h.fderiv_right (m:=∞) (by simp)).clm_apply hu).contDiffWithinAt

#print axioms sheet_slope_smooth
#print axioms sheet_rate_smooth
end PaperI.Incidence
