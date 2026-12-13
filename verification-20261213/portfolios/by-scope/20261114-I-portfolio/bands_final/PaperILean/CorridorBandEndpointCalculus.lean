import PaperILean.CorridorBandGeometry
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Topology.Order.Monotone
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Compact endpoint extensions and absolutely continuous side paths of the
actual open graph cells. -/

namespace PaperI.CorridorBands

open Set Filter MeasureTheory
open scoped Topology
open PaperI.BoundedCharacteristic

noncomputable section

theorem extendFrom_Ioo_continuousOn_Icc_of_bounded_monotone {f : ℝ → ℝ} {a b T : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Ioo a b)) (hbound : ∀ z ∈ Ioo a b, |f z| ≤ T)
    (hmon : MonotoneOn f (Ioo a b) ∨ AntitoneOn f (Ioo a b)) :
    ContinuousOn (extendFrom (Ioo a b) f) (Icc a b) := by
  have he : (Ioo a b).Nonempty := nonempty_Ioo.mpr hab
  have hlo : BddBelow (f '' Ioo a b) := ⟨-T, by
    rintro _ ⟨x,hx,rfl⟩
    exact (abs_le.mp (hbound x hx)).1⟩
  have hhi : BddAbove (f '' Ioo a b) := ⟨T, by
    rintro _ ⟨x,hx,rfl⟩
    exact (abs_le.mp (hbound x hx)).2⟩
  rcases hmon with hm | hm
  · exact continuousOn_Icc_extendFrom_Ioo hab.ne hcont
      (hm.tendsto_nhdsWithin_Ioo_right he hlo) (hm.tendsto_nhdsWithin_Ioo_left he hhi)
  · exact continuousOn_Icc_extendFrom_Ioo hab.ne hcont
      (hm.tendsto_nhdsWithin_Ioo_right he hhi) (hm.tendsto_nhdsWithin_Ioo_left he hlo)

theorem interval_derivative_realize_of_extension {f g : ℝ → ℝ} {a b x m : ℝ}
    (he : EqOn f g (Ioo a b)) (hx : x ∈ Ioo a b) (hg : HasDerivAt g m x) :
    HasDerivAt f m x := by
  have h : f =ᶠ[𝓝 x] g := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    exact he ht
  exact hg.congr_of_eventuallyEq h

theorem intervalIntegrable_deriv_of_one_sign {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hsign : (∀ t ∈ Ioo a b, 0 ≤ f' t) ∨ (∀ t ∈ Ioo a b, f' t ≤ 0)) :
    IntervalIntegrable f' volume a b := by
  rcases hsign with hs | hs
  · exact intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (by simpa only [uIcc_of_le hab] using hcont)
      (by simpa only [min_eq_left hab,max_eq_right hab] using hderiv)
      (by simpa only [min_eq_left hab,max_eq_right hab] using hs)
  · have hi : IntervalIntegrable (fun t => -f' t) volume a b :=
      intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun t => -f t)
        (by simpa only [uIcc_of_le hab] using hcont.neg)
        (by simpa only [min_eq_left hab,max_eq_right hab] using fun t ht => (hderiv t ht).neg)
        (by simpa only [min_eq_left hab,max_eq_right hab] using fun t ht => neg_nonneg.mpr (hs t ht))
    have hn := hi.neg
    change IntervalIntegrable (fun t => -(-f' t)) volume a b at hn
    simpa only [neg_neg] using hn

theorem integral_abs_deriv_eq_abs_sub_of_one_sign {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hsign : (∀ t ∈ Ioo a b, 0 ≤ f' t) ∨ (∀ t ∈ Ioo a b, f' t ≤ 0)) :
    (∫ t in a..b, |f' t|) = |f b - f a| := by
  have hi := intervalIntegrable_deriv_of_one_sign hab hcont hderiv hsign
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hi
  have aeOn {p : ℝ → Prop} (hp : ∀ x ∈ Ioo a b, p x) : ∀ᵐ x ∂volume.restrict (uIoc a b), p x := by
    rw [uIoc_of_le hab,← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall hp
  have hn := intervalIntegral.integral_nonneg hab (f := fun t => |f' t|) (μ := volume)
    (fun _ _ => abs_nonneg _)
  rcases hsign with hs | hs
  · have he : (∫ t in a..b, |f' t|) = ∫ t in a..b, f' t :=
      intervalIntegral.integral_congr_ae_restrict (aeOn (fun t ht => abs_of_nonneg (hs t ht)))
    rw [hFTC] at he
    rw [abs_of_nonneg (he ▸ hn)]
    exact he
  · have he : (∫ t in a..b, |f' t|) = ∫ t in a..b, -f' t :=
      intervalIntegral.integral_congr_ae_restrict (aeOn (fun t ht => abs_of_nonpos (hs t ht)))
    rw [intervalIntegral.integral_neg,hFTC] at he
    rw [abs_of_nonpos (neg_nonneg.mp (he ▸ hn))]
    exact he

theorem acPath_corridorSide {a b : ℝ} {f f' : ℝ → ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hfi : IntervalIntegrable f' volume a b) :
    ACPath (corridorSide a f) (b-a) := by
  have htranslated : IntervalIntegrable (fun t => f' (a+t)) volume 0 (b-a) := by
    convert hfi.comp_add_left a using 1
    all_goals ring
  have hnon (t : ℝ) : 0 ≤ |f' (a+t)| + 1 := by positivity
  refine ⟨fun t => |f' (a+t)| + 1, htranslated.abs.add (continuous_const.intervalIntegrable _ _),hnon,?_⟩
  intro s hs t ht hst
  have hs' : a+s ∈ Icc a b := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have ht' : a+t ∈ Icc a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hst' : a+s ≤ a+t := add_le_add_left hst _
  have hsub : Icc (a+s) (a+t) ⊆ Icc a b := Icc_subset_Icc hs'.1 ht'.2
  have hi : IntervalIntegrable f' volume (a+s) (a+t) :=
    hfi.mono_set (by simpa only [uIcc_of_le hab,uIcc_of_le hst'] using hsub)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst' (hcont.mono hsub)
    (fun z hz => hderiv z ⟨hs'.1.trans_lt hz.1,hz.2.trans_le ht'.2⟩) hi
  have hint := intervalIntegral.abs_integral_le_integral_abs (f := f') (μ := volume) hst'
  rw [hFTC] at hint
  have hshift : (∫ z in (a+s)..(a+t), |f' z|) = ∫ u in s..t, |f' (a+u)| := by
    simpa only [add_comm] using
      (intervalIntegral.integral_comp_add_left (f := fun z => |f' z|) (a := s) (b := t) a).symm
  rw [hshift] at hint
  rw [intervalIntegral.integral_add (htranslated.abs.mono_set (by
    rw [uIcc_of_le hst,uIcc_of_le (sub_nonneg.mpr hab)]
    exact Icc_subset_Icc hs.1 ht.2)) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  change max |f (a+s)-f (a+t)| |(a+s)-(a+t)| ≤ _
  rw [abs_sub_comm (f (a+s)),abs_sub_comm (a+s),abs_of_nonneg (sub_nonneg.mpr hst')]
  have hn : 0 ≤ ∫ u in s..t, |f' (a+u)| :=
    intervalIntegral.integral_nonneg hst (fun _ _ => abs_nonneg _)
  apply max_le
  · simpa only [smul_eq_mul,mul_one] using hint.trans (le_add_of_nonneg_right (sub_nonneg.mpr hst))
  · simp only [smul_eq_mul,mul_one]
    linarith

theorem corridorSide_deriv {a b t : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z) (ht : t ∈ Ioo 0 (b-a)) :
    HasDerivAt (corridorSide a f) (f' (a+t),1) t := by
  have ht' : a+t ∈ Ioo a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hshift : HasDerivAt (fun x : ℝ => a+x) 1 t := (hasDerivAt_id t).const_add a
  have hc := (hderiv _ ht').comp t hshift
  simpa only [corridorSide,Function.comp_def,mul_one] using hc.prodMk hshift

theorem corridorEnd_coframeSpeed (d : Plane → ℝ) (z l t : ℝ) :
    coframeSpeed d (corridorEnd z l) t = 1 := by
  have h : HasDerivAt (corridorEnd z l) (1,0) t :=
    ((hasDerivAt_id t).const_add l).prodMk (hasDerivAt_const _ _)
  simp [coframeSpeed,h.deriv]

theorem corridorEnd_acPath (z l T : ℝ) : ACPath (corridorEnd z l) T := by
  refine lipschitz_acPath ⟨1,?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a _ b _
  simp only [NNReal.coe_one,one_mul,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg),corridorEnd]
  exact le_of_eq (by rw [Real.dist_eq,Real.dist_eq]; congr 1; ring)

end

end PaperI.CorridorBands
