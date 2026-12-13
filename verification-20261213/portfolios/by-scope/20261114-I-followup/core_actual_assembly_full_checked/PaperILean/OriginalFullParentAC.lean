import PaperILean.BoundedCharacteristicBuffer
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Fundamental theorem for the inherited integrable-majorant AC paths.
The proof uses the Stieltjes measures of two monotone functions. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
open PaperI.BoundedCharacteristic

def scalarACMajorant (f : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 T ∧ (∀ r, 0 ≤ g r) ∧
    ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t → |f t-f s| ≤ ∫ r in s..t, g r

theorem path_coordinate_majorant {p : ℝ → Plane} {T : ℝ} (hp : ACPath p T) :
    scalarACMajorant (fun t => (p t).1) T ∧ scalarACMajorant (fun t => (p t).2) T := by
  obtain ⟨g,hg,hn,h⟩ := hp
  constructor
  · refine ⟨g,hg,hn,fun s hs t ht hst => ?_⟩
    exact (by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,abs_sub_comm (p s).1]; exact le_max_left .. : _ ≤ dist (p s) (p t)).trans
      (h s hs t ht hst)
  · refine ⟨g,hg,hn,fun s hs t ht hst => ?_⟩
    exact (by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,abs_sub_comm (p s).2]; exact le_max_right .. : _ ≤ dist (p s) (p t)).trans
      (h s hs t ht hst)

theorem scalar_ac_stieltjes (f g : ℝ → ℝ) (hg : Integrable g) (hgn : ∀ t, 0 ≤ g t)
    (h : ∀ s t : ℝ, s ≤ t → |f t-f s| ≤ ∫ r in s..t, g r) :
    (∀ᵐ r ∂(volume : Measure ℝ), DifferentiableAt ℝ f r) ∧
    ∀ s t : ℝ, s ≤ t → IntervalIntegrable (deriv f) volume s t ∧
      (∫ r in s..t, deriv f r) = f t-f s := by
  let G := fun t : ℝ => ∫ r in (0:ℝ)..t, g r
  have hG (s t : ℝ) : G t-G s = ∫ r in s..t, g r := by
    have he := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (a := 0) (b := s))
      (hg.intervalIntegrable (a := s) (b := t))
    change G s + (∫ r in s..t, g r) = G t at he
    linarith
  have hGc : Continuous G := intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable) 0
  have hf : Continuous f := by
    apply Metric.continuous_iff.mpr
    intro s e he
    obtain ⟨r,hr,hnear⟩ := Metric.continuous_iff.mp hGc s e he
    refine ⟨r,hr,fun t ht => ?_⟩
    have hdist : dist (f t) (f s) ≤ dist (G t) (G s) := by
      rw [Real.dist_eq,Real.dist_eq]
      rcases le_total s t with hst | hts
      · exact (h s t hst).trans (hG s t ▸ le_abs_self (G t-G s))
      · rw [abs_sub_comm (f t),abs_sub_comm (G t)]
        exact (h t s hts).trans (hG t s ▸ le_abs_self (G s-G t))
    exact hdist.trans_lt (hnear t ht)
  have hmonoP : Monotone (fun t => G t+f t) := by
    intro s t hst
    have hh := (neg_abs_le (f t-f s)).trans' (neg_le_neg (h s t hst))
    rw [← hG s t] at hh
    change G s+f s ≤ G t+f t
    linarith
  have hmonoN : Monotone (fun t => G t-f t) := by
    intro s t hst
    have hh := (le_abs_self (f t-f s)).trans (h s t hst)
    rw [← hG s t] at hh
    change G s-f s ≤ G t-f t
    linarith
  let P : StieltjesFunction := ⟨fun t => G t+f t, hmonoP, fun t => (hGc.add hf).continuousAt.continuousWithinAt⟩
  let N : StieltjesFunction := ⟨fun t => G t-f t, hmonoN, fun t => (hGc.sub hf).continuousAt.continuousWithinAt⟩
  have hsum : P.measure+N.measure = volume.withDensity (fun t => ENNReal.ofReal (2*g t)) := by
    apply Measure.ext_of_Ioc'
    · intro s t _
      simp [StieltjesFunction.measure_Ioc]
    intro s t hst
    simp only [Measure.coe_add, Pi.add_apply, StieltjesFunction.measure_Ioc]
    rw [withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hmonoP hst.le)) (sub_nonneg.mpr (hmonoN hst.le))]
      congr 1
      have he : ∫ x in Ioc s t, 2*g x = 2*(G t-G s) := by
        rw [integral_const_mul, hG, intervalIntegral.integral_of_le hst.le]
      rw [he]
      dsimp [P,N]
      ring
    · exact (hg.const_mul _).integrableOn
    · exact ae_of_all _ (fun t => mul_nonneg (by norm_num) (hgn t))
  have hac : P.measure+N.measure ≪ (volume : Measure ℝ) := hsum ▸ withDensity_absolutelyContinuous _ _
  have hPac : P.measure ≪ (volume : Measure ℝ) := (Measure.AbsolutelyContinuous.add_left_iff.mp hac).1
  have hNac : N.measure ≪ (volume : Measure ℝ) := (Measure.AbsolutelyContinuous.add_left_iff.mp hac).2
  have hfEq : f = (fun t => (P t-N t)/2) := by
    funext t
    dsimp [P,N]
    ring
  apply And.intro
  · filter_upwards [P.ae_hasDerivAt,N.ae_hasDerivAt] with t hp hn
    rw [hfEq]
    exact ((hp.sub hn).div_const _).differentiableAt
  · intro s t hst
    let p' := fun r => (Measure.rnDeriv P.measure (volume : Measure ℝ) r).toReal
    let n' := fun r => (Measure.rnDeriv N.measure (volume : Measure ℝ) r).toReal
    have hpInt : IntervalIntegrable p' volume s t := by
      rw [intervalIntegrable_iff,uIoc_of_le hst]
      exact Measure.integrableOn_toReal_rnDeriv (by rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top)
    have hnInt : IntervalIntegrable n' volume s t := by
      rw [intervalIntegrable_iff,uIoc_of_le hst]
      exact Measure.integrableOn_toReal_rnDeriv (by rw [StieltjesFunction.measure_Ioc]; exact ENNReal.ofReal_ne_top)
    have hpI : ∫ r in s..t, p' r = P t-P s := by
      rw [intervalIntegral.integral_of_le hst]
      unfold p'
      rw [Measure.setIntegral_toReal_rnDeriv' hPac measurableSet_Ioc, measureReal_def, P.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hmonoP hst))]
    have hnI : ∫ r in s..t, n' r = N t-N s := by
      rw [intervalIntegral.integral_of_le hst]
      unfold n'
      rw [Measure.setIntegral_toReal_rnDeriv' hNac measurableSet_Ioc, measureReal_def, N.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hmonoN hst))]
    have hder : deriv f =ᵐ[(volume : Measure ℝ)] (fun r => (p' r-n' r)/2) := by
      filter_upwards [P.ae_hasDerivAt,N.ae_hasDerivAt] with r hp hn
      rw [hfEq]
      exact ((hp.sub hn).div_const _).deriv
    have he := hder.filter_mono (ae_restrict_le (s := uIoc s t))
    refine ⟨((hpInt.sub hnInt).div_const _).congr he.symm,?_⟩
    calc
      _ = ∫ r in s..t, (p' r-n' r)/2 := intervalIntegral.integral_congr_ae (by
        rw [← ae_restrict_iff' measurableSet_uIoc]
        exact he)
      _ = _ := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hpInt hnInt, hpI, hnI]
        dsimp [P,N]
        ring

theorem scalar_AC_fundamental {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h : scalarACMajorant f T) :
    (∀ᵐ r ∂volume.restrict (Ioo 0 T), DifferentiableAt ℝ f r) ∧
    IntervalIntegrable (deriv f) volume 0 T ∧ (∫ r in (0:ℝ)..T, deriv f r) = f T-f 0 := by
  obtain ⟨g,hg,hgn,hm⟩ := h
  let F := fun t => f (min T (max 0 t))
  let G := (Ioc (0:ℝ) T).indicator g
  have hgI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hg
  have hG : Integrable G := hgI.integrable_indicator measurableSet_Ioc
  have hGn (t : ℝ) : 0 ≤ G t := Set.indicator_nonneg (fun r _ => hgn r) _
  have hcl (t : ℝ) : min T (max 0 t) ∈ Icc (0:ℝ) T :=
    ⟨le_min hT (le_max_left _ _),min_le_left _ _⟩
  have hFg (s t : ℝ) (hst : s ≤ t) : |F t-F s| ≤ ∫ r in s..t, G r := by
    let s' := min T (max 0 s)
    let t' := min T (max 0 t)
    have hst' : s' ≤ t' := min_le_min le_rfl (max_le_max le_rfl hst)
    apply (hm s' (hcl _) t' (hcl _) hst').trans_eq
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst',
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    unfold G
    rw [Set.indicator_indicator]
    rw [show (Ioc s t ∩ Ioc (0:ℝ) T) = Ioc s' t' by
      ext r
      simp only [mem_inter_iff,mem_Ioc]
      constructor
      · rintro ⟨⟨hs,ht⟩,h0,hT⟩
        exact ⟨lt_of_le_of_lt (min_le_right T (max 0 s)) (max_lt h0 hs),
          le_min hT (ht.trans (le_max_right _ _))⟩
      · rintro ⟨hs,ht⟩
        have hT' : r ≤ T := ht.trans (min_le_left _ _)
        have hsl : max 0 s < r := by
          change min T (max 0 s) < r at hs
          exact (min_lt_iff.mp hs).resolve_left (not_lt_of_ge hT')
        have h0 : 0 < r := lt_of_le_of_lt (le_max_left _ _) hsl
        have hrT : r ≤ max 0 t := ht.trans (min_le_right _ _)
        exact ⟨⟨lt_of_le_of_lt (le_max_right _ _) hsl,(le_max_iff.mp hrT).resolve_left (not_le_of_gt h0)⟩,h0,hT'⟩] at *
  obtain ⟨hDiff,hFTC⟩ := scalar_ac_stieltjes F G hG hGn hFg
  have hFEq (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) : F r = f r := by simp [F,min_eq_right hr.2,max_eq_right hr.1]
  have hfE : ∀ᵐ r ∂volume.restrict (Ioo 0 T), F =ᶠ[𝓝 r] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact hFEq s (Ioo_subset_Icc_self hs)
  have hAEDiff : ∀ᵐ r ∂volume.restrict (Ioo 0 T), DifferentiableAt ℝ f r := by
    filter_upwards [hfE,hDiff.filter_mono (ae_restrict_le (s := Ioo (0:ℝ) T))] with r he hd
    exact hd.congr_of_eventuallyEq he.symm
  have hDer : deriv F =ᵐ[volume.restrict (uIoc (0:ℝ) T)] deriv f := by
    rw [uIoc_of_le hT,← restrict_Ioo_eq_restrict_Ioc]
    exact hfE.mono (fun r he => he.deriv_eq)
  obtain ⟨hInt,hVal⟩ := hFTC 0 T hT
  refine ⟨hAEDiff,hInt.congr hDer,?_⟩
  calc
    _ = ∫ r in (0:ℝ)..T, deriv F r := (intervalIntegral.integral_congr_ae (by
      rw [← ae_restrict_iff' measurableSet_uIoc]
      exact hDer)).symm
    _ = _ := by rw [hVal,hFEq _ ⟨hT,le_rfl⟩,hFEq _ ⟨le_rfl,hT⟩]

theorem ACPath_ae_differentiable {p : ℝ → Plane} {T : ℝ} (hT : 0 ≤ T) (hp : ACPath p T) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 T), DifferentiableAt ℝ p r := by
  obtain ⟨h₁,h₂⟩ := path_coordinate_majorant hp
  filter_upwards [(scalar_AC_fundamental hT h₁).1,(scalar_AC_fundamental hT h₂).1] with t h₁ h₂
  exact h₁.prodMk h₂

theorem ACPath_displacement_le_speed {p : ℝ → Plane} {T : ℝ} (hT : 0 ≤ T) (hp : ACPath p T) :
    ENNReal.ofReal ‖p T-p 0‖ ≤ ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal ‖deriv p t‖ := by
  obtain ⟨h₁,h₂⟩ := path_coordinate_majorant hp
  have hd := ACPath_ae_differentiable hT hp
  obtain ⟨_,hI,hdif⟩ := scalar_AC_fundamental hT h₁
  obtain ⟨_,hJ,hdjf⟩ := scalar_AC_fundamental hT h₂
  have hd' : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), DifferentiableAt ℝ p t := by
    rwa [← restrict_Ioo_eq_restrict_Ioc]
  have hleft : ENNReal.ofReal |(p T).1-(p 0).1| ≤ ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal ‖deriv p t‖ := by
    rw [← hdif,intervalIntegral.integral_of_le hT]
    have hInt := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hI
    have hb := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0:ℝ) T))
      (deriv (fun t => (p t).1))
    rw [Real.norm_eq_abs] at hb
    apply (ENNReal.ofReal_le_ofReal hb).trans
    rw [ofReal_integral_eq_lintegral_ofReal hInt.norm (ae_of_all _ fun _ => norm_nonneg _)]
    apply lintegral_mono_ae
    filter_upwards [hd'] with t ht
    have hcoord : HasDerivAt (fun t => (p t).1) (deriv p t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
    rw [hcoord.deriv]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hright : ENNReal.ofReal |(p T).2-(p 0).2| ≤ ∫⁻ t in Ioc (0:ℝ) T, ENNReal.ofReal ‖deriv p t‖ := by
    rw [← hdjf,intervalIntegral.integral_of_le hT]
    have hInt := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hJ
    have hb := norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0:ℝ) T))
      (deriv (fun t => (p t).2))
    rw [Real.norm_eq_abs] at hb
    apply (ENNReal.ofReal_le_ofReal hb).trans
    rw [ofReal_integral_eq_lintegral_ofReal hInt.norm (ae_of_all _ fun _ => norm_nonneg _)]
    apply lintegral_mono_ae
    filter_upwards [hd'] with t ht
    have hcoord : HasDerivAt (fun t => (p t).2) (deriv p t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
    rw [hcoord.deriv]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  rw [Prod.norm_def]
  change ENNReal.ofReal (max |(p T).1-(p 0).1| |(p T).2-(p 0).2|) ≤ _
  rcases le_total |(p T).1-(p 0).1| |(p T).2-(p 0).2| with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

end PaperI.FullParentCore
