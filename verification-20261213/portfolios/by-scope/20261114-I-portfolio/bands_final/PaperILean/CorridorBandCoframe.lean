import PaperILean.CorridorBandEndpointCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-! Coframe geometry for the closure of an actual corridor. The bounds allow
zero limiting width at either cap and do not use an internal band buffer. -/

namespace PaperI.CorridorBands

open Set Filter MeasureTheory
open scoped Topology ENNReal
open PaperI.BoundedCharacteristic

noncomputable section

theorem corridor_horiz_difference {a b z : ℝ} {l r : ℝ → ℝ} {E : Set Plane}
    {d : Plane → ℝ} {U x y : ℝ} (hE : closedGraphCorridor a b l r ⊆ E)
    (hu : ∀ p ∈ E, ∃ u : ℝ, HasDerivAt (fun t => d (t,p.2)) u p.1 ∧ |u| ≤ U)
    (hz : z ∈ Icc a b) (hx : x ∈ Icc (l z) (r z)) (hy : y ∈ Icc (l z) (r z)) :
    |d (y,z) - d (x,z)| ≤ U * |y-x| := by
  have he (t : ℝ) (ht : t ∈ Icc (l z) (r z)) : (t,z) ∈ E := hE ⟨hz,ht⟩
  have hder t ht := hu (t,z) (he t ht)
  have hdiff : ∀ t ∈ Icc (l z) (r z), DifferentiableAt ℝ (fun s => d (s,z)) t := by
    intro t ht
    obtain ⟨u,hu,_⟩ := hder t ht
    exact hu.differentiableAt
  have hbound : ∀ t ∈ Icc (l z) (r z), ‖deriv (fun s => d (s,z)) t‖ ≤ U := by
    intro t ht
    obtain ⟨u,hu,hU⟩ := hder t ht
    simpa only [hu.deriv,Real.norm_eq_abs] using hU
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc ..) hx hy

private theorem intervalIntegrable_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (h : ContinuousOn f (Icc a b)) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab] using h)

private theorem integral_comp_shift {f : ℝ → ℝ} (a b : ℝ) :
    (∫ t in (0:ℝ)..(b-a), f (a+t)) = ∫ z in a..b, f z := by
  have he := intervalIntegral.integral_comp_add_left (f := f) (a := (0:ℝ)) (b := b-a) a
  convert he using 1
  all_goals ring

private theorem interval_speed_eq {a b : ℝ} {γ : ℝ → Plane} {d : Plane → ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, coframeSpeed d γ t = f t) :
    coframeSpeed d γ =ᵐ[volume.restrict (uIoc a b)] f := by
  change ∀ᵐ t ∂volume.restrict (uIoc a b), coframeSpeed d γ t = f t
  rw [uIoc_of_le hab,← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall h

private theorem intervalIntegrable_congr_ae {f g : ℝ → ℝ} {a b : ℝ}
    (h : f =ᵐ[volume.restrict (uIoc a b)] g) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff] at hg ⊢
  exact hg.congr h.symm

private theorem integral_bounded_abs {f : ℝ → ℝ} {a b T : ℝ} (hab : a ≤ b)
    (hI : IntervalIntegrable f volume a b) (h : ∀ z ∈ Ioo a b, |f z| ≤ T) :
    (∫ z in a..b, |f z|) ≤ (b-a)*T := by
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hab hI.abs
    (show IntervalIntegrable (fun _ : ℝ => T) volume a b from continuous_const.intervalIntegrable _ _) h
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using hh

structure ActualCorridorBounds (a b : ℝ) (l r : ℝ → ℝ) (E : Set Plane)
    (d : Plane → ℝ) (w₀ U T : ℝ) where
  hab : a < b
  hw₀ : 0 ≤ w₀
  hU : 0 ≤ U
  hT : 2 ≤ T
  left_cont : ContinuousOn l (Icc a b)
  right_cont : ContinuousOn r (Icc a b)
  sides_le : ∀ z ∈ Icc a b, l z ≤ r z
  sides_lt : ∀ z ∈ Ioo a b, l z < r z
  sides_bound : ∀ z ∈ Icc a b, |l z| ≤ T ∧ |r z| ≤ T
  width_bound : ∀ z ∈ Icc a b, (r z-l z)/2 ≤ 2*w₀
  projection_bound : b-a ≤ 2*T
  in_outer : closedGraphCorridor a b l r ⊆ E
  field_cont : ContinuousOn d E
  field_bound : ∀ p ∈ closedGraphCorridor a b l r, |d p| ≤ T
  horizontal_derivative : ∀ p ∈ E, ∃ u : ℝ,
    HasDerivAt (fun t => d (t,p.2)) u p.1 ∧ |u| ≤ U
  left_deriv : ∀ z ∈ Ioo a b, HasDerivAt l (deriv l z) z
  right_deriv : ∀ z ∈ Ioo a b, HasDerivAt r (deriv r z) z
  left_sign : (∀ z ∈ Ioo a b, 0 ≤ deriv l z) ∨ (∀ z ∈ Ioo a b, deriv l z ≤ 0)
  right_sign : (∀ z ∈ Ioo a b, 0 ≤ deriv r z) ∨ (∀ z ∈ Ioo a b, deriv r z ≤ 0)
  center_sign : (∀ z ∈ Ioo a b, 0 ≤ (deriv l z+deriv r z)/2) ∨
    (∀ z ∈ Ioo a b, (deriv l z+deriv r z)/2 ≤ 0)
  width_sign : (∀ z ∈ Ioo a b, 0 ≤ (deriv r z-deriv l z)/2) ∨
    (∀ z ∈ Ioo a b, (deriv r z-deriv l z)/2 ≤ 0)

def corridorMid (l r : ℝ → ℝ) (z : ℝ) : ℝ := (l z+r z)/2

def corridorWidth (l r : ℝ → ℝ) (z : ℝ) : ℝ := (r z-l z)/2

def corridorResidual (d : Plane → ℝ) (l r : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (corridorMid l r) z - d (corridorMid l r z,z)

def actualCorridorLength (d : Plane → ℝ) (a b : ℝ) (l r : ℝ → ℝ) : ℝ :=
  b-a + ∫ z in a..b, |corridorResidual d l r z|

def actualCorridorPerimeter (d : Plane → ℝ) (a b : ℝ) (l r : ℝ → ℝ) : ℝ :=
  coframeLength d (corridorSide a l) (b-a) + coframeLength d (corridorSide a r) (b-a) +
  (r a-l a) + (r b-l b)

theorem actual_corridor_coframe_bounds {a b : ℝ} {l r : ℝ → ℝ} {E : Set Plane}
    {d : Plane → ℝ} {w₀ U T : ℝ} (h : ActualCorridorBounds a b l r E d w₀ U T) :
    IntervalIntegrable (coframeSpeed d (corridorSide a l)) volume 0 (b-a) ∧
    IntervalIntegrable (coframeSpeed d (corridorSide a r)) volume 0 (b-a) ∧
    coframeLength d (corridorSide a (corridorMid l r)) (b-a) = actualCorridorLength d a b l r ∧
    actualCorridorLength d a b l r ≤ 4*T^2 ∧
    volume.real (graphCorridor a b l r) + actualCorridorPerimeter d a b l r ≤
      2 * actualCorridorLength d a b l r + 12*w₀ + (4+4*U)*(b-a)*w₀ := by
  let m := corridorMid l r
  let w := corridorWidth l r
  let m' := fun z => (deriv l z+deriv r z)/2
  let w' := fun z => (deriv r z-deriv l z)/2
  let α := corridorResidual d l r
  have hbl : 0 ≤ b-a := sub_nonneg.mpr h.hab.le
  have hmc : ContinuousOn m (Icc a b) := (h.left_cont.add h.right_cont).div_const 2
  have hwc : ContinuousOn w (Icc a b) := (h.right_cont.sub h.left_cont).div_const 2
  have hmd : ∀ z ∈ Ioo a b, HasDerivAt m (m' z) z := fun z hz =>
    ((h.left_deriv z hz).add (h.right_deriv z hz)).div_const 2
  have hwd : ∀ z ∈ Ioo a b, HasDerivAt w (w' z) z := fun z hz =>
    ((h.right_deriv z hz).sub (h.left_deriv z hz)).div_const 2
  have hmi := intervalIntegrable_deriv_of_one_sign h.hab.le hmc hmd h.center_sign
  have hwi := intervalIntegrable_deriv_of_one_sign h.hab.le hwc hwd h.width_sign
  have hmv := integral_abs_deriv_eq_abs_sub_of_one_sign h.hab.le hmc hmd h.center_sign
  have hwv := integral_abs_deriv_eq_abs_sub_of_one_sign h.hab.le hwc hwd h.width_sign
  have hleftI := intervalIntegrable_deriv_of_one_sign h.hab.le h.left_cont h.left_deriv h.left_sign
  have hrightI := intervalIntegrable_deriv_of_one_sign h.hab.le h.right_cont h.right_deriv h.right_sign
  have hM (z : ℝ) (hz : z ∈ Icc a b) : m z ∈ Icc (l z) (r z) := by
    have hh := h.sides_le z hz
    change l z ≤ (l z+r z)/2 ∧ (l z+r z)/2 ≤ r z
    constructor <;> linarith
  have hc {q : ℝ → ℝ} (hqc : ContinuousOn q (Icc a b))
      (hq : ∀ z ∈ Icc a b, q z ∈ Icc (l z) (r z)) :
      ContinuousOn (fun z => d (q z,z)) (Icc a b) :=
    h.field_cont.comp (hqc.prodMk continuous_id.continuousOn) (fun z hz => h.in_outer ⟨hz,hq z hz⟩)
  have hdM := intervalIntegrable_continuousOn (hc hmc hM) h.hab.le
  have hdL := intervalIntegrable_continuousOn
    (hc h.left_cont (fun z hz => ⟨le_rfl,h.sides_le z hz⟩)) h.hab.le
  have hdR := intervalIntegrable_continuousOn
    (hc h.right_cont (fun z hz => ⟨h.sides_le z hz,le_rfl⟩)) h.hab.le
  have hαa : α =ᵐ[volume.restrict (uIoc a b)] (fun z => m' z - d (m z,z)) := by
    change ∀ᵐ z ∂volume.restrict (uIoc a b), α z = m' z - d (m z,z)
    rw [uIoc_of_le h.hab.le,← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun z hz => by simp only [α,corridorResidual,m,(hmd z hz).deriv]
  have hαI := intervalIntegrable_congr_ae hαa (hmi.sub hdM)
  have hshiftI {f : ℝ → ℝ} (hI : IntervalIntegrable f volume a b) :
      IntervalIntegrable (fun t => f (a+t)) volume 0 (b-a) := by
    convert hI.comp_add_left a using 1
    all_goals ring
  have speed {q q' : ℝ → ℝ} (hq : ∀ z ∈ Ioo a b, HasDerivAt q (q' z) z) :
      coframeSpeed d (corridorSide a q) =ᵐ[volume.restrict (uIoc 0 (b-a))]
        (fun t => |q' (a+t) - d (q (a+t),a+t)|+1) := by
    apply interval_speed_eq hbl
    intro t ht
    simp [coframeSpeed,(corridorSide_deriv hq ht).deriv,corridorSide]
  have hleftSpeed := speed h.left_deriv
  have hrightSpeed := speed h.right_deriv
  have hleft := intervalIntegrable_congr_ae hleftSpeed
    ((hshiftI (hleftI.sub hdL)).abs.add (continuous_const.intervalIntegrable _ _))
  have hright := intervalIntegrable_congr_ae hrightSpeed
    ((hshiftI (hrightI.sub hdR)).abs.add (continuous_const.intervalIntegrable _ _))
  have hmidSpeed : coframeSpeed d (corridorSide a m) =ᵐ[volume.restrict (uIoc 0 (b-a))]
      (fun t => |α (a+t)|+1) := by
    apply interval_speed_eq hbl
    intro t ht
    have ht' : a+t ∈ Ioo a b := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simp [coframeSpeed,(corridorSide_deriv hmd ht).deriv,corridorSide,α,corridorResidual,m,(hmd _ ht').deriv]
  have hlen : coframeLength d (corridorSide a m) (b-a) = actualCorridorLength d a b l r := by
    rw [coframeLength,intervalIntegral.integral_congr_ae_restrict hmidSpeed,
      intervalIntegral.integral_add (hshiftI hαI.abs) (continuous_const.intervalIntegrable _ _),
      integral_comp_shift (f := fun z => |α z|) a b,intervalIntegral.integral_const]
    simp only [actualCorridorLength, α, sub_zero, smul_eq_mul,mul_one,add_comm]
  have hmt (z : ℝ) (hz : z ∈ Icc a b) : |m z| ≤ T := by
    obtain ⟨hl,hr⟩ := h.sides_bound z hz
    have h₁ := abs_le.mp hl
    have h₂ := abs_le.mp hr
    apply abs_le.mpr
    change -T ≤ (l z+r z)/2 ∧ (l z+r z)/2 ≤ T
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  have hmvar : (∫ z in a..b, |m' z|) ≤ 2*T := by
    rw [hmv]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hmt a ⟨le_rfl,h.hab.le⟩)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hmt b ⟨h.hab.le,le_rfl⟩)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hwvar : (∫ z in a..b, |w' z|) ≤ 2*w₀ := by
    rw [hwv]
    have h₁ : 0 ≤ w a := div_nonneg (sub_nonneg.mpr (h.sides_le a ⟨le_rfl,h.hab.le⟩)) (by norm_num)
    have h₂ : 0 ≤ w b := div_nonneg (sub_nonneg.mpr (h.sides_le b ⟨h.hab.le,le_rfl⟩)) (by norm_num)
    have h₃ := h.width_bound a ⟨le_rfl,h.hab.le⟩
    have h₄ := h.width_bound b ⟨h.hab.le,le_rfl⟩
    exact abs_le.mpr ⟨by change w a ≤ 2*w₀ at h₃; linarith,
      by change w b ≤ 2*w₀ at h₄; linarith⟩
  have hD (z : ℝ) (hz : z ∈ Ioo a b) : |d (m z,z)| ≤ T :=
    h.field_bound _ ⟨Ioo_subset_Icc_self hz,hM z (Ioo_subset_Icc_self hz)⟩
  have hαBound : (∫ z in a..b, |α z|) ≤ 2*T+(b-a)*T := by
    calc
      _ ≤ ∫ z in a..b, |m' z| + |d (m z,z)| := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo h.hab.le hαI.abs (hmi.abs.add hdM.abs)
        intro z hz
        change |deriv m z-d (m z,z)| ≤ _
        rw [(hmd z hz).deriv]
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (m' z) (-d (m z,z))
      _ ≤ _ := by
        rw [intervalIntegral.integral_add hmi.abs hdM.abs]
        exact add_le_add hmvar (integral_bounded_abs h.hab.le hdM hD)
  have hLT : actualCorridorLength d a b l r ≤ 4*T^2 := by
    have hHT := h.projection_bound
    have hp := mul_le_mul_of_nonneg_right hHT (show 0 ≤ T by linarith [h.hT])
    have hT₀ := h.hT
    change b-a + (∫ z in a..b, |α z|) ≤ _
    nlinarith [mul_nonneg (show 0 ≤ T by linarith) (sub_nonneg.mpr hT₀)]
  refine ⟨hleft,hright,hlen,hLT,?_⟩
  have hcap (z : ℝ) (hz : z ∈ Icc a b) : r z-l z ≤ 4*w₀ := by linarith [h.width_bound z hz]
  have hvol := graphCorridor_volume_bound h.hw₀ (h.left_cont.mono Ioo_subset_Icc_self)
    (h.right_cont.mono Ioo_subset_Icc_self) (fun z hz => hcap z (Ioo_subset_Icc_self hz))
  have hv : volume.real (graphCorridor a b l r) ≤ 4*(b-a)*w₀ :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg (by norm_num) hbl) h.hw₀) hvol
  have hside {q : ℝ → ℝ} (hq : q = l ∨ q = r) :
      coframeLength d (corridorSide a q) (b-a) ≤
        actualCorridorLength d a b l r + 2*w₀ + 2*U*w₀*(b-a) := by
    have hqD : ∀ z ∈ Ioo a b, HasDerivAt q (deriv q z) z := by
      rcases hq with he | he
      · rw [he]
        exact h.left_deriv
      · rw [he]
        exact h.right_deriv
    have hqI : IntervalIntegrable (fun z => |deriv q z - d (q z,z)|+1) volume a b := by
      rcases hq with he | he
      · rw [he]
        exact (hleftI.sub hdL).abs.add (continuous_const.intervalIntegrable _ _)
      · rw [he]
        exact (hrightI.sub hdR).abs.add (continuous_const.intervalIntegrable _ _)
    have hu (z : ℝ) (hz : z ∈ Ioo a b) : |d (m z,z)-d (q z,z)| ≤ 2*U*w₀ := by
      have hz' := Ioo_subset_Icc_self hz
      have hqz : q z ∈ Icc (l z) (r z) := by
        rcases hq with he | he
        · rw [he]
          exact ⟨le_rfl,h.sides_le z hz'⟩
        · rw [he]
          exact ⟨h.sides_le z hz',le_rfl⟩
      have hh := corridor_horiz_difference h.in_outer h.horizontal_derivative hz' hqz (hM z hz')
      have hwq : |m z-q z| ≤ 2*w₀ := by
        rcases hq with he | he
        · rw [he,abs_of_nonneg (sub_nonneg.mpr (hM z hz').1)]
          change (l z+r z)/2-l z ≤ _
          linarith [h.width_bound z hz']
        · rw [he,abs_of_nonpos (sub_nonpos.mpr (hM z hz').2)]
          change -((l z+r z)/2-r z) ≤ _
          linarith [h.width_bound z hz']
      exact hh.trans (by calc _ ≤ U*(2*w₀) := mul_le_mul_of_nonneg_left hwq h.hU
                             _ = _ := by ring)
    have hpoint (z : ℝ) (hz : z ∈ Ioo a b) :
        |deriv q z - d (q z,z)|+1 ≤ |α z|+|w' z|+2*U*w₀+1 := by
      have hq' : |deriv q z-m' z| = |w' z| := by
        rcases hq with hqL | hqR
        · have he : deriv l z-m' z = -w' z := by dsimp [m',w']; ring
          rw [hqL,he,abs_neg]
        · rw [hqR]
          congr 1
          dsimp [m',w']
          ring
      have he : deriv q z-d (q z,z) = (deriv q z-m' z)+(m' z-d (m z,z))+
          (d (m z,z)-d (q z,z)) := by ring
      have he' : m' z-d (m z,z) = α z := by simp only [α,corridorResidual,m,(hmd z hz).deriv]
      rw [he,he']
      linarith [abs_add_le ((deriv q z-m' z)+α z) (d (m z,z)-d (q z,z)),
        abs_add_le (deriv q z-m' z) (α z),hu z hz]
    have hconst : IntervalIntegrable (fun _ : ℝ => 2*U*w₀+1) volume a b :=
      continuous_const.intervalIntegrable _ _
    have heq := intervalIntegral.integral_congr_ae_restrict (speed hqD)
    rw [coframeLength,heq,integral_comp_shift (f := fun z => |deriv q z-d (q z,z)|+1) a b]
    have hstep := intervalIntegral.integral_mono_on_of_le_Ioo h.hab.le hqI
      ((hαI.abs.add hwi.abs).add hconst) (by intro z hz; simpa only [← add_assoc] using hpoint z hz)
    apply hstep.trans
    rw [intervalIntegral.integral_add (hαI.abs.add hwi.abs) hconst,
      intervalIntegral.integral_add hαI.abs hwi.abs,intervalIntegral.integral_const]
    change _ ≤ b-a+(∫ z in a..b, |α z|)+2*w₀+2*U*w₀*(b-a)
    simp only [smul_eq_mul]
    linarith
  have hl := hside (q := l) (Or.inl rfl)
  have hr := hside (q := r) (Or.inr rfl)
  have ha := hcap a ⟨le_rfl,h.hab.le⟩
  have hb := hcap b ⟨h.hab.le,le_rfl⟩
  unfold actualCorridorPerimeter
  linarith

end

end PaperI.CorridorBands
