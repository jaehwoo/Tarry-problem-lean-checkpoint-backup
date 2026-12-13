import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! The dyadic indices used in Paper I, lines 1123–1130 and 1140. -/

namespace PaperI.CorridorBands

noncomputable section

def dyadicWindow (a x : ℝ) (n : ℕ) : Prop :=
  a * 2 ^ n ≤ x ∧ x < a * 2 ^ (n + 1)

theorem dyadicWindow_exists {a x : ℝ} (ha : 0 < a) (h : a ≤ x) :
    ∃ n, dyadicWindow a x n := by
  obtain ⟨n, hl, hu⟩ := exists_nat_pow_near
    ((one_le_div ha).2 h) (show (1 : ℝ) < 2 by norm_num)
  exact ⟨n, by simpa [mul_comm] using (le_div_iff₀ ha).1 hl,
    by simpa [mul_comm] using (div_lt_iff₀ ha).1 hu⟩

theorem dyadicWindow_index_unique {a x : ℝ} (ha : 0 < a) {m n : ℕ}
    (hm : dyadicWindow a x m) (hn : dyadicWindow a x n) : m = n := by
  have ordered {j k : ℕ} (hj : dyadicWindow a x j) (hk : dyadicWindow a x k)
      (hjk : j < k) : False := by
    have hp : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hjk)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hp ha.le).trans hk.1)) hj.2
  rcases lt_trichotomy m n with h | h | h
  · exact (ordered hm hn h).elim
  · exact h
  · exact (ordered hn hm h).elim

theorem dyadicWindow_index_log_bound {a x Q : ℝ} {n : ℕ}
    (ha : 0 < a) (h : dyadicWindow a x n) (hQ : x ≤ Q) :
    (n : ℝ) * Real.log 2 ≤ Real.log Q - Real.log a := by
  have hb : 0 < a * (2 : ℝ) ^ n := mul_pos ha (by positivity)
  have hl := Real.log_le_log hb (h.1.trans hQ)
  rw [Real.log_mul ha.ne' (by positivity : (2 : ℝ) ^ n ≠ 0), Real.log_pow] at hl
  linarith

inductive ResidualIndex where
  | low
  | medium (positive : Bool) (index : ℕ)
  | high (positive : Bool)
  deriving DecidableEq

inductive WidthResidualIndex where
  | small (b : ResidualIndex)
  | large (width : ℕ) (b : ResidualIndex)
  deriving DecidableEq

def widthCutoff (P τ C₀ : ℝ) : ℝ := P ^ (-C₀) * τ

def residualLow (c w₀ T : ℝ) : ℝ := c * w₀ / T

def residualHigh (C w₀ τ : ℝ) : ℝ := max 2 (C * w₀ / τ)

def residualSign (α : ℝ) (positive : Bool) : Prop :=
  if positive then 0 < α else α < 0

private theorem residualSign_exists {α : ℝ} (h : α ≠ 0) :
    ∃ s, residualSign α s := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

private theorem residualSign_unique {α : ℝ} {s t : Bool}
    (hs : residualSign α s) (ht : residualSign α t) : s = t := by
  cases s <;> cases t <;> simp_all [residualSign] <;> linarith

def smallResidual (α : ℝ) : ResidualIndex → Prop
  | .low => |α| ≤ 1
  | .medium _ _ => False
  | .high s => 1 < |α| ∧ residualSign α s

def largeResidual (lo hi α : ℝ) : ResidualIndex → Prop
  | .low => |α| ≤ lo
  | .medium s j => lo < |α| ∧ |α| < hi ∧ residualSign α s ∧ dyadicWindow lo |α| j
  | .high s => hi ≤ |α| ∧ residualSign α s

def widthResidual (wstar c C τ T w α : ℝ) : WidthResidualIndex → Prop
  | .small b => w ≤ wstar ∧ smallResidual α b
  | .large n b => wstar < w ∧ dyadicWindow wstar w n ∧
      largeResidual (residualLow c (wstar * 2 ^ n) T)
        (residualHigh C (wstar * 2 ^ n) τ) α b

theorem smallResidual_existsUnique (α : ℝ) : ∃! b, smallResidual α b := by
  by_cases h : |α| ≤ 1
  · refine ⟨.low, h, ?_⟩
    intro b hb
    cases b with
    | low => rfl
    | medium => exact hb.elim
    | high s => exact (not_lt_of_ge h hb.1).elim
  · have hα : 1 < |α| := lt_of_not_ge h
    have hne : α ≠ 0 := by rintro rfl; simp only [abs_zero] at hα; linarith
    obtain ⟨s, hs⟩ := residualSign_exists hne
    refine ⟨.high s, ⟨hα, hs⟩, ?_⟩
    intro b hb
    cases b with
    | low => exact (h hb).elim
    | medium => exact hb.elim
    | high t => rw [residualSign_unique hb.2 hs]

theorem largeResidual_existsUnique {lo hi : ℝ} (hlo : 0 < lo) (hhi : lo < hi)
    (α : ℝ) : ∃! b, largeResidual lo hi α b := by
  by_cases h : |α| ≤ lo
  · refine ⟨.low, h, ?_⟩
    intro b hb
    cases b with
    | low => rfl
    | medium => exact (not_lt_of_ge h hb.1).elim
    | high => exact (not_lt_of_ge (hb.1.trans h) hhi).elim
  · have hα : lo < |α| := lt_of_not_ge h
    have hne : α ≠ 0 := by rintro rfl; simp only [abs_zero] at hα; linarith
    obtain ⟨s, hs⟩ := residualSign_exists hne
    by_cases htop : hi ≤ |α|
    · refine ⟨.high s, ⟨htop, hs⟩, ?_⟩
      intro b hb
      cases b with
      | low => exact (h hb).elim
      | medium => exact (not_lt_of_ge htop hb.2.1).elim
      | high t => rw [residualSign_unique hb.2 hs]
    · have hmid : |α| < hi := lt_of_not_ge htop
      obtain ⟨j, hj⟩ := dyadicWindow_exists hlo hα.le
      refine ⟨.medium s j, ⟨hα, hmid, hs, hj⟩, ?_⟩
      intro b hb
      cases b with
      | low => exact (h hb).elim
      | medium t k =>
        rw [residualSign_unique hb.2.2.1 hs, dyadicWindow_index_unique hlo hb.2.2.2 hj]
      | high => exact (htop hb.1).elim

theorem widthResidual_existsUnique {wstar c C τ T w : ℝ} (hstar : 0 < wstar)
    (hc : 0 < c) (hc' : c ≤ 1 / 4) (hT : 2 ≤ T) (hw : w ≤ T) (α : ℝ) :
    ∃! b, widthResidual wstar c C τ T w α b := by
  by_cases h : w ≤ wstar
  · obtain ⟨b, hb, hb'⟩ := smallResidual_existsUnique α
    refine ⟨.small b, ⟨h, hb⟩, ?_⟩
    intro a ha
    cases a with
    | small b' => rw [hb' b' ha.2]
    | large => exact (not_lt_of_ge h ha.1).elim
  · have hlarge : wstar < w := lt_of_not_ge h
    obtain ⟨n, hn⟩ := dyadicWindow_exists hstar hlarge.le
    have hTp : 0 < T := by linarith
    have hwidth : 0 < wstar * (2 : ℝ) ^ n := by positivity
    have hlo : 0 < residualLow c (wstar * (2 : ℝ) ^ n) T := by
      unfold residualLow
      positivity
    have hcap : residualLow c (wstar * (2 : ℝ) ^ n) T ≤ c := by
      apply (div_le_iff₀ hTp).2
      exact mul_le_mul_of_nonneg_left (hn.1.trans hw) hc.le
    have hhi : residualLow c (wstar * (2 : ℝ) ^ n) T <
        residualHigh C (wstar * (2 : ℝ) ^ n) τ :=
      hcap.trans_lt (hc'.trans_lt ((by norm_num : (1 : ℝ) / 4 < 2).trans_le (le_max_left ..)))
    obtain ⟨b, hb, hb'⟩ := largeResidual_existsUnique hlo hhi α
    refine ⟨.large n b, ⟨hlarge, hn, hb⟩, ?_⟩
    intro a ha
    cases a with
    | small => exact (h ha.1).elim
    | large m b' =>
      obtain rfl := dyadicWindow_index_unique hstar ha.2.1 hn
      rw [hb' b' ha.2.2]

theorem width_index_bound {P τ C₀ T w : ℝ} {n : ℕ}
    (hP : 1 ≤ P) (hτ : 1 ≤ τ) (hw : w ≤ T)
    (h : dyadicWindow (widthCutoff P τ C₀) w n) :
    (n : ℝ) * Real.log 2 ≤ Real.log T + C₀ * Real.log P := by
  have hp : 0 < P := by linarith
  have hτp : 0 < τ := by linarith
  have hstar : 0 < widthCutoff P τ C₀ := mul_pos (Real.rpow_pos_of_pos hp _) hτp
  have hl := dyadicWindow_index_log_bound hstar h hw
  have hlogτ := Real.log_nonneg hτ
  unfold widthCutoff at hl
  rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' hτp.ne', Real.log_rpow hp] at hl
  linarith

theorem residual_cutoff_ratio {P τ C₀ c C T w₀ : ℝ} (hP : 1 ≤ P) (hτ : 1 ≤ τ)
    (hc : 0 < c) (hT : 2 ≤ T) (hw : widthCutoff P τ C₀ ≤ w₀) :
    residualHigh C w₀ τ / residualLow c w₀ T ≤ max (2 * P ^ C₀) C * T / (c * τ) := by
  have hp : 0 < P := by linarith
  have hτp : 0 < τ := by linarith
  have hTp : 0 < T := by linarith
  have hpp : 0 < P ^ C₀ := Real.rpow_pos_of_pos hp _
  have hw' : τ / P ^ C₀ ≤ w₀ := by
    simpa [widthCutoff, Real.rpow_neg hp.le, div_eq_mul_inv, mul_comm] using hw
  have hwp : 0 < w₀ := (div_pos hτp hpp).trans_le hw'
  have hlow : 0 < residualLow c w₀ T := by unfold residualLow; positivity
  apply (div_le_iff₀ hlow).2
  have heq : max (2 * P ^ C₀) C * T / (c * τ) * residualLow c w₀ T =
      max (2 * P ^ C₀) C * w₀ / τ := by
    unfold residualLow
    field_simp
    ring
  rw [heq]
  apply max_le
  · have hmul : τ ≤ w₀ * P ^ C₀ := (div_le_iff₀ hpp).1 hw'
    have htw : 2 * τ ≤ max (2 * P ^ C₀) C * w₀ := by
      calc
        2 * τ ≤ 2 * (w₀ * P ^ C₀) := by linarith
        _ = (2 * P ^ C₀) * w₀ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) hwp.le
    exact (le_div_iff₀ hτp).2 htw
  · have htop : C ≤ max (2 * P ^ C₀) C := le_max_right ..
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htop hwp.le) hτp.le

theorem residual_index_bound {lo hi Q α : ℝ} {n : ℕ} {s : Bool}
    (hlo : 0 < lo) (hhi : 0 < hi) (hQ : hi / lo ≤ Q)
    (h : largeResidual lo hi α (.medium s n)) :
    (n : ℝ) * Real.log 2 ≤ Real.log Q := by
  have hb := dyadicWindow_index_log_bound hlo h.2.2.2 h.2.1.le
  have he := Real.log_le_log (div_pos hhi hlo) hQ
  rw [Real.log_div hhi.ne' hlo.ne'] at he
  exact hb.trans he

/-- One uniform pair of finite ranges for active width/residual indices.
The empty-large-band case needs no existence assumption on a large band. -/
theorem widthResidual_active_finite_ranges {P τ C₀ c C T : ℝ}
    (hP : 1 ≤ P) (hτ : 1 ≤ τ) (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hc' : c ≤ 1 / 4)
    (hC : 2 ≤ C) (hT : 2 ≤ T) {k : ℝ} (hk : c⁻¹ + C ≤ P ^ k) :
    ∃ N J : ℕ,
      ((N + 1 : ℕ) : ℝ) ≤ (2 + C₀) * P * (1 + Real.log T) / Real.log 2 ∧
      ((J + 1 : ℕ) : ℝ) ≤ (3 + max C₀ k + max 0 k) * P * (1 + Real.log T) / Real.log 2 ∧
      ∀ w α : ℝ, w ≤ T → ∀ n b,
        widthResidual (widthCutoff P τ C₀) c C τ T w α (.large n b) →
        n < N + 1 ∧ ∀ s j, b = .medium s j → j < J + 1 := by
  have hp : 0 < P := by linarith
  have ht : 1 ≤ T := by linarith
  have htp : 0 < T := by linarith
  have hτp : 0 < τ := by linarith
  have hstar : 0 < widthCutoff P τ C₀ :=
    mul_pos (Real.rpow_pos_of_pos hp _) hτp
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlP := Real.log_nonneg hP
  have hlP' : Real.log P ≤ P := by linarith [Real.log_le_sub_one_of_pos hp]
  have hlT := Real.log_nonneg ht
  let m := max C₀ k
  let k' := max 0 k
  let B₁ := (Real.log T + C₀ * Real.log P) / Real.log 2
  let B₂ := (Real.log 2 + (m + k') * Real.log P + Real.log T) / Real.log 2
  have hm : 0 ≤ m := hC₀.trans (le_max_left ..)
  have hk' : 0 ≤ k' := le_max_left ..
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hfloor (x : ℝ) (hx : 0 ≤ x) : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x + 1 := by
    rw [Nat.cast_add_one]
    exact add_le_add_right (Nat.floor_le hx) 1
  refine ⟨⌊B₁⌋₊,⌊B₂⌋₊,?_,?_,?_⟩
  · apply (hfloor _ hB₁).trans
    dsimp [B₁]
    apply (le_div_iff₀ hl2).2
    rw [add_mul, div_mul_cancel₀ _ hl2.ne', one_mul]
    have h₀ : 1 ≤ P * (1 + Real.log T) := by nlinarith [mul_nonneg (sub_nonneg.mpr hP) hlT]
    have h₁ : Real.log T ≤ P * (1 + Real.log T) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP) hlT]
    have h₂ : C₀ * Real.log P ≤ C₀ * (P * (1 + Real.log T)) := by
      exact mul_le_mul_of_nonneg_left (hlP'.trans (by nlinarith [mul_nonneg hp.le hlT])) hC₀
    linarith
  · apply (hfloor _ hB₂).trans
    dsimp [B₂]
    apply (le_div_iff₀ hl2).2
    rw [add_mul,div_mul_cancel₀ _ hl2.ne',one_mul]
    have h₀ : 1 ≤ P * (1 + Real.log T) := by nlinarith [mul_nonneg (sub_nonneg.mpr hP) hlT]
    have h₁ : Real.log T ≤ P * (1 + Real.log T) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hP) hlT]
    have h₂ : (m+k') * Real.log P ≤ (m+k') * (P * (1 + Real.log T)) := by
      exact mul_le_mul_of_nonneg_left (hlP'.trans (by nlinarith [mul_nonneg hp.le hlT])) (by positivity)
    change _ ≤ (3 + m + k') * P * (1 + Real.log T)
    calc
      _ ≤ 3 * (P * (1 + Real.log T)) + (m + k') * (P * (1 + Real.log T)) := by linarith
      _ = _ := by ring
  · intro w α hw n b hb
    have hn := width_index_bound hP hτ hw hb.2.1
    have hn' : (n : ℝ) ≤ B₁ := (le_div_iff₀ hl2).2 hn
    refine ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hB₁).2 hn'),?_⟩
    intro s j he
    subst b
    let w₀ := widthCutoff P τ C₀ * (2 : ℝ)^n
    have hw₀ : widthCutoff P τ C₀ ≤ w₀ := by
      exact le_mul_of_one_le_right hstar.le (one_le_pow₀ (by norm_num))
    have hwp : 0 < w₀ := hstar.trans_le hw₀
    have hlo : 0 < residualLow c w₀ T := by unfold residualLow; positivity
    have hhi : 0 < residualHigh C w₀ τ := lt_of_lt_of_le (by norm_num) (le_max_left ..)
    have hQ : residualHigh C w₀ τ / residualLow c w₀ T ≤ 2 * P ^ (m + k') * T := by
      apply (residual_cutoff_ratio hP hτ hc hT hw₀).trans
      have hC' : C ≤ P ^ k := by
        exact (le_add_of_nonneg_left (inv_nonneg.mpr hc.le)).trans hk
      have hc' : c⁻¹ ≤ P ^ k := by
        exact (le_add_of_nonneg_right (by linarith : 0 ≤ C)).trans hk
      have hmax : max (2 * P ^ C₀) C ≤ 2 * P ^ m := by
        refine max_le ?_ ?_
        · exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP (le_max_left C₀ k)) (by norm_num)
        · have h := hC'.trans (Real.rpow_le_rpow_of_exponent_le hP (le_max_right C₀ k))
          nlinarith [Real.rpow_pos_of_pos hp m]
      calc
        _ = max (2 * P ^ C₀) C * c⁻¹ * T / τ := by ring
        _ ≤ max (2 * P ^ C₀) C * c⁻¹ * T :=
          div_le_self (by positivity) hτ
        _ ≤ (2 * P ^ m) * P ^ k' * T := by
          gcongr
          exact hc'.trans (Real.rpow_le_rpow_of_exponent_le hP (le_max_right 0 k))
        _ = _ := by rw [Real.rpow_add hp]; ring
    have hj := residual_index_bound hlo hhi hQ hb.2.2
    rw [Real.log_mul (by positivity) htp.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow hp] at hj
    have hj' : (j : ℝ) ≤ B₂ := (le_div_iff₀ hl2).2 hj
    exact Nat.lt_succ_of_le ((Nat.le_floor_iff hB₂).2 hj')

end

end PaperI.CorridorBands
