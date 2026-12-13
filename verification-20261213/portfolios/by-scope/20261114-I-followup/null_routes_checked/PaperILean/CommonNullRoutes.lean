import PaperILean.CorridorWidthResidualPackingWhole
import PaperILean.ShortProjectionCaps

/-! The Paper I assignment chooses the projection cutoff before assigning a
positive-flux collar. In the collar cases its unpadded flux interval is already
long enough for the longitudinal preparation. -/

namespace PaperI.CommonNullAssignment

open Set Filter MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands

noncomputable section

def flux (alpha : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ z in a..b, |alpha z|

theorem actual_band_residual_integrable {C E : Set Plane} {d : Plane → ℝ}
    {wstar c CP τ T U : ℝ} (W : ActualBandedCorridor C E d wstar c CP τ T U) :
    IntervalIntegrable (corridorResidual d W.left W.right) volume W.a W.b := by
  have h := W.geometry
  let m := corridorMid W.left W.right
  let m' := fun z => (deriv W.left z + deriv W.right z)/2
  have hmc : ContinuousOn m (Icc W.a W.b) := (h.left_cont.add h.right_cont).div_const 2
  have hmd (z : ℝ) (hz : z ∈ Ioo W.a W.b) : HasDerivAt m (m' z) z :=
    ((h.left_deriv z hz).add (h.right_deriv z hz)).div_const 2
  have hmi := intervalIntegrable_deriv_of_one_sign h.hab.le hmc hmd h.center_sign
  have hfield : ContinuousOn (fun z => d (m z,z)) (Icc W.a W.b) := by
    refine h.field_cont.comp (hmc.prodMk continuous_id.continuousOn) ?_
    intro z hz
    apply h.in_outer
    have hh := h.sides_le z hz
    exact ⟨hz, by change W.left z ≤ (W.left z+W.right z)/2 ∧
                         (W.left z+W.right z)/2 ≤ W.right z
                  constructor <;> linarith⟩
  have hdi : IntervalIntegrable (fun z => d (m z,z)) volume W.a W.b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le h.hab.le])
  have hgood := hmi.sub hdi
  rw [intervalIntegrable_iff] at hgood ⊢
  apply hgood.congr
  change ∀ᵐ z ∂volume.restrict (uIoc W.a W.b),
    m' z - d (m z,z) = corridorResidual d W.left W.right z
  rw [uIoc_of_le h.hab.le, ← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall fun z hz => by
    change m' z - d (m z,z) = deriv m z - d (m z,z)
    rw [(hmd z hz).deriv]

private theorem lower_flux {alpha : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable alpha volume a b)
    (hk : ∀ z ∈ Ioo a b, k ≤ |alpha z|) :
    k*(b-a) ≤ flux alpha a b := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab
    (continuous_const.intervalIntegrable a b : IntervalIntegrable (fun _ : ℝ => k) volume a b)
    hi.abs hk
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm, flux] using h

private theorem upper_flux {alpha : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable alpha volume a b)
    (hk : ∀ z ∈ Ioo a b, |alpha z| ≤ k) :
    flux alpha a b ≤ k*(b-a) := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab hi.abs
    (continuous_const.intervalIntegrable a b : IntervalIntegrable (fun _ : ℝ => k) volume a b) hk
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm, flux] using h

inductive CertificateRoute
  | cap
  | verticalRibbon
  | transverseCollar
  | moderateRibbon
  deriving DecidableEq

def corridorRoute (τ H : ℝ) : WidthResidualIndex → CertificateRoute
  | .small .low => if H < τ then .cap else .verticalRibbon
  | .small _ | .large _ (.high _) => if H < τ then .cap else .transverseCollar
  | .large _ _ => if H < τ then .cap else .moderateRibbon

private theorem long_length_range {τ m H ell : ℝ} (hτ : 0 < τ) (hm : τ ≤ m)
    (hH : τ ≤ H) (hEll : H ≤ ell) :
    ell ≤ max m ell ∧ max m ell ≤ (m/τ)*ell := by
  have hRatio : 1 ≤ m/τ := (one_le_div hτ).mpr hm
  have hEll0 : 0 ≤ ell := hτ.le.trans (hH.trans hEll)
  refine ⟨le_max_right _ _, max_le ?_ ?_⟩
  · calc
      m = (m/τ)*τ := by field_simp
      _ ≤ (m/τ)*ell := mul_le_mul_of_nonneg_left (hH.trans hEll) (by positivity)
  · exact le_mul_of_one_le_left hEll0 hRatio

structure CollarRouteBounds (τ m H w ell : ℝ) : Prop where
  long : τ ≤ H
  vertical_le_flux : H ≤ ell
  scale_comparison : ell ≤ max m ell ∧ max m ell ≤ (m/τ)*ell
  bridge : w ≤ max m ell
  packing_input : 1+H+ell+w+H*w ≤ 5*m*ell

theorem narrow_collar_estimates {alpha : ℝ → ℝ} {a b τ m w : ℝ} {positive : Bool}
    (hτ : 1 ≤ τ) (hm : τ ≤ m) (hH : τ ≤ b-a) (hwm : w ≤ m)
    (hI : IntervalIntegrable alpha volume a b)
    (ha : ∀ z ∈ Ioo a b, smallResidual (alpha z) (.high positive)) :
    CollarRouteBounds τ m (b-a) w (flux alpha a b) := by
  have hτ0 : 0 < τ := by linarith
  have hH1 : 1 ≤ b-a := hτ.trans hH
  have hm1 : 1 ≤ m := hτ.trans hm
  have ell_ge := lower_flux (show a ≤ b by linarith) hI
    (fun z hz => (ha z hz).1.le)
  simp only [one_mul] at ell_ge
  have he1 : 1 ≤ flux alpha a b := hH1.trans ell_ge
  have hme : m ≤ m * flux alpha a b := le_mul_of_one_le_right (by linarith) he1
  have he : flux alpha a b ≤ m*flux alpha a b :=
    le_mul_of_one_le_left (by linarith) hm1
  have hwe : (b-a)*w ≤ m*flux alpha a b :=
    (mul_le_mul_of_nonneg_left hwm (show 0 ≤ b-a by linarith)).trans
      (by rw [mul_comm (b-a)]; exact mul_le_mul_of_nonneg_left ell_ge (by linarith))
  refine ⟨hH,ell_ge,long_length_range hτ0 hm hH ell_ge,hwm.trans (le_max_left _ _),?_⟩
  linarith [hwm.trans hme,hm1.trans hme,ell_ge.trans he]

theorem high_collar_estimates {alpha : ℝ → ℝ} {a b τ m w CP : ℝ} {positive : Bool}
    (hτ : 1 ≤ τ) (hm : τ ≤ m) (hH : τ ≤ b-a) (hw : 0 ≤ w) (hCP : 2 ≤ CP)
    (hI : IntervalIntegrable alpha volume a b) {lo : ℝ}
    (ha : ∀ z ∈ Ioo a b, largeResidual lo (residualHigh CP w τ) (alpha z) (.high positive)) :
    CollarRouteBounds τ m (b-a) w (flux alpha a b) := by
  have hτ0 : 0 < τ := by linarith
  have hH1 : 1 ≤ b-a := hτ.trans hH
  have hm1 : 1 ≤ m := hτ.trans hm
  have hab : a ≤ b := by linarith
  have hTwo := lower_flux hab hI (fun z hz => (le_max_left 2 (CP*w/τ)).trans (ha z hz).1)
  have hWide := lower_flux hab hI (fun z hz => (le_max_right 2 (CP*w/τ)).trans (ha z hz).1)
  have ell_ge : b-a ≤ flux alpha a b := by linarith
  have he1 : 1 ≤ flux alpha a b := hH1.trans ell_ge
  have he : flux alpha a b ≤ m*flux alpha a b := le_mul_of_one_le_left (by linarith) hm1
  have hW : w ≤ flux alpha a b := by
    calc
      w ≤ CP*w := le_mul_of_one_le_left hw (by linarith)
      _ = (CP*w/τ)*τ := by field_simp
      _ ≤ (CP*w/τ)*(b-a) := mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ _ := hWide
  have hArea : (b-a)*w ≤ m*flux alpha a b := by
    have hKey : w*(b-a) ≤ τ*flux alpha a b := by
      calc
        w*(b-a) ≤ (CP*w)*(b-a) := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hw (by linarith)) (by linarith)
        _ = τ*((CP*w/τ)*(b-a)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hWide hτ0.le
    rw [mul_comm (b-a)]
    exact hKey.trans (mul_le_mul_of_nonneg_right hm (by linarith))
  refine ⟨hH,ell_ge,long_length_range hτ0 hm hH ell_ge,hW.trans (le_max_right _ _),?_⟩
  linarith [he1.trans he,ell_ge.trans he,hW.trans he]

theorem narrow_ribbon_packing_input {alpha : ℝ → ℝ} {a b τ m w : ℝ}
    (hτ : 1 ≤ τ) (hm : τ ≤ m) (hH : τ ≤ b-a) (hw : w ≤ m)
    (hI : IntervalIntegrable alpha volume a b)
    (ha : ∀ z ∈ Ioo a b, smallResidual (alpha z) .low) :
    1+(b-a)+flux alpha a b+w+(b-a)*w ≤ 5*m*(b-a) := by
  have hH1 : 1 ≤ b-a := hτ.trans hH
  have hm1 : 1 ≤ m := hτ.trans hm
  have hEll := upper_flux (show a ≤ b by linarith) hI ha
  rw [one_mul] at hEll
  have hM : m ≤ m*(b-a) := le_mul_of_one_le_right (by linarith) hH1
  have hLong : b-a ≤ m*(b-a) := le_mul_of_one_le_left (by linarith) hm1
  have hV : (b-a)*w ≤ m*(b-a) := by
    rw [mul_comm (b-a)]
    exact mul_le_mul_of_nonneg_right hw (by linarith)
  nlinarith only [hm1.trans hM,hLong,hEll.trans hLong,hw.trans hM,hV]

theorem large_nonhigh_residual {alpha : ℝ → ℝ} {a b τ ws w c CP T : ℝ}
    (hτ : 0 < τ) (hws : 0 < ws) (hw : ws ≤ w) (hc : 0 ≤ c) (hc' : c ≤ 1/4)
    (hT : 2 ≤ T) (hwT : w ≤ T) (r : ResidualIndex)
    (hn : ∀ positive, r ≠ .high positive)
    (ha : ∀ z ∈ Ioo a b, largeResidual (residualLow c w T) (residualHigh CP w τ) (alpha z) r) :
    let h := residualHigh CP w τ/2
    0 ≤ h ∧ h ≤ max (τ/ws) (CP/2)*w/τ ∧ ∀ z ∈ Ioo a b, |alpha z| ≤ 2*h := by
  have hw0 : 0 ≤ w := hws.le.trans hw
  let M := max (τ/ws) (CP/2)
  have hM : 0 ≤ M := (by positivity : 0 ≤ τ/ws).trans (le_max_left _ _)
  have hW : 1 ≤ M*w/τ := by
    apply (le_div_iff₀ hτ).mpr
    calc
      1*τ = (τ/ws)*ws := by field_simp
      _ ≤ M*w := mul_le_mul (le_max_left _ _) hw hws.le hM
  have hC : (CP*w/τ)/2 ≤ M*w/τ := by
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right (τ/ws) (CP/2)) hw0) hτ.le
    convert h using 1
    all_goals ring
  have hLo : residualLow c w T ≤ residualHigh CP w τ := by
    have hT0 : 0 < T := by linarith
    have hp : residualLow c w T ≤ c := (div_le_iff₀ hT0).2 (mul_le_mul_of_nonneg_left hwT hc)
    exact hp.trans (hc'.trans ((by norm_num : (1:ℝ)/4 ≤ 2).trans (le_max_left _ _)))
  refine ⟨by unfold residualHigh; positivity, ?_, ?_⟩
  · unfold residualHigh
    have hBound : max 2 (CP*w/τ) ≤ 2*(M*w/τ) := max_le (by linarith) (by linarith)
    linarith
  · intro z hz
    have h := ha z hz
    have hb : |alpha z| ≤ residualHigh CP w τ := by
      cases r with
      | low => exact h.trans hLo
      | medium => exact h.2.1.le
      | high positive => exact (hn positive rfl).elim
    linarith

end

end PaperI.CommonNullAssignment
