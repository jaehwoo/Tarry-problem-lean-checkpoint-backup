import ACentralSelect

/-! II1054. Common scalar bound for all the selected central prices.
The two interchange alternatives share the same majorant. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

namespace Central
variable {H U V W K A Z T t : ℝ}

def casePrice (H U V W t : ℝ) : Regime → ℝ
  | .mixed => mixed H U V W
  | .linear => linear H U V
  | .chain => chain U V W
  | .swapMixed => swapMixed H U V W
  | .swapCubic => swapCubic H U V W t

theorem selected_price (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hk : 1 ≤ K) (ha : K ≤ A) (hz : K ≤ Z) (ht : 1 ≤ T) :
    casePrice H U V W t (select K A Z T H U V W t) ≤ (max A Z)^9 * (H^36)⁻¹ := by
  have h := zero_lt_one.trans_le hH
  have hD := ha.trans (le_max_left A Z)
  have hpos : 0 < max A Z := zero_lt_one.trans_le (hk.trans hD)
  have hK : H ≤ K*H := le_mul_of_one_le_left h.le hk
  have hpow : ∀ n : ℕ, 36 ≤ n → (H^n)⁻¹ ≤ (H^36)⁻¹ :=
    fun _ hn => inv_anti₀ (by positivity) (pow_le_pow_right₀ hH hn)
  have hscale : (H^36)⁻¹ ≤ (max A Z)^9 * (H^36)⁻¹ :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (hk.trans hD))
  have hswap : K^6 ≤ (max A Z)^9 :=
    (pow_le_pow_left₀ (zero_le_one.trans hk) hD 6).trans
      (pow_le_pow_right₀ (hk.trans hD) (by decide))
  have hs := select_allowed hH ha hz T U V W t
  generalize select K A Z T H U V W t = q at hs ⊢
  cases q <;> simp only [Allowed,casePrice] at hs ⊢
  · exact (mixed_price hH hu hv hw
      (hs.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h.le))
      (hs.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h.le))).2
  · exact (linear_price hH hu hv (hK.trans ((mul_le_mul_of_nonneg_right ha h.le).trans
      hs.1))).2.trans ((hpow 39 (by decide)).trans hscale)
  · exact (chain_price hH hu hv hw (hK.trans hs.1) (hK.trans hs.2)).2.2.trans
      ((hpow 37 (by decide)).trans hscale)
  · exact (swap_prices (t := t) hH hw hu hv hs.2.1.le).2.1.trans
      (mul_le_mul hswap (hpow 42 (by decide)) (by positivity) (by positivity))
  · exact ((swap_prices (t := t) hH hw hu hv hs.2.1.le).2.2 (ht.trans hs.2.2.le)).2.trans
      (mul_le_mul hswap (hpow 43 (by decide)) (by positivity) (by positivity))

#print axioms selected_price
end Central
end PaperII.AChart
