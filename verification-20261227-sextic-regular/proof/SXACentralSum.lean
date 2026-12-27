import SXASum

/-! II1368–1405. These are the normalized scalar prices after the
specified determinant gains and net cardinalities. Interchange retains
the exact nonnegative displacement t, called u_* in the paper. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.SAChart

namespace Central
variable {H U V W B t : ℝ}

def mixed (H U V W : ℝ) :=
  (H^175)⁻¹ * (H^2*U*V^2*W*max U W)^3

def linear (H U V : ℝ) :=
  (H^143*U^80*V^17)⁻¹ * (H^3*U^3)^3

def chain (U V W : ℝ) :=
  (U^80*V^157*W^100)⁻¹ * (U^3*V^3*W^3)^2

def swapMixed (H U V W : ℝ) :=
  (H^173*W^9)⁻¹ * (H*U^2*V^2*W^3)^3

def swapCubic (H U V W t : ℝ) :=
  (H^173*W^9*(t*W)^91)⁻¹ * (H*U^2*V^2*W^3)^3

theorem mixed_price (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : U*V ≤ B*H) (h₂ : V*W ≤ B*H) :
    let M := max U W
    mixed H U V W = (H^169)⁻¹ * U^3*V^6*W^3*M^3 ∧
    mixed H U V W ≤ B^9 * (H^160)⁻¹ := by
  intro M
  have h := zero_lt_one.trans_le hH
  have hM : 1 ≤ M := hu.trans (le_max_left _ _)
  have h₃ : V*M ≤ B*H := by
    unfold M
    rw [mul_max_of_nonneg _ _ (zero_le_one.trans hv),mul_comm V U]
    exact max_le h₁ h₂
  have h₄ : M ≤ B*H := (le_mul_of_one_le_left (zero_le_one.trans hM) hv).trans h₃
  have he : mixed H U V W = (H^169)⁻¹ * U^3*V^6*W^3*M^3 := by
    unfold mixed M
    field_simp
    ring
  refine ⟨he,?_⟩
  calc
    _ = (H^169)⁻¹ * (V*U)^3*(V*W)^3*M^3 := by rw [he]; ring
    _ ≤ (H^169)⁻¹ * (B*H)^3*(B*H)^3*(B*H)^3 := by
      have h₁' : V*U ≤ B*H := by rw [mul_comm]; exact h₁
      have hbh := (zero_lt_one.trans_le hM).trans_le h₄
      gcongr
    _ = _ := by field_simp; ring

theorem linear_price (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V)
    (h₁ : H ≤ U*V) :
    linear H U V = (H^134)⁻¹ * (U^71)⁻¹ * (V^17)⁻¹ ∧
    linear H U V ≤ (H^151)⁻¹ := by
  have h := zero_lt_one.trans_le hH
  have u := zero_lt_one.trans_le hu
  have v := zero_lt_one.trans_le hv
  have he : linear H U V = (H^134)⁻¹ * (U^71)⁻¹ * (V^17)⁻¹ := by
    unfold linear
    field_simp
    ring
  refine ⟨he,?_⟩
  rw [he,← mul_inv,← mul_inv]
  apply inv_anti₀ (by positivity)
  calc
    _ = H^134*H^17 := by ring
    _ ≤ H^134*(U*V)^17 := by gcongr
    _ = H^134*U^17*V^17 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide)) (by positivity))
      (by positivity)

theorem chain_price (hH : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (h₁ : H ≤ U*V) (h₂ : H ≤ V*W) :
    chain U V W = (U^74)⁻¹ * (V^151)⁻¹ * (W^94)⁻¹ ∧
    H^168*(V^17)⁻¹ ≤ U^74*V^151*W^94 ∧ chain U V W ≤ (H^151)⁻¹ := by
  have h := zero_lt_one.trans_le hH
  have u := zero_lt_one.trans_le hu
  have v := zero_lt_one.trans_le hv
  have w := zero_lt_one.trans_le hw
  have he : chain U V W = (U^74)⁻¹ * (V^151)⁻¹ * (W^94)⁻¹ := by
    unfold chain
    field_simp
    ring
  refine ⟨he,?_,?_⟩
  · calc
      _ = H^74 * H^94 * (V^17)⁻¹ := by ring
      _ ≤ (U*V)^74 * (V*W)^94 * (V^17)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ h.le h₁ 74) (pow_le_pow_left₀ h.le h₂ 94)
            (by positivity) (by positivity)) (by positivity)
      _ = _ := by field_simp; ring
  · rw [he,← mul_inv,← mul_inv]
    apply inv_anti₀ (by positivity)
    calc
      _ = H^57*H^94 := by ring
      _ ≤ (U*V)^57*(V*W)^94 :=
        mul_le_mul (pow_le_pow_left₀ h.le h₁ 57) (pow_le_pow_left₀ h.le h₂ 94)
          (by positivity) (by positivity)
      _ = U^57*V^151*W^94 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu (by decide)) (by positivity))
        (by positivity)

#print axioms mixed_price
#print axioms linear_price
#print axioms chain_price
end Central
end PaperII.SAChart
end

/-! I1617 and II1368–1405. Test simultaneous dominance first. Thresholds
for the two separate comparisons may be chosen afterwards and need
not coincide. The interchange uses its own product cutoff. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.SAChart

namespace Central
variable {H U V W B t K A Z T : ℝ}

theorem swap_prices (hH : 1 ≤ H) (hw : 1 ≤ W) (hu : 1 ≤ U) (hv : 1 ≤ V)
    (hr : U*V ≤ B*H) :
    let R := U*V/H
    swapMixed H U V W = (H^164)⁻¹ * R^6 ∧
    swapMixed H U V W ≤ B^6 * (H^164)⁻¹ ∧
    (1 ≤ t*W → swapCubic H U V W t = (H^164)⁻¹ * R^6 * ((t*W)^91)⁻¹ ∧
      swapCubic H U V W t ≤ B^6 * (H^164)⁻¹) := by
  intro R
  have h := zero_lt_one.trans_le hH
  have w := zero_lt_one.trans_le hw
  have hr0 : 0 ≤ R := by unfold R; positivity
  have hr' : R ≤ B := (div_le_iff₀ h).mpr hr
  have he : swapMixed H U V W = (H^164)⁻¹ * R^6 := by
    unfold R swapMixed
    field_simp
    ring
  have hpow := pow_le_pow_left₀ hr0 hr' 6
  refine ⟨he,?_,?_⟩
  · rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  intro ht
  have ht0 := pos_of_mul_pos_left (zero_lt_one.trans_le ht) w.le
  have he' : swapCubic H U V W t = (H^164)⁻¹ * R^6 * ((t*W)^91)⁻¹ := by
    unfold R swapCubic
    field_simp
    ring
  refine ⟨he',?_⟩
  rw [he',mul_comm ((H^164)⁻¹)]
  exact (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ ht))).trans (mul_le_mul_of_nonneg_right hpow (by positivity))

inductive Regime | mixed | linear | chain | swapMixed | swapCubic
  deriving DecidableEq, Fintype

def select (K A Z T H U V W t : ℝ) :=
  if K*H ≤ U*V ∧ K*H ≤ V*W then Regime.chain
  else if A*H ≤ U*V then .linear
  else if Z*H ≤ V*W then (if T < t*W then .swapCubic else .swapMixed)
  else .mixed

def Allowed (K A Z T H U V W t : ℝ) : Regime → Prop
  | .mixed => U*V ≤ A*H ∧ V*W ≤ Z*H
  | .linear => A*H ≤ U*V ∧ V*W < K*H
  | .chain => K*H ≤ U*V ∧ K*H ≤ V*W
  | .swapMixed => Z*H ≤ V*W ∧ U*V < K*H ∧ t*W ≤ T
  | .swapCubic => Z*H ≤ V*W ∧ U*V < K*H ∧ T < t*W

theorem select_allowed (hH : 1 ≤ H) (ha : K ≤ A) (hz : K ≤ Z) (T U V W t : ℝ) :
    Allowed K A Z T H U V W t (select K A Z T H U V W t) := by
  unfold select
  have h := zero_le_one.trans hH
  split
  · next hs => exact hs
  next hs =>
    split
    · next h1 => exact ⟨h1,lt_of_not_ge (fun h2 =>
        hs ⟨(mul_le_mul_of_nonneg_right ha h).trans h1,h2⟩)⟩
    next h1 =>
      split
      · next h2 =>
        have h3 := lt_of_not_ge (fun h4 => hs ⟨h4,(mul_le_mul_of_nonneg_right hz h).trans h2⟩)
        split
        · next ht => exact ⟨h2,h3,ht⟩
        · next ht => exact ⟨h2,h3,le_of_not_gt ht⟩
      · next h2 => exact ⟨le_of_not_ge h1,le_of_not_ge h2⟩

#print axioms swap_prices
#print axioms select_allowed
end Central
end PaperII.SAChart
end

/-! II1368–1405. Common scalar bound for all the selected central prices.
The two interchange alternatives share the same majorant. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.SAChart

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
    casePrice H U V W t (select K A Z T H U V W t) ≤ (max A Z)^9 * (H^148)⁻¹ := by
  have h := zero_lt_one.trans_le hH
  have hD := ha.trans (le_max_left A Z)
  have hpos : 0 < max A Z := zero_lt_one.trans_le (hk.trans hD)
  have hK : H ≤ K*H := le_mul_of_one_le_left h.le hk
  have hpow : ∀ n : ℕ, 148 ≤ n → (H^n)⁻¹ ≤ (H^148)⁻¹ :=
    fun _ hn => inv_anti₀ (by positivity) (pow_le_pow_right₀ hH hn)
  have hscale : (H^148)⁻¹ ≤ (max A Z)^9 * (H^148)⁻¹ :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (hk.trans hD))
  have hswap : K^6 ≤ (max A Z)^9 :=
    (pow_le_pow_left₀ (zero_le_one.trans hk) hD 6).trans
      (pow_le_pow_right₀ (hk.trans hD) (by decide))
  have hs := select_allowed hH ha hz T U V W t
  generalize select K A Z T H U V W t = q at hs ⊢
  cases q <;> simp only [Allowed,casePrice] at hs ⊢
  · exact (mixed_price hH hu hv hw
      (hs.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h.le))
      (hs.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h.le))).2.trans
      (mul_le_mul_of_nonneg_left (hpow 160 (by decide)) (by positivity))
  · exact (linear_price hH hu hv (hK.trans ((mul_le_mul_of_nonneg_right ha h.le).trans
      hs.1))).2.trans ((hpow 151 (by decide)).trans hscale)
  · exact (chain_price hH hu hv hw (hK.trans hs.1) (hK.trans hs.2)).2.2.trans
      ((hpow 151 (by decide)).trans hscale)
  · exact (swap_prices (t := t) hH hw hu hv hs.2.1.le).2.1.trans
      (mul_le_mul hswap (hpow 164 (by decide)) (by positivity) (by positivity))
  · exact ((swap_prices (t := t) hH hw hu hv hs.2.1.le).2.2 (ht.trans hs.2.2.le)).2.trans
      (mul_le_mul hswap (hpow 164 (by decide)) (by positivity) (by positivity))

#print axioms selected_price
end Central
end PaperII.SAChart
end
/-! II1393–1405. Exact normalized costs before the
uniform majorants. The effective swapped price used in the final grouping
retains nine powers of W on both branches, at H exponent 173. -/
noncomputable section
namespace PaperII.SAChart.Central

theorem first_direction {H U W B : ℝ} (hh : 1 ≤ H) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (hb : 1 ≤ B) (hs : U*W ≤ B*H) :
    Weight H U W false ≤ B^12 * (H^213)⁻¹ * (W^3)⁻¹ := by
  have h := zero_lt_one.trans_le hh
  have u := zero_lt_one.trans_le hu
  have w := zero_lt_one.trans_le hw
  have hm : max H (U*W) ≤ B*H := max_le (le_mul_of_one_le_left h.le hb) hs
  have hm0 := h.trans_le (le_max_left H (U*W))
  calc
    _ = ((U*W)^6 * (max H (U*W))^6) * (H^225)⁻¹ * (W^3)⁻¹ := by
      simp only [Weight,Bool.false_eq_true,if_false]
      field_simp
      ring
    _ ≤ ((B*H)^6 * (B*H)^6) * (H^225)⁻¹ * (W^3)⁻¹ := by gcongr
    _ = _ := by field_simp; ring

theorem first_cubic {H U W : ℝ} (hh : 1 ≤ H) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (hs : H ≤ U*W) :
    Weight H U W true = (H^170)⁻¹ * ((U*W/H)^94)⁻¹ * (U^55)⁻¹ := by
  have h := zero_lt_one.trans_le hh
  have u := zero_lt_one.trans_le hu
  have w := zero_lt_one.trans_le hw
  rw [(prices h u w).2 hs]
  field_simp
  ring

theorem full_swapped_cost {H U V W t B : ℝ} (hH : 1 ≤ H) (hu : 1 ≤ U)
    (hv : 1 ≤ V) (hw : 1 ≤ W) (huw : U*V ≤ B*H) (hcap : W ≤ B*H) :
    let N := H*U^2*V^2*W^3
    (H^175*W^24)⁻¹*N^3 = (H^172)⁻¹*(U*V)^6*(W^15)⁻¹ ∧
    (H^175*W^24)⁻¹*N^3 ≤ B^6 * (H^166)⁻¹ ∧
    (1 ≤ t*W → (H^182*t^91*W^103)⁻¹*N^3 = (H^179)⁻¹*(U*V)^6*((t*W)^91)⁻¹*(W^3)⁻¹ ∧
      (H^182*t^91*W^103)⁻¹*N^3 ≤ B^6 * (H^173)⁻¹ * ((t*W)^91)⁻¹ * (W^3)⁻¹) := by
  intro N
  have h := zero_lt_one.trans_le hH
  have w := zero_lt_one.trans_le hw
  have b : 0 < B := pos_of_mul_pos_left (w.trans_le hcap) h.le
  have he : (H^175*W^24)⁻¹*N^3 = (H^172)⁻¹*(U*V)^6*(W^15)⁻¹ := by
    unfold N
    field_simp
    ring
  refine ⟨he,?_,?_⟩
  · rw [he]
    calc
      _ ≤ (H^172)⁻¹*(B*H)^6*1 := mul_le_mul (by gcongr)
        (inv_le_one_of_one_le₀ (one_le_pow₀ hw)) (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  intro ht
  have t0 := pos_of_mul_pos_left (zero_lt_one.trans_le ht) w.le
  have hc : (H^182*t^91*W^103)⁻¹*N^3 = (H^179)⁻¹*(U*V)^6*((t*W)^91)⁻¹*(W^3)⁻¹ := by
    unfold N
    field_simp
    ring
  refine ⟨hc,?_⟩
  rw [hc]
  calc
    _ ≤ (H^179)⁻¹*(B*H)^6*((t*W)^91)⁻¹*(W^3)⁻¹ := by gcongr
    _ = _ := by field_simp; ring

#print axioms first_direction
#print axioms first_cubic
#print axioms full_swapped_cost
end PaperII.SAChart.Central
end
