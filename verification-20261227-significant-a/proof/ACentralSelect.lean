import ACentralPrice

/-! I1617 and II1031–1054. Test simultaneous dominance first. Thresholds
for the two separate comparisons may be chosen afterwards and need
not coincide. The interchange uses its own product cutoff. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

namespace Central
variable {H U V W B t K A Z T : ℝ}

theorem swap_prices (hH : 1 ≤ H) (hw : 1 ≤ W) (hu : 1 ≤ U) (hv : 1 ≤ V)
    (hr : U*V ≤ B*H) :
    let R := U*V/H
    swapMixed H U V W = (H^42)⁻¹ * R^6 ∧
    swapMixed H U V W ≤ B^6 * (H^42)⁻¹ ∧
    (1 ≤ t*W → swapCubic H U V W t = (H^43)⁻¹ * R^6 * ((t*W)^24)⁻¹ ∧
      swapCubic H U V W t ≤ B^6 * (H^43)⁻¹) := by
  intro R
  have h := zero_lt_one.trans_le hH
  have w := zero_lt_one.trans_le hw
  have hr0 : 0 ≤ R := by unfold R; positivity
  have hr' : R ≤ B := (div_le_iff₀ h).mpr hr
  have he : swapMixed H U V W = (H^42)⁻¹ * R^6 := by
    unfold R swapMixed
    field_simp
    ring
  have hpow := pow_le_pow_left₀ hr0 hr' 6
  refine ⟨he,?_,?_⟩
  · rw [he,mul_comm]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  intro ht
  have ht0 := pos_of_mul_pos_left (zero_lt_one.trans_le ht) w.le
  have he' : swapCubic H U V W t = (H^43)⁻¹ * R^6 * ((t*W)^24)⁻¹ := by
    unfold R swapCubic
    field_simp
    ring
  refine ⟨he',?_⟩
  rw [he',mul_comm ((H^43)⁻¹)]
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
end PaperII.AChart
