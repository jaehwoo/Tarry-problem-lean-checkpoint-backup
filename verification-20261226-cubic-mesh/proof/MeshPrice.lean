import MeshJetOrdered
import AnnularWeighted

/-! II639. Explicit powers for the two differential thresholds and the
support and mesh factors. The same upper bound applies at the cutoff. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}


theorem floor_price (c L K : ℝ) (A : ℕ) (hc : 0 < c) (hl : 0 < L)
    (hu : L ≤ 1) (hk : 1 ≤ K) :
    (jetFloor c A L K)⁻¹ ≤ (1+c⁻¹)*(K/L)^A := by
  have hkp := zero_lt_one.trans_le hk
  have hq : K ≤ K/L := (le_div_iff₀ hl).mpr (mul_le_of_le_one_right hkp.le hu)
  have hq' : 1 ≤ (K/L)^A := one_le_pow₀ (hk.trans hq)
  have hpos := (jetFloor_bounds A hc hl hk).1
  have hs : small K ≤ K := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hk (by norm_num : (1:ℝ)/4 ≤ 1)
  have hs' : 0 < small K := by unfold small; positivity
  have h : 0 < (1+c⁻¹)*(K/L)^A := by positivity
  apply (inv_le_comm₀ hpos h).mpr
  unfold jetFloor
  refine le_min ((inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) hq'))) (le_min ?_ ?_)
  · rw [inv_le_comm₀ h (by positivity), mul_inv, ← inv_pow, inv_inv]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (pow_le_pow_left₀ hkp.le hq A)
      (by positivity) (by positivity)
  · rw [inv_le_comm₀ h (by positivity), mul_inv, ← inv_pow, inv_div]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hs hl.le) A)
      (by positivity) (by positivity)

theorem radius_sixth (CX C₀ R K b : ℝ) (hL : 0 < cubicRegularization CX C₀ R K) :
    ((bottom b (cubicRegularization CX C₀ R K))^6)⁻¹ =
      (21/b)^6 * C₀^3 * K^3 * Real.log (CX*R)^6 := by
  have he {z : ℝ} (hz : 0 < z) : (Real.sqrt z)^6 = z^3 := by
    rw [show (6:ℕ) = 2*3 from rfl,pow_mul,Real.sq_sqrt hz.le]
  rw [bottom,div_pow,mul_pow,he hL]
  simp only [cubicRegularization,sourceLogScale,div_eq_mul_inv,← inv_pow,mul_inv_rev,inv_inv]
  ring

def basePrice (F C₀ b c₁ c : ℝ) (A : ℕ) :=
  F * (C₀/c₁)^3 * (21/b)^6 * C₀^3 * ((1+c⁻¹)*C₀^A)^12

theorem price (CX C₀ R K b c₁ c F : ℝ) (A : ℕ) (hc : 0 < c) (hk : 1 ≤ K)
    (hb : 0 < b) (hc₁ : 0 < c₁) (hf : 0 ≤ F)
    (hl : 0 < cubicRegularization CX C₀ R K) (hu : cubicRegularization CX C₀ R K ≤ 1) :
    let L := cubicRegularization CX C₀ R K
    cap F ((precision c₁ L K)^3)⁻¹ 1 (bottom b L) K (jetFloor c A L K) ≤
      basePrice F C₀ b c₁ c A * K^(21+24*A) * Real.log (CX*R)^(12+24*A) := by
  intro L
  have hkp := zero_lt_one.trans_le hk
  have hL : 0 < L := hl
  have hh : 0 < precision c₁ L K := by unfold precision; positivity
  have hρ : 0 < bottom b L := by unfold bottom; positivity
  have hs := (jetFloor_bounds A hc hl hk).1
  rw [cap,one_pow,inv_one,mul_one,← inv_pow (jetFloor c A L K)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hs.le)
    (floor_price c L K A hc hl hu hk) 12) (by positivity)).trans_eq ?_
  dsimp only [L]
  rw [radius_sixth _ _ _ _ _ hl]
  simp only [precision,cubicRegularization,sourceLogScale,basePrice,div_eq_mul_inv,
    ← inv_pow,mul_inv_rev,inv_inv,mul_pow,pow_add,pow_mul]
  ring

#print axioms floor_price
#print axioms radius_sixth
#print axioms price
