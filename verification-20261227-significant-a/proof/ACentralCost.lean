import ACentralUnion

/-! II993–1054. Products of the stated five slice widths, with the
transverse costs for e and b. The determinant factors omit the numerical
constants. In the linear branch H/V is retained before cancellation. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

namespace Central
open PaperII.DChart (index index_bounds)

def sliceCost (H U V W : ℝ) : Regime → ℝ
  | .mixed => (U*H*(H*max U W)*V*W)*V
  | .linear => U*(U*V)*(U*H)*H*(H/V)
  | .chain => U*(U*V)*(U*V*W)*(V*W)*W
  | .swapMixed | .swapCubic => (U*(H*W)*V*(V*W)*W)*U

def gain (H U V W t : ℝ) : Regime → ℝ
  | .mixed => H^51
  | .linear => H^37*U^24*V^11
  | .chain => U^29*V^43*W^27
  | .swapMixed => H^51*W^9
  | .swapCubic => H^52*t^24*W^33

def additional : Regime → ℕ
  | .chain => 2
  | _ => 3

theorem slice_price (H U W t : ℝ) {V : ℝ} (hv : 1 ≤ V) (q : Regime) :
    (gain H U V W t q)⁻¹ * (sliceCost H U V W q)^additional q = casePrice H U V W t q := by
  have v := zero_lt_one.trans_le hv
  cases q <;> simp only [gain,sliceCost,additional,casePrice,mixed,linear,chain,swapMixed,swapCubic]
  · ring
  · rw [show U*(U*V)*(U*H)*H*(H/V) = H^3*U^3 by field_simp; ring]
  · ring
  · ring
  · ring

def logFactor (B K H : ℝ) := (3*Real.log B + Real.log H + Real.log (1+K))/Real.log 2 + 1

theorem index_log {B K H : ℝ} (hB : 1 ≤ B) (hk : 1 ≤ K) (hH : 1 ≤ H) :
    (index (scales B K H) : ℝ) + 1 ≤ logFactor B K H := by
  have h1 : 1 ≤ scales B K H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) hH) (by linarith)
  have h := Real.log_le_log (by positivity) (index_bounds h1).1
  rw [Real.log_pow,scales,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at h
  exact add_le_add_right ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr h) 1

#print axioms slice_price
#print axioms index_log
end Central
end PaperII.AChart
