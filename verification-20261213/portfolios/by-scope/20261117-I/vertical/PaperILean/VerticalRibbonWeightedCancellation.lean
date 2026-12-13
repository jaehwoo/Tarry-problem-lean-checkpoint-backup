import PaperILean.VerticalRibbonTagCutoff
import PaperILean.SurfaceExponentMargins

noncomputable section
namespace PaperI.VerticalRibbon

open StrongAtlas
open scoped BigOperators

theorem vertical_graph_sigma_le_tD {k m : ℕ} (hk : 10≤k) (hm : 2≤m) (hkm : 2*m≤k) :
    let D := k-m+2
    SurfaceExponentMargins.sigma D ≤ (tD D : ℝ) := by
  let D := k-m+2
  have hLt : SurfaceExponentMargins.sigma D < SurfaceExponentMargins.graphDegree D :=
    ((SurfaceExponentMargins.surface_exponent_margins_stage.2.2 k m hk hm hkm).2.2.2.2.2).1
  have hS : 0≤SurfaceExponentMargins.sigma D := by
    unfold SurfaceExponentMargins.sigma
    positivity
  let n : ℕ := 3*(D-2)^2+2+∑ r ∈ Finset.Icc 3 (D/2), r*(D-2*r+1)^2
  have hDeg : SurfaceExponentMargins.graphDegree D = (chi D : ℝ)-(n:ℝ) := by
    unfold SurfaceExponentMargins.graphDegree SurfaceExponentMargins.chiR
    dsimp only [n]
    push_cast
    ring
  have hnv : n≤chi D := by
    have ht := hS.trans_lt hLt
    rw [hDeg] at ht
    have ht' : (n:ℝ)≤(chi D:ℝ) := by linarith
    exact_mod_cast ht'
  change SurfaceExponentMargins.sigma D≤(↑(chi D-n):ℝ)
  rw [Nat.cast_sub hnv,← hDeg]
  exact hLt.le

theorem vertical_graph_width_gain {k m : ℕ} (hk : 10≤k) (hm : 2≤m) (hkm : 2*m≤k)
    (w : Bool) (e : ℝ) :
    let D := k-m+2
    (if w then (1+|e|)^(SurfaceExponentMargins.sigma D) else 1)≤
      verticalDetGain w (tD D) e := by
  dsimp only
  cases w
  · simp [verticalDetGain]
  · simp only [verticalDetGain,if_true]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg e))
      (vertical_graph_sigma_le_tD hk hm hkm)

end PaperI.VerticalRibbon
