import PaperILean.SurfaceExponentMargins

noncomputable section
namespace PaperI.VerticalRibbon
open SurfaceExponentMargins
open scoped BigOperators

private theorem area_aspect_power {L W : ℝ} (hL : 0<L) (hW : 0<W) (a b : ℝ) :
    L^(-a)*W^(-b)=(L*W)^(-(a+b)/2)*(L/W)^(-(a-b)/2) := by
  simp only [Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hW,
    Real.rpow_def_of_pos (mul_pos hL hW), Real.rpow_def_of_pos (div_pos hL hW),
    ← Real.exp_add, Real.log_mul (ne_of_gt hL) (ne_of_gt hW),
    Real.log_div (ne_of_gt hL) (ne_of_gt hW)]
  congr 1
  ring

private theorem anisotropic_factor {L W : ℝ} (hL : 0<L) (hW : 0<W) (a b c : ℝ) :
    L^a*W^b*(L/W)^c=L^(a+c)*W^(b-c) := by
  rw [Real.div_rpow hL.le hW.le, div_eq_mul_inv, ← Real.rpow_neg hW.le]
  calc
    _ = (L^a*L^c)*(W^b*W^(-c)) := by ring
    _ = _ := by rw [← Real.rpow_add hL, ← Real.rpow_add hW, sub_eq_add_neg]

/-- The ordinary raw scalar, parent amplitude, graph curvature,
seed-count and point factors of I2581. -/
theorem native_vertical_grid_scale_factors (k m : ℕ) {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    let K := L/W
    let S := L*W
    let U := U k m
    let D := degree k m
    let e := SurfaceExponentMargins.e D
    let x := SurfaceExponentMargins.x D
    let c := SurfaceExponentMargins.c k m
    let gL := gridL k m
    let gW := gridW k m
    (L^(-U+2*(k:ℝ))*W^(-U+c))*
      (L^(-x)*W^(-x+2*e))*L^(2*(k:ℝ)-1)*K^(k:ℝ)*(L^(2:ℝ)*K) =
      S^(-(gL+gW)/2)*K^(-(gL-gW)/2) := by
  intro K S U D e x c gL gW
  have hK : 0<K := div_pos hL hW
  calc
    _ = (L^(-U+2*(k:ℝ))*L^(-x)*L^(2*(k:ℝ)-1)*L^(2:ℝ))*
        (W^(-U+c)*W^(-x+2*e))*(K^(k:ℝ)*K^(1:ℝ)) := by rw [Real.rpow_one]; ring
    _ = L^(-U+2*(k:ℝ)-x+(2*(k:ℝ)-1)+2)*W^(-U+c+(-x+2*e))*K^((k:ℝ)+1) := by
      simp only [← Real.rpow_add hL, ← Real.rpow_add hW, ← Real.rpow_add hK, sub_eq_add_neg]
    _ = L^(-gL)*W^(-gW) := by
      rw [show K=L/W from rfl, anisotropic_factor hL hW]
      congr 2 <;> simp only [gL,gW,gridL,gridW,U,x,e,c,D] <;> ring
    _ = _ := area_aspect_power hL hW _ _

/-- The weighted factors of I2592 after compensating the graph mass
by the same tag's quadratic determinant. -/
theorem native_vertical_weighted_scale_factors (k m : ℕ) {L W : ℝ} (hL : 0<L) (hW : 0<W) :
    let K := L/W
    let S := L*W
    let U := U k m
    let D := degree k m
    let v := scalarV D
    let p := SurfaceExponentMargins.p k m
    let c := cw k m
    let wL := weightedL k m
    let wW := weightedW k m
    (L^(-U-v+2*p)*W^(-U+v+c))*L^(4*(D:ℝ)-1)*K^(2*(D:ℝ))*(L^(2:ℝ)*K) =
      S^(-(wL+wW)/2)*K^(-(wL-wW)/2) := by
  intro K S U D v p c wL wW
  have hK : 0<K := div_pos hL hW
  calc
    _ = (L^(-U-v+2*p)*L^(4*(D:ℝ)-1)*L^(2:ℝ))*
        W^(-U+v+c)*(K^(2*(D:ℝ))*K^(1:ℝ)) := by rw [Real.rpow_one]; ring
    _ = L^(-U-v+2*p+(4*(D:ℝ)-1)+2)*W^(-U+v+c)*K^(2*(D:ℝ)+1) := by
      simp only [← Real.rpow_add hL, ← Real.rpow_add hK]
    _ = L^(-wL)*W^(-wW) := by
      rw [show K=L/W from rfl, anisotropic_factor hL hW]
      congr 2 <;> simp only [wL,wW,weightedL,weightedW,U,v,p,c,D] <;> ring
    _ = _ := area_aspect_power hL hW _ _

end PaperI.VerticalRibbon
