import YControl
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

theorem axis_widen {A D X x : ℝ} (h : AxisBounds A X x) (hx : 0 ≤ X) (hAD : A ≤ D) :
    AxisBounds D X x :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hAD (abs_nonneg _)),
   h.2.trans (mul_le_mul_of_nonneg_right hAD hx)⟩

theorem axis_mul {A D X Y x y : ℝ} (ha : 0 ≤ A) (_hd : 0 ≤ D) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : AxisBounds A X x) (k : AxisBounds D Y y) : AxisBounds (A*D) (X*Y) (x*y) := by
  unfold AxisBounds
  rw [abs_mul]
  exact ⟨(mul_le_mul h.1 k.1 hy (by positivity)).trans_eq (by ring),
    (mul_le_mul h.2 k.2 (abs_nonneg _) (by positivity)).trans_eq (by ring)⟩

theorem axis_inv {A X x : ℝ} (hx : 0 < X) (h : AxisBounds A X x) :
    AxisBounds A X⁻¹ (1/x) := by
  have he := abs_pos.mpr (h.ne_zero hx)
  constructor
  · rw [abs_div,abs_one,← one_div,← mul_div_assoc,div_le_div_iff₀ hx he,one_mul,mul_one]
    exact h.2
  · rw [abs_div,abs_one,← one_div,← mul_div_assoc,div_le_div_iff₀ he hx,one_mul,mul_one]
    exact h.1

theorem axis_rate {x : ℝ} (h : Width H U x) (hH : 1 ≤ H)
    (hu : U ≤ 4*(H*|x|)) (hl : 8 ≤ L) :
    AxisBounds L (U/H) x := by
  have hh := zero_lt_one.trans_le hH
  constructor
  · rw [div_le_iff₀ hh]
    exact hu.trans (by linarith only [mul_le_mul_of_nonneg_right (show 4 ≤ L by linarith) (mul_nonneg hh.le (abs_nonneg x))])
  · rw [← mul_div_assoc,le_div_iff₀ hh,mul_comm]
    exact h.low.trans (le_mul_of_one_le_left (zero_le_one.trans h.base) (by linarith))

theorem axis_two {x y : ℝ} (hl : 8 ≤ L) (hh : 1 ≤ H) (hu : 1 ≤ U)
    (h : AxisBounds L H x) (k : AxisBounds L (U/H) y) :
    AxisBounds (L^2) U (x*y) := by
  have q := axis_mul (by positivity) (by positivity) (by positivity) (by positivity) h k
  rwa [← sq,mul_div_cancel₀ _ (by positivity : H ≠ 0)] at q

theorem pay {G : ℝ} (hl : 8 ≤ L) (hg : 0 < G) :
    G/L^2000*2^42*(L^10)^190 ≤ G := by
  have b : 1 ≤ L := by linarith
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc G]
  have h : (2:ℝ)^42*(L^10)^190 ≤ L^2000 := calc
    _ ≤ L^42*(L^10)^190 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by linarith) 42) (by positivity)
    _ = L^1942 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  exact mul_le_mul_of_nonneg_left h hg.le

#print axioms axis_widen
#print axioms axis_mul
#print axioms axis_inv
#print axioms axis_rate
#print axioms axis_two
#print axioms pay
end PaperII.YChart

