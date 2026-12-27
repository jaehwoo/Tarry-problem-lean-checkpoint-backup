import YSpec
import YFrames
import AChoice
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

variable {B L H U V W σ w s ε : ℝ} {p : Gp}

structure Width (H U x : ℝ) : Prop where
  base : 1 ≤ U
  low : H*|x| ≤ U
  high : U ≤ 4*max 1 (H*|x|)

structure Control (B L H U V W : ℝ) (p : Gp) : Prop where
  b : 8 ≤ B
  l : B^60 ≤ L
  h : 1 ≤ H
  up : ∀ i, |p i| ≤ B
  sig : 1 ≤ B*|p 1|
  small : |p 5| ≤ 1/4
  a : Width H U (p 0)
  d : Width H V (p 3)
  f : Width H W (p 5)

def GridSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem sign_eq {x : ℝ} (h : x*x = 1) : GridSign x = x := by
  rw [← sq] at h
  rcases sq_eq_one_iff.mp h with e|e <;> rw [e] <;> norm_num [GridSign]

theorem sign_abs {x : ℝ} (h : x*x = 1) : |x| = 1 := by
  rw [← sq] at h
  rcases sq_eq_one_iff.mp h with e|e <;> simp [e]

theorem Width.upper {x : ℝ} (hu : Width H U x) (hb : 8 ≤ B) (h : 1 ≤ H) (hx : |x| ≤ B) :
    U ≤ 4*(H*B) :=
  hu.high.trans (mul_le_mul_of_nonneg_left (max_le
    (one_le_mul_of_one_le_of_one_le h (by linarith))
    (mul_le_mul_of_nonneg_left hx (by linarith))) (by norm_num))

theorem Width.active {x : ℝ} (hu : Width H U x) (hb : 8 ≤ B) (h : 1 ≤ H)
    (hv : V ≤ 4*(H*B)) (hl : B^20*H ≤ U*V) :
    1 ≤ H*|x| ∧ U ≤ 4*(H*|x|) := by
  have b : 1 ≤ B := by linarith
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hb 2
  have h₃ : 16*B < B^20 := calc
    _ < B^2*B := by gcongr; linarith
    _ = B^3 := by ring
    _ ≤ _ := pow_le_pow_right₀ b (by decide)
  have u : 1 ≤ H*|x| := by
    by_contra! hh
    have h4 : U ≤ 4 := by simpa only [max_eq_left hh.le,mul_one] using hu.high
    have hp := (hl.trans (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hu.base))).trans
      (mul_le_mul_of_nonneg_right h4 (by positivity))
    linarith only [hp,mul_lt_mul_of_pos_right h₃ (zero_lt_one.trans_le h)]
  exact ⟨u,by simpa only [max_eq_right u] using hu.high⟩

theorem relative_ratio {a b : ℝ} (hr : Rel B⁻¹ a b) (hb : b ≠ 0)
    (he : B⁻¹ ≤ ε/2^24) (hε : 0 < ε) : |a/b-1| ≤ ε/2048 := by
  rw [div_sub_one hb,abs_div,div_le_iff₀ (abs_pos.mpr hb)]
  exact hr.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

#print axioms sign_eq
#print axioms sign_abs
#print axioms Width.upper
#print axioms Width.active
#print axioms relative_ratio
end PaperII.YChart

