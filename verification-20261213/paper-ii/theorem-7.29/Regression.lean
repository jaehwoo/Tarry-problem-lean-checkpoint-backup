import RelocatedPath
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Regression for the original-frame reading of II.7.29(ii).
The chart and the positive band are tested directly. No rank classification,
selection algorithm or coefficient-volume theorem is assumed or asserted. -/
noncomputable section
open Set
namespace Tarry.PaperII.Regression

def F (ε x y z : ℝ) := (x-y*z)^2 - 2*ε*x*(z^5+z^3)
def graph (ε y z : ℝ) := y*z + ε*(z^5+z^3)
def slope (ε z : ℝ) := -ε*(10*z^3+3*z)
def D (ε : ℝ) (p : Point) := slope ε p.2

theorem critical (ε x y z : ℝ) :
    deriv (fun t => F ε t y z) x = 2*(x-graph ε y z) := by
  have h := (((hasDerivAt_id' x).sub_const (y*z)).pow 2).sub
    (((hasDerivAt_id' x).const_mul (2*ε)).mul_const (z^5+z^3))
  unfold F graph
  rw [h.deriv]
  ring

theorem normal (ε x y z : ℝ) :
    deriv (fun r => deriv (fun t => F ε t y z) r) x = 2 := by
  simp only [critical]
  rw [(((hasDerivAt_id' x).sub_const (graph ε y z)).const_mul 2).deriv, mul_one]

theorem cy (ε y z : ℝ) : deriv (fun t => graph ε t z) y = z := by
  unfold graph
  rw [(((hasDerivAt_id' y).mul_const z).add_const (ε*(z^5+z^3))).deriv, one_mul]

theorem cz (ε y z : ℝ) : deriv (graph ε y) z = y+ε*(5*z^4+3*z^2) := by
  have h := ((hasDerivAt_id' z).const_mul y).add
    ((((hasDerivAt_id' z).pow 5).add ((hasDerivAt_id' z).pow 3)).const_mul ε)
  unfold graph
  rw [h.deriv]
  norm_num

theorem czz (ε y z : ℝ) : deriv (deriv (graph ε y)) z = ε*(20*z^3+6*z) := by
  rw [show deriv (graph ε y) = fun t => y+ε*(5*t^4+3*t^2) from funext (cz ε y)]
  have h := (((((hasDerivAt_id' z).pow 4).const_mul 5).add
    (((hasDerivAt_id' z).pow 2).const_mul 3)).const_mul ε).const_add y
  rw [h.deriv]
  ring

theorem null_iff (ε y z r : ℝ) :
    deriv (deriv (graph ε y)) z +
      2*r*deriv (fun t => deriv (fun s => graph ε s t) y) z +
      r^2*deriv (fun t => deriv (fun s => graph ε s z) t) y = 0 ↔
      r = D ε (y,z) := by
  simp only [cy, czz, D, slope]
  rw [(hasDerivAt_id' z).deriv, (hasDerivAt_const y z).deriv]
  constructor <;> intro h <;> linarith

theorem rates (ε : ℝ) (p : Point) :
    u (D ε) p = 0 ∧ v (D ε) p = -3*ε*(10*p.2^2+1) := by
  have h : HasDerivAt (slope ε) (-3*ε*(10*p.2^2+1)) p.2 := by
    have g := (((((hasDerivAt_id' p.2).pow 3).const_mul 10).add
      ((hasDerivAt_id' p.2).const_mul 3)).const_mul (-ε))
    unfold slope
    convert g using 1
    ring
  have hf : HasFDerivAt (D ε) ((-3*ε*(10*p.2^2+1)) •
      ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    h.comp_hasFDerivAt p hasFDerivAt_snd
  unfold u v
  rw [hf.fderiv]
  simp

theorem abs_rate {ε : ℝ} (he : 0 < ε) (p : Point) :
    |v (D ε) p| = 3*ε*(10*p.2^2+1) := by
  rw [(rates ε p).2, neg_mul, neg_mul, abs_neg, abs_of_pos (by positivity)]

/-- Both signs of the extremal z coordinate give the same positive maximum. -/
theorem max_on_box {ε R : ℝ} (he : 0 < ε) (p : Point) (hp : |p.2| ≤ R) :
    |v (D ε) p| ≤ 3*ε*(10*R^2+1) ∧
    |v (D ε) (0,R)| = 3*ε*(10*R^2+1) ∧ v (D ε) p ≠ 0 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at h
  rw [abs_rate he, abs_rate he, (rates ε p).2]
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) (by positivity), rfl, ?_⟩
  have aux : 0 < 3*ε*(10*p.2^2+1) := by positivity
  exact ne_of_lt (by linarith)

/-- The gap to the old origin is quantitative, even on the branch v ≠ 0. -/
theorem forbidden_strip {ε R ν : ℝ} (he : 0 < ε) (hr : 2 ≤ R)
    (hband : 3*ε*(10*R^2+1) < 2*ν) (p : Point) (hp : |p.2| ≤ R/4) :
    |v (D ε) p| < ν/4 := by
  rw [abs_rate he]
  have h := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at h
  have hsq : 4 ≤ R^2 := by nlinarith
  have hh : 8*(10*p.2^2+1) < 10*R^2+1 := by linarith
  linarith [mul_lt_mul_of_pos_left hh (show 0 < 3*ε by positivity)]

theorem original_excluded {ε R ν : ℝ} {E : Set Point}
    (he : 0 < ε) (hr : 2 ≤ R) (hband : 3*ε*(10*R^2+1) < 2*ν)
    (band : ∀ p ∈ E, ν/4 ≤ |v (D ε) p|) :
    ((0,0) : Point) ∉ closure E ∧ ∀ q : Point, ¬ JoinedIn E (0,0) q := by
  have hs : E ⊆ {p : Point | R/4 ≤ |p.2|} := by
    intro p hp
    show R/4 ≤ |p.2|
    exact le_of_not_gt (fun h => (not_lt_of_ge (band p hp))
      (forbidden_strip he hr hband p h.le))
  have hn : ((0,0) : Point) ∉ closure E := by
    intro hm
    have ht : R/4 ≤ |(0 : ℝ)| :=
      closure_minimal hs (isClosed_le continuous_const continuous_snd.abs) hm
    rw [abs_zero] at ht
    linarith
  exact ⟨hn, fun _ => excluded_source (fun h => hn (subset_closure h))⟩

end Tarry.PaperII.Regression
