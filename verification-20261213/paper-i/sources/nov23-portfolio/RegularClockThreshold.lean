import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! The unnormalised amplitude-band cutoff in Paper I, line 1438. -/

noncomputable section
namespace PaperI.RegularClockThreshold

def phase (x y z : ℝ) : ℝ := (x-y^2/2)^2+z^2

def flowX (t x y : ℝ) : ℝ := x+t*y+t^2/2
def flowY (t y : ℝ) : ℝ := y+t

theorem orbit_phase (t x y z : ℝ) :
    phase (flowX t x y) (flowY t y) z = phase x y z := by
  unfold phase flowX flowY
  ring

/-- The literal group law identifies right increments with the same curve
at the identity. Its first shear and second translation both have speed one. -/
theorem intrinsic_clock (s t x y : ℝ) :
    flowX t (flowX s x y) (flowY s y) = flowX (t+s) x y ∧
    flowY t (flowY s y) = flowY (t+s) y ∧
    HasDerivAt (fun r : ℝ => r) 1 t ∧
    HasDerivAt (fun r : ℝ => r^2/2) t t := by
  refine ⟨?_,?_,hasDerivAt_id t,?_⟩
  · unfold flowX flowY
    ring
  · unfold flowY
    ring
  · convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
    norm_num

/-- Squared norm of the nine different nonconstant monomial coefficients:
xy, y³, xz, y²z, x, y², xyz, y³z, z. -/
def genSq (a b c d e f : ℝ) : ℝ :=
  (2*(a-e))^2 + (-(a-e))^2 + (2*b)^2 + (-b)^2 + (2*c)^2 +
  (-c)^2 + (-2*d)^2 + d^2 + (2*f)^2

theorem generator_expansion (a b c d e f x y z : ℝ) :
    HasDerivAt
      (fun s : ℝ => phase (x+s*(a*y+b*z+c)) (y+s*(d*z+e)) (z+s*f))
      (2*(a-e)*x*y-(a-e)*y^3 + 2*b*x*z-b*y^2*z + 2*c*x-c*y^2
        -2*d*x*y*z+d*y^3*z+2*f*z) 0 := by
  let h (u v : ℝ) := (hasDerivAt_const (0:ℝ) u).add ((hasDerivAt_id (0:ℝ)).mul_const v)
  unfold phase
  convert (((h x (a*y+b*z+c)).sub (((h y (d*z+e)).pow 2).div_const 2)).pow 2).add
    ((h z f).pow 2) using 1
  dsimp
  ring

theorem gram_bounds (a b c d e f : ℝ) :
    genSq a b c d e f = 5*(a-e)^2+5*b^2+5*c^2+5*d^2+4*f^2 ∧
    4*(a^2+b^2+c^2+d^2+f^2) ≤ genSq a b c d 0 f ∧
    4*(c^2+e^2+f^2) ≤ genSq 0 0 c 0 e f := by
  unfold genSq
  refine ⟨by ring,?_,?_⟩ <;> nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d,sq_nonneg e]

/-- The affine map B acting after the orbit element; all coefficients are in
the same fixed window, including both translated center coordinates. -/
theorem physical_window {N t : ℝ} (hN : 2≤N) (h0 : 0≤t) (ht : t≤N) :
    (∀ x y : ℝ, flowX t x y / N^2 = (1/N^2)*x+(t/N^2)*y+t^2/(2*N^2)) ∧
    (∀ y : ℝ, flowY t y / N = (1/N)*y+t/N) ∧
    |1/N^2|≤1 ∧ |t/N^2|≤1 ∧ |t^2/(2*N^2)|≤1 ∧
    |1/N|≤1 ∧ |t/N|≤1 ∧ |(1:ℝ)/2|≤1 := by
  have hn : 0<N := by linarith
  have hnn : 1≤N^2 := by nlinarith [sq_nonneg (N-1)]
  have hn2 : N≤N^2 := by nlinarith [mul_nonneg hn.le (show 0≤N-1 by linarith)]
  have htt : t^2≤N^2 := pow_le_pow_left₀ h0 ht 2
  refine ⟨fun x y => ?_,fun y => ?_,?_,?_,?_,?_,?_,by rw [abs_of_nonneg (by norm_num : 0≤(1:ℝ)/2)]; norm_num⟩
  · unfold flowX
    field_simp
    ring
  · unfold flowY
    ring
  all_goals rw [abs_of_nonneg (by positivity)]
  all_goals apply (div_le_iff₀ (by positivity)).mpr
  all_goals nlinarith

/-- For every proposed uniform cap on the reciprocal of the raw cutoff and
every fixed c>0 choose an original orbit length N. Every T_cap bounding the
intrinsic length on this orbit violates that proposed cap. -/
theorem unbounded_raw_reciprocal {c : ℝ} (hc : 0<c) (K : ℝ) :
    ∃ N : ℝ, 2≤N ∧
      (∀ t∈Set.Icc (0:ℝ) N, ∀ x y z, phase (flowX t x y) (flowY t y) z = phase x y z) ∧
      (∀ t∈Set.Icc (0:ℝ) N, |1/N^2|≤1 ∧ |t/N^2|≤1 ∧ |t^2/(2*N^2)|≤1 ∧
        |1/N|≤1 ∧ |t/N|≤1 ∧ |(1:ℝ)/2|≤1) ∧
      ∀ T : ℝ, N≤T → K < (c/T^4)⁻¹ := by
  let N := max 2 (K*c+1)
  have hn : (2:ℝ)≤N := le_max_left ..
  refine ⟨N,hn,fun t _ => orbit_phase t,fun t ht => (physical_window hn ht.1 ht.2).2.2,?_⟩
  intro T hT
  rw [inv_div, (lt_div_iff₀ hc)]
  have ht : 1≤T := by linarith
  have ht2 : T≤T^2 := by nlinarith [mul_nonneg (by linarith : 0≤T) (by linarith : 0≤T-1)]
  have ht4 : T^2≤T^4 := by nlinarith only [mul_nonneg (sq_nonneg T) (by linarith : 0≤T^2-1),show T^2*T^2=T^4 by ring]
  linarith [le_max_right (2:ℝ) (K*c+1)]

end PaperI.RegularClockThreshold
