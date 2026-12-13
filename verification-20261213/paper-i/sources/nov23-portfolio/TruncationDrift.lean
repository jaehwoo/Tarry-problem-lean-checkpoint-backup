import OriginalRegularPhase
import PaperILean.OriginalUpperBodyFlow
import PaperILean.OriginalUpperNormalPullback

noncomputable section
namespace PaperI.TruncationDrift

/-- Coordinates follow A,C,Tx,D,Ty,Tz in the original upper-affine frame. -/
def orbit (r t : ℝ) : Fin 6 → ℝ := ![t,0,t^2/2+r*t,0,t,0]
def speed (r : ℝ) : Fin 6 → ℝ := ![1,0,r,0,1,0]

def coefficients {k : ℕ} (hk : 4 ≤ k) (r : ℝ) : CoefficientSpace k :=
  originalUpperCoefficientPullback (RegularClockThreshold.quarticCoefficients hk) ![-r,0,0,0,0,0]

theorem phase_formula {k : ℕ} (hk : 4 ≤ k) (r : ℝ) (q : PhysicalSpace) :
    phase (coefficients hk r) q = (q 0-r*q 1-(q 1)^2/2)^2+(q 2)^2 := by
  rw [coefficients, originalUpperCoefficientPullback_phase,
    RegularClockThreshold.original_quartic_phase, RegularClockThreshold.original_quartic_phase]
  simp [originalUpperAffineEval,RegularClockThreshold.phase]
  ring

/-- The full normalized coefficient vector is fixed along the actual path. -/
theorem invariant {k : ℕ} (hk : 4 ≤ k) (r t : ℝ) :
    originalUpperCoefficientPullback (coefficients hk r) (orbit r t) = coefficients hk r := by
  apply phase_injective
  funext q
  rw [originalUpperCoefficientPullback_phase,phase_formula,phase_formula,phase_formula]
  simp [orbit,originalUpperAffineEval]
  ring

theorem initial (r : ℝ) : orbit r 0 = 0 := by
  ext i
  fin_cases i <;> simp [orbit]

theorem actual_body_equation (r t : ℝ) :
    HasDerivAt (orbit r) (originalUpperBodyVelocity (orbit r t) (speed r)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_id _
  · simpa [orbit,speed,originalUpperBodyVelocity] using hasDerivAt_const t (0:ℝ)
  · have h := (((hasDerivAt_id t).pow 2).div_const 2).add ((hasDerivAt_id t).const_mul r)
    convert h using 1 <;> simp [orbit,speed,originalUpperBodyVelocity] <;> ring
  · simpa [orbit,speed,originalUpperBodyVelocity] using hasDerivAt_const t (0:ℝ)
  · simpa [orbit,speed,originalUpperBodyVelocity] using hasDerivAt_id t
  · simpa [orbit,speed,originalUpperBodyVelocity] using hasDerivAt_const t (0:ℝ)

theorem relative_drift (r t : ℝ) :
    originalUpperRelativeFrame (orbit 0 t) (orbit r t) = ![0,0,r*t,0,0,0] := by
  ext i
  fin_cases i <;> simp [orbit,originalUpperRelativeFrame,originalUpperAffineComp,originalUpperAffineInv] <;> ring

/-- All entries of B composed with the path are bounded in a fixed window.
The diagonal is n^{-2}, n^{-1}, 1/2; the only off-diagonal entry is t/n². -/
theorem physical_window {n t r : ℝ} (hn : 2≤n) (ht : t∈Set.Icc (0:ℝ) n)
    (hr : r∈Set.Icc (0:ℝ) 1) :
    (∀ q : PhysicalSpace, originalUpperAffineEval (orbit r t) q 0 / n^2 =
      (1/n^2)*q 0+(t/n^2)*q 1+(t^2/2+r*t)/n^2) ∧
    (∀ q : PhysicalSpace, originalUpperAffineEval (orbit r t) q 1 / n =
      (1/n)*q 1+t/n) ∧
    (∀ q : PhysicalSpace, originalUpperAffineEval (orbit r t) q 2/2=q 2/2) ∧
    |1/n^2|≤1 ∧ |t/n^2|≤1 ∧ |(t^2/2+r*t)/n^2|≤1 ∧
    |1/n|≤1 ∧ |t/n|≤1 ∧ |(1:ℝ)/2|≤1 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := (RegularClockThreshold.physical_window hn ht.1 ht.2).2.2
  have hn' : 0<n := by linarith
  have hrt : r*t ≤ t := by simpa using mul_le_mul_of_nonneg_right hr.2 ht.1
  have hsq : t^2≤n^2 := pow_le_pow_left₀ ht.1 ht.2 2
  refine ⟨fun q => ?_,fun q => ?_,fun q => by simp [originalUpperAffineEval,orbit],h1,h2,?_,h4,h5,h6⟩
  · simp [orbit,originalUpperAffineEval]
    ring
  · simp [orbit,originalUpperAffineEval]
    ring
  · rw [abs_of_nonneg (div_nonneg (add_nonneg (by positivity) (mul_nonneg hr.1 ht.1)) (sq_nonneg n))]
    apply (div_le_iff₀ (sq_pos_of_pos hn')).mpr
    nlinarith [mul_nonneg hn'.le (show 0≤n-2 by linarith),ht.2]

/-- A positive raw Tx speed below any fixed floor can have arbitrarily large
endpoint error after it alone is deleted. Both paths start at the identity. -/
theorem no_fixed_raw_floor {δ : ℝ} (hδ : 0<δ) (K : ℝ) :
    ∃ r : ℝ, 0<r ∧ r<δ ∧ r≤1 ∧ orbit r 0=orbit 0 0 ∧
      ∃ H : ℝ, 2≤H ∧ K < |(originalUpperRelativeFrame (orbit 0 H) (orbit r H)) 2| := by
  let r := min δ 1/2
  have hmin : 0<min δ 1 := lt_min hδ (by norm_num)
  have hr : 0<r := by dsimp [r]; linarith
  refine ⟨r,hr,?_,?_,(initial r).trans (initial 0).symm,?_⟩
  · dsimp [r]; linarith [min_le_left δ (1:ℝ)]
  · dsimp [r]; linarith [min_le_right δ (1:ℝ)]
  · let H := max 2 ((K+1)/r)
    have hH : 2≤H := le_max_left ..
    have hcmp := (div_le_iff₀ hr).mp (le_max_right (2:ℝ) ((K+1)/r))
    refine ⟨H,hH,?_⟩
    rw [relative_drift]
    change K < |r*H|
    rw [abs_of_nonneg (mul_nonneg hr.le (by linarith))]
    change K+1 ≤ H*r at hcmp
    linarith [mul_comm r H]

end PaperI.TruncationDrift
