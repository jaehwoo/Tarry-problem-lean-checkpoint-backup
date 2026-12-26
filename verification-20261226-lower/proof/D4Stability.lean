import D4Core
import OrderPi
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import PaperILean.OriginalHaarOrbitPolynomial
import PaperILean.SamplingScalingStage
/- From PortfolioMinorStability.lean -/

/-! S852: actual state neighborhoods and signed significant-rate changes for
the ten literal quartic minors. The finite determinant certificates are supplied
by the separately checked literal matrices, not by an external assumption. -/

noncomputable section
open scoped BigOperators

namespace PaperI.PortfolioMinorStability

/-- A nonzero real number and its reciprocal have the stated power bounds. -/
def TwoSidedPowerBound (P A x : ℝ) : Prop :=
  x ≠ 0 ∧ |x| ≤ P ^ A ∧ |x⁻¹| ≤ P ^ A

theorem TwoSidedPowerBound.of_window {P A x : ℝ} (hP : 0 < P)
    (hlo : P ^ (-A) ≤ |x|) (hhi : |x| ≤ P ^ A) :
    TwoSidedPowerBound P A x := by
  have hx : 0 < |x| := (Real.rpow_pos_of_pos hP _).trans_le hlo
  refine ⟨abs_pos.mp hx, hhi, ?_⟩
  rw [abs_inv]
  calc
    |x|⁻¹ ≤ (P ^ (-A))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hP _) hlo
    _ = P ^ A := by rw [Real.rpow_neg hP.le, inv_inv]

theorem TwoSidedPowerBound.mono {P A B x : ℝ} (hx : TwoSidedPowerBound P A x)
    (hP : 1 ≤ P) (hAB : A ≤ B) : TwoSidedPowerBound P B x :=
  ⟨hx.1, hx.2.1.trans (Real.rpow_le_rpow_of_exponent_le hP hAB),
    hx.2.2.trans (Real.rpow_le_rpow_of_exponent_le hP hAB)⟩

theorem TwoSidedPowerBound.one (P : ℝ) : TwoSidedPowerBound P 0 1 := by
  norm_num [TwoSidedPowerBound]

theorem TwoSidedPowerBound.inv {P A x : ℝ} (hx : TwoSidedPowerBound P A x) :
    TwoSidedPowerBound P A x⁻¹ := by
  exact ⟨inv_ne_zero hx.1, hx.2.2, by simpa using hx.2.1⟩

theorem TwoSidedPowerBound.mul {P A B x y : ℝ} (hP : 0 < P)
    (hx : TwoSidedPowerBound P A x) (hy : TwoSidedPowerBound P B y) :
    TwoSidedPowerBound P (A + B) (x * y) := by
  refine ⟨mul_ne_zero hx.1 hy.1, ?_, ?_⟩
  · rw [abs_mul, Real.rpow_add hP]
    exact mul_le_mul hx.2.1 hy.2.1 (abs_nonneg _) (Real.rpow_nonneg hP.le _)
  · rw [mul_inv_rev, abs_mul, Real.rpow_add hP]
    calc
      |y⁻¹| * |x⁻¹| ≤ P ^ B * P ^ A :=
        mul_le_mul hy.2.2 hx.2.2 (abs_nonneg _) (Real.rpow_nonneg hP.le _)
      _ = P ^ A * P ^ B := mul_comm _ _

theorem TwoSidedPowerBound.div {P A B x y : ℝ} (hP : 0 < P)
    (hx : TwoSidedPowerBound P A x) (hy : TwoSidedPowerBound P B y) :
    TwoSidedPowerBound P (A + B) (x / y) := by
  simpa only [div_eq_mul_inv] using hx.mul hP hy.inv

theorem TwoSidedPowerBound.two {P : ℝ} (hP : 2 ≤ P) :
    TwoSidedPowerBound P 1 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · simpa using hP
  · rw [abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹), Real.rpow_one]
    norm_num
    linarith

theorem TwoSidedPowerBound.pow {P A x : ℝ} (hP : 0 < P)
    (hx : TwoSidedPowerBound P A x) (n : ℕ) :
    TwoSidedPowerBound P (A * (n : ℝ)) (x ^ n) := by
  refine ⟨pow_ne_zero _ hx.1, ?_, ?_⟩
  · rw [abs_pow, Real.rpow_mul_natCast hP.le]
    exact pow_le_pow_left₀ (abs_nonneg _) hx.2.1 n
  · rw [← inv_pow, abs_pow, Real.rpow_mul_natCast hP.le]
    exact pow_le_pow_left₀ (abs_nonneg _) hx.2.2 n

theorem TwoSidedPowerBound.zpow {P A x : ℝ} (hP : 0 < P)
    (hx : TwoSidedPowerBound P A x) (n : ℤ) :
    TwoSidedPowerBound P (A * (n.natAbs : ℝ)) (x ^ n) := by
  cases n with
  | ofNat n => simpa only [Int.natAbs_ofNat, zpow_natCast] using hx.pow hP n
  | negSucc n =>
      simpa only [Int.natAbs_negSucc, zpow_negSucc] using (hx.pow hP (n + 1)).inv

theorem TwoSidedPowerBound.lower {P A x : ℝ} (hP : 0 < P)
    (hx : TwoSidedPowerBound P A x) : P ^ (-A) ≤ |x| := by
  rw [Real.rpow_neg hP.le]
  have hi := inv_anti₀ (abs_pos.mpr (inv_ne_zero hx.1)) hx.2.2
  simpa only [abs_inv, inv_inv] using hi

/-- Literal original-coordinate diagonal conjugation, including translations. -/
def diagonalState (s : Fin 3 → ℝ) (g : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![s 0 / s 1 * g 0, s 0 / s 2 * g 1, s 0 * g 2,
    s 1 / s 2 * g 3, s 1 * g 4, s 2 * g 5]

theorem diagonalState_inverse (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0)
    (g : Fin 6 → ℝ) :
    diagonalState (fun i => (s i)⁻¹) (diagonalState s g) = g := by
  funext j
  fin_cases j <;> simp [diagonalState] <;> field_simp [hs] <;> ring

theorem diagonalState_inverse_reverse (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0)
    (g : Fin 6 → ℝ) :
    diagonalState s (diagonalState (fun i => (s i)⁻¹) g) = g := by
  simpa only [inv_inv] using
    diagonalState_inverse (fun i => (s i)⁻¹) (fun i => inv_ne_zero (hs i)) g

theorem diagonalState_sourceShift (s : Fin 3 → ℝ) (g : Fin 6 → ℝ) :
    SamplingScaling.sourceShift (diagonalState s g) =
      SamplingScaling.conjugateShift s (SamplingScaling.sourceShift g) := by
  funext i
  fin_cases i <;> simp [SamplingScaling.sourceShift, SamplingScaling.conjugateShift,
    diagonalState, Matrix.mulVec_diagonal]

theorem diagonalState_sourceLinear (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0)
    (g : Fin 6 → ℝ) :
    SamplingScaling.sourceLinear (diagonalState s g) =
      SamplingScaling.conjugateLinear s (SamplingScaling.sourceLinear g) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SamplingScaling.sourceLinear, SamplingScaling.conjugateLinear,
      diagonalState, Matrix.diagonal_mul, Matrix.mul_diagonal, div_eq_mul_inv, hs] <;> ring

theorem scaled_coordinate_error {c a b M δ : ℝ} (hM : |c| ≤ M)
    (hδ : |a - b| ≤ δ) : |c * a - c * b| ≤ M * δ := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul hM hδ (abs_nonneg _) ((abs_nonneg c).trans hM)

theorem diagonalState_error {P A δ : ℝ} (hP : 1 ≤ P) (hA : 0 ≤ A)
    (s : Fin 3 → ℝ) (hs : ∀ i, TwoSidedPowerBound P A (s i))
    (g h : Fin 6 → ℝ) (herr : ∀ j, |g j - h j| ≤ δ) :
    ∀ j, |diagonalState s g j - diagonalState s h j| ≤ P ^ (2 * A) * δ := by
  have hpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hd (i j : Fin 3) : |s i / s j| ≤ P ^ (2 * A) := by
    simpa only [two_mul] using ((hs i).div hpos (hs j)).2.1
  have ht (i : Fin 3) : |s i| ≤ P ^ (2 * A) :=
    ((hs i).mono hP (by linarith)).2.1
  intro j
  fin_cases j
  · exact scaled_coordinate_error (hd 0 1) (herr 0)
  · exact scaled_coordinate_error (hd 0 2) (herr 1)
  · exact scaled_coordinate_error (ht 0) (herr 2)
  · exact scaled_coordinate_error (hd 1 2) (herr 3)
  · exact scaled_coordinate_error (ht 1) (herr 4)
  · exact scaled_coordinate_error (ht 2) (herr 5)

theorem signed_scale_bound {P A : ℝ} (hP : 0 < P)
    (s : Fin 3 → ℝ) (hs : ∀ i, TwoSidedPowerBound P A (s i))
    (e : Fin 3 → ℤ) :
    TwoSidedPowerBound P (A * (∑ i, (e i).natAbs : ℕ)) (∏ i, s i ^ e i) := by
  have h := (((hs 0).zpow hP (e 0)).mul hP ((hs 1).zpow hP (e 1))).mul hP
    ((hs 2).zpow hP (e 2))
  simpa only [Fin.sum_univ_three, Fin.prod_univ_three, Nat.cast_add,
    mul_add, mul_assoc] using h

theorem signed_scale_lower {P A : ℝ} (hP : 1 ≤ P) (hA : 0 ≤ A)
    (s : Fin 3 → ℝ) (hs : ∀ i, TwoSidedPowerBound P A (s i))
    (e : Fin 3 → ℤ) (he : (∑ i, (e i).natAbs : ℕ) ≤ 90) :
    P ^ (-(90 * A)) ≤ |∏ i, s i ^ e i| := by
  have hpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hcast : ((∑ i, (e i).natAbs : ℕ) : ℝ) ≤ 90 := by exact_mod_cast he
  exact ((signed_scale_bound hpos s hs e).mono hP (by nlinarith)).lower hpos

open PortfolioSlopes

/-- Significant generator coordinates in the source order `(A,C,T_x,D,T_y,T_z)`. -/
def coreRateIndices : Model → Finset (Fin 6)
  | .mf => {0, 5}
  | .pf => {1, 5}
  | .cf5 | .cf4 | .ce | .cd => {0, 3, 5}
  | .pa => {0, 4}
  | .me => {1, 4}
  | .le => {0, 3, 4}
  | .md => {2, 3, 5}

def CoreRateWindow (m : Model) (P r : ℝ) (v : Fin 6 → ℝ) : Prop :=
  ∀ i ∈ coreRateIndices m, P ^ (-r) ≤ |v i| ∧ |v i| ≤ P ^ r

/-- The actual constant-generator flows, before any diagonal normalization. -/
def coreState (m : Model) (v : Fin 6 → ℝ) (t : ℝ) : Fin 6 → ℝ :=
  match m with
  | .mf => ![v 0*t, 0, 0, 0, 0, v 5*t]
  | .pf => ![0, v 1*t, v 1*v 5*t^2/2, 0, 0, v 5*t]
  | .cf5 | .cf4 | .ce | .cd =>
      ![v 0*t, v 0*v 3*t^2/2, v 0*v 3*v 5*t^3/6,
        v 3*t, v 3*v 5*t^2/2, v 5*t]
  | .pa => ![v 0*t, 0, v 0*v 4*t^2/2, 0, v 4*t, 0]
  | .me => ![0, v 1*t, 0, 0, v 4*t, 0]
  | .le => ![v 0*t, v 0*v 3*t^2/2, v 0*v 4*t^2/2, v 3*t, v 4*t, 0]
  | .md => ![0, 0, v 2*t, v 3*t, v 3*v 5*t^2/2, v 5*t]

def coreModelStates (m : Model) (v : Fin 6 → ℝ) (t : Fin (sampleCount m)) : Fin 6 → ℝ :=
  coreState m v t.val

def coreScale (m : Model) (v : Fin 6 → ℝ) : Fin 3 → ℝ :=
  match m with
  | .mf => ![v 0, 1, v 5]
  | .pf => ![v 1*v 5, 1, v 5]
  | .cf5 | .cf4 | .ce | .cd => ![v 0*v 3*v 5, v 3*v 5, v 5]
  | .pa => ![v 0*v 4/2, v 4, 1]
  | .me => ![v 1, v 4, 1]
  | .le => ![v 0*v 4, v 4, v 4/v 3]
  | .md => ![v 2, v 3*v 5, v 5]

theorem coreScale_bound (m : Model) (P r : ℝ) (hP : 2 ≤ P) (hr : 0 ≤ r)
    (v : Fin 6 → ℝ) (hv : CoreRateWindow m P r v) :
    ∀ i, TwoSidedPowerBound P (3*r+1) (coreScale m v i) := by
  have hpos : 0 < P := by linarith
  have hone : 1 ≤ P := by linarith
  have one := (TwoSidedPowerBound.one P).mono hone (show 0 ≤ 3*r+1 by linarith)
  have rate (i : Fin 6) (hi : i ∈ coreRateIndices m) : TwoSidedPowerBound P r (v i) :=
    TwoSidedPowerBound.of_window hpos (hv i hi).1 (hv i hi).2
  cases m with
  | mf =>
      have h0 := rate 0 (by simp [coreRateIndices])
      have h5 := rate 5 (by simp [coreRateIndices])
      intro i; fin_cases i
      · exact h0.mono hone (by linarith)
      · exact one
      · exact h5.mono hone (by linarith)
  | pf =>
      have h1 := rate 1 (by simp [coreRateIndices])
      have h5 := rate 5 (by simp [coreRateIndices])
      intro i; fin_cases i
      · exact (h1.mul hpos h5).mono hone (by linarith)
      · exact one
      · exact h5.mono hone (by linarith)
  | cf5 | cf4 | ce | cd =>
      have h0 := rate 0 (by simp [coreRateIndices])
      have h3 := rate 3 (by simp [coreRateIndices])
      have h5 := rate 5 (by simp [coreRateIndices])
      intro i; fin_cases i
      · exact ((h0.mul hpos h3).mul hpos h5).mono hone (by linarith)
      · exact (h3.mul hpos h5).mono hone (by linarith)
      · exact h5.mono hone (by linarith)

  | pa =>
      have h0 := rate 0 (by simp [coreRateIndices])
      have h4 := rate 4 (by simp [coreRateIndices])
      intro i; fin_cases i
      · exact ((h0.mul hpos h4).div hpos (TwoSidedPowerBound.two hP)).mono hone
          (by linarith)
      · exact h4.mono hone (by linarith)
      · exact one
  | me =>
      have h1 := rate 1 (by simp [coreRateIndices])
      have h4 := rate 4 (by simp [coreRateIndices])
      intro i; fin_cases i
      · exact h1.mono hone (by linarith)
      · exact h4.mono hone (by linarith)
      · exact one
  | le =>
      have h0 := rate 0 (by simp [coreRateIndices])
      have h3 := rate 3 (by simp [coreRateIndices])
      have h4 := rate 4 (by simp [coreRateIndices])
      intro i; fin_cases i
      · exact (h0.mul hpos h4).mono hone (by linarith)
      · exact h4.mono hone (by linarith)
      · exact (h4.div hpos h3).mono hone (by linarith)
  | md =>
      have h2 := rate 2 (by simp [coreRateIndices])
      have h3 := rate 3 (by simp [coreRateIndices])
      have h5 := rate 5 (by simp [coreRateIndices])
      intro i; fin_cases i
      · exact h2.mono hone (by linarith)
      · exact (h3.mul hpos h5).mono hone (by linarith)
      · exact h5.mono hone (by linarith)

/-- The operator norm of the actual matrix on Euclidean three-space. -/
def matrixEuclideanOpNorm (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) M‖

theorem diagonal_matrix_norm_bound (s : Fin 3 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∀ i, |s i| ≤ B) : matrixEuclideanOpNorm (Matrix.diagonal s) ≤ B := by
  unfold matrixEuclideanOpNorm
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  have hy (i : Fin 3) :
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.diagonal s) x i = s i * x i := by
    change Matrix.mulVec (Matrix.diagonal s) (fun j => x j) i = s i * x i
    exact Matrix.mulVec_diagonal s _ i
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hy, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hs i) 2)
    (sq_nonneg _)

theorem coreScale_matrix_bounds (m : Model) (P r : ℝ) (hP : 2 ≤ P) (hr : 0 ≤ r)
    (v : Fin 6 → ℝ) (hv : CoreRateWindow m P r v) :
    matrixEuclideanOpNorm (Matrix.diagonal (coreScale m v)) ≤ P ^ (3*r+1) ∧
      matrixEuclideanOpNorm (Matrix.diagonal (fun i => (coreScale m v i)⁻¹)) ≤
        P ^ (3*r+1) := by
  have hp : 0 ≤ P ^ (3*r+1) := Real.rpow_nonneg (by linarith) _
  have hb := coreScale_bound m P r hP hr v hv
  exact ⟨diagonal_matrix_norm_bound _ _ hp (fun i => (hb i).2.1),
    diagonal_matrix_norm_bound _ _ hp (fun i => (hb i).2.2)⟩

def normalizedState (m : Model) (t : ℝ) : Fin 6 → ℝ :=
  match m with
  | .mf => ![t,0,0,0,0,t]
  | .pf => ![0,t,t^2/2,0,0,t]
  | .cf5 | .cf4 | .ce | .cd => ![t,t^2/2,t^3/6,t,t^2/2,t]
  | .pa => ![2*t,0,t^2,0,t,0]
  | .me => ![0,t,0,0,t,0]
  | .le => ![t,t^2/2,t^2/2,t,t,0]
  | .md => ![0,0,t,t,t^2/2,t]

theorem modelStates_eq_normalized (m : Model) (t : Fin (sampleCount m)) :
    modelStates m t = normalizedState m t.val := by
  funext j
  cases m <;> fin_cases j <;>
    simp [modelStates, modelStatesQ, normalizedStateQ, normalizedState]

theorem coreState_eq_diagonal (m : Model) (v : Fin 6 → ℝ) (t : ℝ)
    (hv : ∀ i ∈ coreRateIndices m, v i ≠ 0) :
    coreState m v t = diagonalState (coreScale m v) (normalizedState m t) := by
  cases m with
  | mf =>
      ext j; fin_cases j <;> simp [coreState, diagonalState, coreScale, normalizedState]
  | pf =>
      have h5 := hv 5 (by decide)
      ext j; fin_cases j <;>
        simp [coreState, diagonalState, coreScale, normalizedState] <;>
        field_simp [h5]
  | cf5 | cf4 | ce | cd =>
      have h3 := hv 3 (by decide)
      have h5 := hv 5 (by decide)
      ext j; fin_cases j <;>
        simp [coreState, diagonalState, coreScale, normalizedState] <;>
        field_simp [h3, h5]
      ring_nf
      simp
  | pa =>
      have h4 := hv 4 (by decide)
      ext j; fin_cases j <;>
        simp [coreState, diagonalState, coreScale, normalizedState] <;>
        field_simp [h4]
      ring
  | me =>
      ext j; fin_cases j <;> simp [coreState, diagonalState, coreScale, normalizedState]
  | le =>
      have h3 := hv 3 (by decide)
      have h4 := hv 4 (by decide)
      ext j; fin_cases j <;>
        simp [coreState, diagonalState, coreScale, normalizedState] <;>
        field_simp [h3, h4]
      ring
  | md =>
      have h5 := hv 5 (by decide)
      ext j; fin_cases j <;>
        simp [coreState, diagonalState, coreScale, normalizedState] <;>
        field_simp [h5]

theorem coreModelStates_eq_diagonal (m : Model) (v : Fin 6 → ℝ)
    (hv : ∀ i ∈ coreRateIndices m, v i ≠ 0) :
    coreModelStates m v = fun t => diagonalState (coreScale m v) (modelStates m t) := by
  funext t
  rw [modelStates_eq_normalized]
  exact coreState_eq_diagonal m v t.val hv

theorem continuous_coordinate_neighborhood {n : ℕ}
    (F : (Fin n → Fin 6 → ℝ) → ℝ) (hF : Continuous F)
    (g : Fin n → Fin 6 → ℝ) (hg : F g ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : Fin n → Fin 6 → ℝ,
      (∀ t j, |h t j - g t j| ≤ δ) → |F g| / 2 ≤ |F h| := by
  have hp : 0 < |F g| / 2 := div_pos (abs_pos.mpr hg) (by norm_num)
  obtain ⟨ε, hε, he⟩ := Metric.continuousAt_iff.mp hF.continuousAt (|F g| / 2) hp
  refine ⟨ε / 2, by positivity, ?_⟩
  intro h hh
  have hnorm : ‖h - g‖ ≤ ε / 2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro t
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hh t j
  have hdist : dist h g < ε := by rw [dist_eq_norm]; linarith
  have hval := he hdist
  rw [Real.dist_eq] at hval
  have hrev : |F g| - |F h| ≤ |F h - F g| := by
    simpa only [abs_sub_comm] using abs_sub_abs_le_abs_sub (F g) (F h)
  linarith

attribute [local irreducible] inputIndex inputEquiv literalRows modelStatesQ

theorem finite_weight_product {ι : Type*} [Fintype ι] {k : ℕ}
    (ν : ι → MonomialIndex k) (s : Fin 3 → ℝ) :
    (∏ i, SamplingScaling.rowWeight s (ν i)) =
      ∏ a : Fin 3, s a ^ (∑ i, ((ν i).val a).val) := by
  classical
  unfold SamplingScaling.rowWeight
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]

theorem det_row_column_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (r c : ι → ℝ) :
    (Matrix.det fun i j => r i * (c j * M i j)) =
      ((∏ i, r i) * (∏ j, c j)) * M.det := by
  calc
    _ = (∏ i, r i) * Matrix.det (fun i j => c j * M i j) :=
      Matrix.det_mul_column r (fun i j => c j * M i j)
    _ = (∏ i, r i) * ((∏ j, c j) * M.det) :=
      congrArg (fun z : ℝ => (∏ i, r i) * z) (Matrix.det_mul_row c M)
    _ = _ := (mul_assoc _ _ _).symm

theorem det_scale_of_entry_equality {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (r c : ι → ℝ) (z : ℝ)
    (hentries : N = fun i j => r i * (c j * M i j))
    (hfactor : (∏ i, r i) * (∏ j, c j) = z) :
    N.det = z * M.det := by
  exact (congrArg Matrix.det hentries).trans
    ((det_row_column_scale M r c).trans
      (congrArg (fun w : ℝ => w * M.det) hfactor))

theorem minorMatrix_diagonal_entries (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    minorMatrix m (fun t => diagonalState s (h t)) =
      fun i j => (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹ *
        (SamplingScaling.rowWeight s (inputEquiv j) * minorMatrix m h i j) := by
  funext i j
  change SamplingScaling.entry 4 _ _ _ _ = _
  rw [diagonalState_sourceShift, diagonalState_sourceLinear s hs,
    SamplingScaling.entry_conjugate s hs]
  change _ * _ * minorMatrix m h i j = _
  ring

theorem minorMatrix_weight_factor (m : Model) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ≠ 0) :
    (∏ i : Fin 34, (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹) *
        (∏ j : Fin 34, SamplingScaling.rowWeight s (inputEquiv j)) =
      ∏ a : Fin 3, s a ^ ((35 : ℤ) - (exponents m a : ℤ)) := by
  classical
  rw [Finset.prod_inv_distrib, finite_weight_product, finite_weight_product]
  have hin (a : Fin 3) : (∑ j : Fin 34, ((inputEquiv j).val a).val) = 35 := by
    simpa only [inputEquiv_apply] using congrFun inputExponentSums a
  simp only [hin, fun a => congrFun (rowExponentSums m) a]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  simpa only [div_eq_mul_inv, mul_comm] using
    (zpow_natCast_sub_natCast₀ (hs a) 35 (exponents m a)).symm

theorem minorMatrix_diagonal_det (m : Model) (h : Fin (sampleCount m) → Fin 6 → ℝ)
    (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    (minorMatrix m (fun t => diagonalState s (h t))).det =
      (∏ a : Fin 3, s a ^ ((35 : ℤ) - (exponents m a : ℤ))) * (minorMatrix m h).det := by
  exact det_scale_of_entry_equality (minorMatrix m h)
    (minorMatrix m (fun t => diagonalState s (h t)))
    (fun i => (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹)
    (fun j => SamplingScaling.rowWeight s (inputEquiv j))
    (∏ a : Fin 3, s a ^ ((35 : ℤ) - (exponents m a : ℤ)))
    (minorMatrix_diagonal_entries m h s hs) (minorMatrix_weight_factor m s hs)

theorem model_exponent_loss_nat (m : Model) :
    (∑ a : Fin 3, ((35 : ℤ) - (exponents m a : ℤ)).natAbs) ≤ 90 := by
  cases m <;> decide

theorem minorMatrix_diagonal_lower (m : Model) (h : Fin (sampleCount m) → Fin 6 → ℝ)
    (P A b : ℝ) (hP : 1 ≤ P) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (s : Fin 3 → ℝ) (hs : ∀ i, TwoSidedPowerBound P A (s i))
    (hdet : b ≤ |(minorMatrix m h).det|) :
    P ^ (-(90*A)) * b ≤ |(minorMatrix m (fun t => diagonalState s (h t))).det| := by
  rw [minorMatrix_diagonal_det m h s (fun i => (hs i).1), abs_mul]
  exact mul_le_mul (signed_scale_lower hP hA s hs _ (model_exponent_loss_nat m))
    hdet hb (abs_nonneg _)

theorem minorMatrix_reflection_abs (m : Model) (h : Fin (sampleCount m) → Fin 6 → ℝ)
    (s : Fin 3 → ℝ) (hs : ∀ i, |s i| = 1) :
    |(minorMatrix m (fun t => diagonalState s (h t))).det| = |(minorMatrix m h).det| := by
  have hn : ∀ i, s i ≠ 0 := by
    intro i hi
    have := hs i
    simp [hi] at this
  rw [minorMatrix_diagonal_det m h s hn, abs_mul]
  have hz (i : Fin 3) (n : ℤ) : |s i ^ n| = 1 := by
    have h := norm_zpow (s i) n
    simpa only [Real.norm_eq_abs, hs i, one_zpow] using h
  simp only [Fin.prod_univ_three, abs_mul, hz, one_mul]

theorem exists_uniform_inverse_power (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ P : ℝ, 2 ≤ P → P ^ (-(K : ℝ)) < δ := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨K, ?_⟩
  intro P hP
  calc
    P ^ (-(K : ℝ)) ≤ (2 : ℝ) ^ (-(K : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hP (by exact neg_nonpos.mpr (Nat.cast_nonneg K))
    _ = (1 / 2 : ℝ) ^ K := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
      norm_num
    _ < δ := hK

theorem continuous_source_entry (μ ν : MonomialIndex 4) :
    Continuous (fun g : Fin 6 → ℝ =>
      SamplingScaling.entry 4 (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ) := by
  classical
  have he (g : Fin 6 → ℝ) :
      SamplingScaling.entry 4 (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ =
        originalUpperCoefficientPullback (Pi.single μ 1) g ν := by
    rw [SamplingScaling.entry_eq_coefficientMap]
    rfl
  have h := MvPolynomial.continuous_eval (p :=
    OriginalHaarOrbitPolynomial.orbitPolynomial (Pi.single μ 1) ν)
  simpa only [OriginalHaarOrbitPolynomial.orbitPolynomial_eval, ← he] using h

theorem actual_matrix_continuity (m : Model) :
    Continuous (fun h : Fin (sampleCount m) → Fin 6 → ℝ => minorMatrix m h) := by
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_source_entry (inputEquiv j) (literalRows m i).2).comp
      (continuous_apply (literalRows m i).1)

theorem continuous_det_function (n : ℕ) :
    Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
  continuous_id.matrix_det

theorem continuous_minorDet (m : Model) :
    Continuous (fun h : Fin (sampleCount m) → Fin 6 → ℝ => (minorMatrix m h).det) :=
  (continuous_det_function 34).comp (actual_matrix_continuity m)

/-- Continuity is applied to the actual ten state-coordinate determinant maps.
The finite table equality is supplied by the exact matrix certificates. -/
theorem model_neighborhood_from_table
    (htable : ∀ m : Model, |(minorMatrix m (modelStates m)).det| = expected m) :
    ∃ K : ℕ, ∀ (P : ℝ), 2 ≤ P → ∀ (m : Model)
      (h : Fin (sampleCount m) → Fin 6 → ℝ),
      (∀ t j, |h t j - modelStates m t j| ≤ P ^ (-(K : ℝ))) →
        expected m / 2 ≤ |(minorMatrix m h).det| ∧
          P ^ (-(K : ℝ)) ≤ |(minorMatrix m h).det| := by
  have hn (m : Model) : (minorMatrix m (modelStates m)).det ≠ 0 := by
    apply abs_pos.mp
    rw [htable m]
    exact expected_pos m
  choose δ hδ hstable using fun m : Model =>
    continuous_coordinate_neighborhood
      (fun h : Fin (sampleCount m) → Fin 6 → ℝ => (minorMatrix m h).det)
      (continuous_minorDet m) (modelStates m) (hn m)
  have hpositive (m : Model) : (0 : ℝ) < min (δ m) (expected m / 2) :=
    lt_min (hδ m) (div_pos (expected_pos m) (by norm_num))
  obtain ⟨ε, hε, hεm⟩ := Pi.exists_forall_pos_add_lt hpositive
  obtain ⟨K, hK⟩ := exists_uniform_inverse_power ε hε
  refine ⟨K, ?_⟩
  intro P hP m h hh
  have hm : ε < δ m ∧ ε < expected m / 2 :=
    lt_min_iff.mp (by simpa only [zero_add] using hεm m)
  have hsmall : P ^ (-(K : ℝ)) < ε := hK P hP
  have hkeep := hstable m h (fun t j => (hh t j).trans (hsmall.trans hm.1).le)
  rw [htable m] at hkeep
  exact ⟨hkeep, (hsmall.trans hm.2).le.trans hkeep⟩

theorem significant_rate_stability_from_table
    (htable : ∀ m : Model, |(minorMatrix m (modelStates m)).det| = expected m) :
    ∃ K : ℕ,
      (∀ (m : Model) (h : Fin (sampleCount m) → Fin 6 → ℝ),
        (∀ t j, |h t j - modelStates m t j| ≤ (2 : ℝ) ^ (-(K : ℝ))) →
          expected m / 2 ≤ |(minorMatrix m h).det|) ∧
      ∀ (P r : ℝ), 2 ≤ P → 0 ≤ r → ∀ (m : Model) (v : Fin 6 → ℝ),
        CoreRateWindow m P r v → ∀ h : Fin (sampleCount m) → Fin 6 → ℝ,
          (∀ t j, |h t j - coreModelStates m v t j| ≤
            P ^ (-((K : ℝ) + 2*(3*r+1)))) →
          P ^ (-((K : ℝ) + 90*(3*r+1))) ≤ |(minorMatrix m h).det| := by
  obtain ⟨K, hK⟩ := model_neighborhood_from_table htable
  refine ⟨K, fun m h hh => (hK 2 (by norm_num) m h hh).1, ?_⟩
  intro P r hP hr m v hv h hh
  let A : ℝ := 3*r+1
  let s : Fin 3 → ℝ := coreScale m v
  have hpos : 0 < P := by linarith
  have hone : 1 ≤ P := by linarith
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hs : ∀ i, TwoSidedPowerBound P A (s i) := coreScale_bound m P r hP hr v hv
  have hsn : ∀ i, s i ≠ 0 := fun i => (hs i).1
  have hvn : ∀ i ∈ coreRateIndices m, v i ≠ 0 := by
    intro i hi
    exact (TwoSidedPowerBound.of_window hpos (hv i hi).1 (hv i hi).2).1
  have hcore := coreModelStates_eq_diagonal m v hvn
  let q : Fin (sampleCount m) → Fin 6 → ℝ :=
    fun t => diagonalState (fun i => (s i)⁻¹) (h t)
  have hqc (t : Fin (sampleCount m)) :
      diagonalState (fun i => (s i)⁻¹) (coreModelStates m v t) = modelStates m t := by
    rw [hcore]
    exact diagonalState_inverse s hsn (modelStates m t)
  have hq : ∀ t j, |q t j - modelStates m t j| ≤ P ^ (-(K : ℝ)) := by
    intro t j
    have he := diagonalState_error hone hA (fun i => (s i)⁻¹)
      (fun i => (hs i).inv) (h t) (coreModelStates m v t) (hh t) j
    rw [hqc t] at he
    change |q t j - modelStates m t j| ≤ _ at he
    calc
      _ ≤ P ^ (2*A) * P ^ (-((K : ℝ) + 2*A)) := he
      _ = P ^ (-(K : ℝ)) := by
        rw [← Real.rpow_add hpos]
        congr 1
        ring
  have hdet := (hK P hP m q hq).2
  have hback : (fun t => diagonalState s (q t)) = h := by
    funext t
    exact diagonalState_inverse_reverse s hsn (h t)
  have hbound := minorMatrix_diagonal_lower m q P A (P ^ (-(K : ℝ))) hone hA
    (Real.rpow_nonneg hpos.le _) s hs hdet
  rw [hback] at hbound
  calc
    P ^ (-((K : ℝ) + 90*(3*r+1))) = P ^ (-(90*A)) * P ^ (-(K : ℝ)) := by
      rw [← Real.rpow_add hpos]
      congr 1
      dsimp [A]
      ring
    _ ≤ |(minorMatrix m h).det| := hbound

/-- One exponent controls the physical neighborhood, its determinant lower bound,
and the explicitly computed diagonal normalization and inverse. -/
theorem quantitative_rate_stability_from_table
    (htable : ∀ m : Model, |(minorMatrix m (modelStates m)).det| = expected m) :
    ∀ r : ℝ, 0 ≤ r → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : ℝ), 2 ≤ P → ∀ (m : Model) (v : Fin 6 → ℝ),
        CoreRateWindow m P r v →
        (coreModelStates m v =
          fun t => diagonalState (coreScale m v) (modelStates m t)) ∧
        (Matrix.diagonal (coreScale m v) *
          Matrix.diagonal (fun i => (coreScale m v i)⁻¹) = 1 ∧
          Matrix.diagonal (fun i => (coreScale m v i)⁻¹) *
            Matrix.diagonal (coreScale m v) = 1) ∧
        (matrixEuclideanOpNorm (Matrix.diagonal (coreScale m v)) ≤ P ^ C ∧
          matrixEuclideanOpNorm (Matrix.diagonal (fun i => (coreScale m v i)⁻¹)) ≤ P ^ C) ∧
        ∀ h : Fin (sampleCount m) → Fin 6 → ℝ,
          (∀ t j, |h t j - coreModelStates m v t j| ≤ P ^ (-C)) →
            P ^ (-C) ≤ |(minorMatrix m h).det| := by
  obtain ⟨K, _, hK⟩ := significant_rate_stability_from_table htable
  intro r hr
  let A : ℝ := 3*r+1
  let C : ℝ := (K : ℝ) + 90*A
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hkn : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro P hP m v hv
  have hpos : 0 < P := by linarith
  have hone : 1 ≤ P := by linarith
  have hs := coreScale_bound m P r hP hr v hv
  have hvn : ∀ i ∈ coreRateIndices m, v i ≠ 0 := by
    intro i hi
    exact (TwoSidedPowerBound.of_window hpos (hv i hi).1 (hv i hi).2).1
  have hb := coreScale_matrix_bounds m P r hP hr v hv
  have hac : A ≤ C := by dsimp [C]; nlinarith
  have hpac : P ^ A ≤ P ^ C := Real.rpow_le_rpow_of_exponent_le hone hac
  refine ⟨coreModelStates_eq_diagonal m v hvn,
    SamplingScaling.diagonal_inverse (coreScale m v) (fun i => (hs i).1),
    ⟨hb.1.trans hpac, hb.2.trans hpac⟩, ?_⟩
  intro h hh
  apply hK P r hP hr m v hv h
  have herr : P ^ (-C) ≤ P ^ (-((K : ℝ) + 2*(3*r+1))) := by
    apply Real.rpow_le_rpow_of_exponent_le hone
    dsimp [C, A]
    nlinarith
  exact fun t j => (hh t j).trans herr

end PaperI.PortfolioMinorStability
