import RUVSampleData

/-! Source-coordinate stability from the finite minor library, specialized
to the nine d-chart minors. The integer exponents retain both signs. -/
noncomputable section
open PaperI
namespace PaperII.UVChart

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
    (e : Fin 3 → ℤ) (he : (∑ i, (e i).natAbs : ℕ) ≤ 630) :
    P ^ (-(630 * A)) ≤ |∏ i, s i ^ e i| := by
  have hpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hcast : ((∑ i, (e i).natAbs : ℕ) : ℝ) ≤ 630 := by exact_mod_cast he
  exact ((signed_scale_bound hpos s hs e).mono hP (by nlinarith)).lower hpos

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
  change SamplingScaling.entry 7 _ _ _ _ = _
  rw [diagonalState_sourceShift, diagonalState_sourceLinear s hs,
    SamplingScaling.entry_conjugate s hs]
  change _ * _ * minorMatrix m h i j = _
  ring

theorem minorMatrix_weight_factor (m : Model) (s : Fin 3 → ℝ)
    (hs : ∀ i, s i ≠ 0) :
    (∏ i : Fin (Finite78.size78 7), (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹) *
        (∏ j : Fin (Finite78.size78 7), SamplingScaling.rowWeight s (inputEquiv j)) =
      ∏ a : Fin 3, s a ^ ((210 : ℤ) - (exponents m a : ℤ)) := by
  classical
  rw [Finset.prod_inv_distrib, finite_weight_product, finite_weight_product]
  have hin (a : Fin 3) : (∑ j : Fin (Finite78.size78 7), ((inputEquiv j).val a).val) = 210 := by
    simpa only [inputEquiv_apply] using congrFun inputExponentSums a
  simp only [hin, fun a => congrFun (rowExponentSums m) a]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  simpa only [div_eq_mul_inv, mul_comm] using
    (zpow_natCast_sub_natCast₀ (hs a) 210 (exponents m a)).symm

theorem minorMatrix_diagonal_det (m : Model) (h : Fin (sampleCount m) → Fin 6 → ℝ)
    (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    (minorMatrix m (fun t => diagonalState s (h t))).det =
      (∏ a : Fin 3, s a ^ ((210 : ℤ) - (exponents m a : ℤ))) * (minorMatrix m h).det := by
  exact det_scale_of_entry_equality (minorMatrix m h)
    (minorMatrix m (fun t => diagonalState s (h t)))
    (fun i => (SamplingScaling.rowWeight s (literalRows m i).2)⁻¹)
    (fun j => SamplingScaling.rowWeight s (inputEquiv j))
    (∏ a : Fin 3, s a ^ ((210 : ℤ) - (exponents m a : ℤ)))
    (minorMatrix_diagonal_entries m h s hs) (minorMatrix_weight_factor m s hs)

theorem model_exponent_loss_nat (m : Model) :
    (∑ a : Fin 3, ((210 : ℤ) - (exponents m a : ℤ)).natAbs) ≤ 630 := by
  cases m <;> decide

theorem minorMatrix_diagonal_lower (m : Model) (h : Fin (sampleCount m) → Fin 6 → ℝ)
    (P A b : ℝ) (hP : 1 ≤ P) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (s : Fin 3 → ℝ) (hs : ∀ i, TwoSidedPowerBound P A (s i))
    (hdet : b ≤ |(minorMatrix m h).det|) :
    P ^ (-(630*A)) * b ≤ |(minorMatrix m (fun t => diagonalState s (h t))).det| := by
  rw [minorMatrix_diagonal_det m h s (fun i => (hs i).1), abs_mul]
  exact mul_le_mul (signed_scale_lower hP hA s hs _ (model_exponent_loss_nat m))
    hdet hb (abs_nonneg _)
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

theorem continuous_det_function (n : ℕ) :
    Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
  continuous_id.matrix_det

theorem continuous_minorDet (m : Model) :
    Continuous (fun h : Fin (sampleCount m) → Fin 6 → ℝ => (minorMatrix m h).det) :=
  (continuous_det_function (Finite78.size78 7)).comp (continuous_minorMatrix m)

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
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => min (δ j) (expected j / 2)) ⟨Cert.L4,Finset.mem_univ _⟩
  let ε := min (δ i) (expected i / 2) / 2
  have hε : 0 < ε := half_pos (hpositive i)
  have hεm (j) : ε < min (δ j) (expected j / 2) :=
    (half_lt_self (hpositive i)).trans_le (hi j (Finset.mem_univ _))
  obtain ⟨K, hK⟩ := exists_uniform_inverse_power ε hε
  refine ⟨K, ?_⟩
  intro P hP m h hh
  have hm : ε < δ m ∧ ε < expected m / 2 :=
    lt_min_iff.mp (hεm m)
  have hsmall : P ^ (-(K : ℝ)) < ε := hK P hP
  have hkeep := hstable m h (fun t j => (hh t j).trans (hsmall.trans hm.1).le)
  rw [htable m] at hkeep
  exact ⟨hkeep, (hsmall.trans hm.2).le.trans hkeep⟩

#print axioms minorMatrix_diagonal_det
#print axioms minorMatrix_diagonal_lower
#print axioms model_neighborhood_from_table
#print axioms continuous_minorDet
#print axioms continuous_det_function
#print axioms exists_uniform_inverse_power
#print axioms model_exponent_loss_nat
#print axioms minorMatrix_weight_factor
#print axioms minorMatrix_diagonal_entries
#print axioms det_scale_of_entry_equality
#print axioms det_row_column_scale
#print axioms finite_weight_product
#print axioms continuous_coordinate_neighborhood
#print axioms signed_scale_lower
#print axioms signed_scale_bound
#print axioms diagonalState_error
#print axioms scaled_coordinate_error
#print axioms diagonalState_sourceLinear
#print axioms diagonalState_sourceShift
#print axioms diagonalState_inverse_reverse
#print axioms diagonalState_inverse
#print axioms TwoSidedPowerBound.lower
#print axioms TwoSidedPowerBound.zpow
#print axioms TwoSidedPowerBound.pow
#print axioms TwoSidedPowerBound.two
#print axioms TwoSidedPowerBound.div
#print axioms TwoSidedPowerBound.mul
#print axioms TwoSidedPowerBound.inv
#print axioms TwoSidedPowerBound.one
#print axioms TwoSidedPowerBound.mono
#print axioms TwoSidedPowerBound.of_window
end PaperII.UVChart
