import PaperILean.CoefficientJetBounds
import PaperILean.GeneralAffineCharacter
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import PaperILean.CompleteJetNormEquivalence

/- Recovered Paper I sources from the 5 November archive. Only the map theorem of AffineCharacterUses is used. Import lists are merged and noncomputable sections closed. -/

/- historical-sources/LinearJetCoordinates_0727e5dc9c725ff4.lean -/
/-! Exactly three complete-parent coefficients are linear when k >= 1.
The bounds use the actual Euclidean linear jet B^T gradient F(c).
-/

open scoped BigOperators
open Matrix

noncomputable section
namespace PaperI

theorem exponent_eq_of_three_coordinates {e f : Fin 3 →₀ ℕ}
    (h0 : e 0 = f 0) (h1 : e 1 = f 1) (h2 : e 2 = f 2) : e = f := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem exponent_sum_one_exists_single (e : Fin 3 →₀ ℕ)
    (h : e.sum (fun _ n => n) = 1) : ∃ i : Fin 3, e = Finsupp.single i 1 := by
  have hsum : e 0 + (e 1 + e 2) = 1 := by
    rw [Finsupp.sum_fintype _ _ (by intro i; rfl)] at h
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, add_zero] using h
  by_cases h0 : e 0 = 1
  · have h1 : e 1 = 0 := by omega
    have h2 : e 2 = 0 := by omega
    refine ⟨0, exponent_eq_of_three_coordinates ?_ ?_ ?_⟩
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · by_cases h1 : e 1 = 1
    · have h00 : e 0 = 0 := by omega
      have h2 : e 2 = 0 := by omega
      refine ⟨1, exponent_eq_of_three_coordinates ?_ ?_ ?_⟩
      · simpa using h00
      · simpa using h1
      · simpa using h2
    · have h00 : e 0 = 0 := by omega
      have h11 : e 1 = 0 := by omega
      have h2 : e 2 = 1 := by omega
      refine ⟨2, exponent_eq_of_three_coordinates ?_ ?_ ?_⟩
      · simpa using h00
      · simpa using h11
      · simpa using h2

def linearMonomialIndex (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) : MonomialIndex k :=
  (monomialIndexEquiv k).symm ⟨Finsupp.single i 1, by
    simp [nonconstantExponentSet, hk]⟩

theorem monomialExponent_linearMonomialIndex (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) :
    monomialExponent (linearMonomialIndex k hk i) = Finsupp.single i 1 := by
  exact congrArg (fun e : nonconstantExponentSet k => e.val)
    ((monomialIndexEquiv k).apply_symm_apply ⟨Finsupp.single i 1, by
      simp [nonconstantExponentSet, hk]⟩)

theorem totalDegree_linearMonomialIndex (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) :
    totalDegree (linearMonomialIndex k hk i).val = 1 := by
  rw [← sum_monomialExponent, monomialExponent_linearMonomialIndex]
  simp

theorem card_linearMonomialIndices (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter (fun α : MonomialIndex k => totalDegree α.val = 1)).card = 3 := by
  classical
  let f : Fin 3 → {α : MonomialIndex k // totalDegree α.val = 1} :=
    fun i => ⟨linearMonomialIndex k hk i, totalDegree_linearMonomialIndex k hk i⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h := congrArg (fun α => monomialExponent α.val) hij
      change monomialExponent (linearMonomialIndex k hk i) =
        monomialExponent (linearMonomialIndex k hk j) at h
      rw [monomialExponent_linearMonomialIndex, monomialExponent_linearMonomialIndex] at h
      by_contra hne
      have hh := congrArg (fun e : Fin 3 →₀ ℕ => e i) h
      simp [Finsupp.single_apply, hne, Ne.symm hne] at hh
    · intro α
      rcases exponent_sum_one_exists_single (monomialExponent α.val)
        ((sum_monomialExponent α.val).trans α.property) with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      apply Subtype.ext
      apply monomialExponent_injective k
      rw [monomialExponent_linearMonomialIndex]
      exact hi.symm
  have hcard := Fintype.card_of_bijective hf
  rw [Fintype.card_subtype] at hcard
  simpa only [Fintype.card_fin] using hcard.symm

theorem affineJet_linear_coefficient_bound (k : ℕ) (c : PhysicalSpace)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (F : CoefficientSpace k) (K : ℝ)
    (hK : linearJetEuclideanNorm F c B ≤ K)
    (α : MonomialIndex k) (hα : totalDegree α.val = 1) :
    |affineCoefficientMap k c B F α| ≤ K := by
  rcases exponent_sum_one_exists_single (monomialExponent α)
    ((sum_monomialExponent α).trans hα) with ⟨i, hi⟩
  have hgrad : phaseCoordinateGradient (affineCoefficientMap k c B F) 0 i =
      MvPolynomial.coeff (Finsupp.single i 1)
        (coefficientPolynomial (affineCoefficientMap k c B F)) := by
    change MvPolynomial.eval 0 (MvPolynomial.pderiv i _) = _
    rw [MvPolynomial.eval_zero]
    exact constantCoeff_polynomialPartial i _
  rw [← coefficientPolynomial_coeff (affineCoefficientMap k c B F) α, hi,
    ← hgrad, phaseCoordinateGradient_affine]
  exact (abs_le_sqrt_sum_sq _ i).trans hK

end PaperI
end

/- historical-sources/AffineCharacterUses_50e22c1a2793b755.lean -/
open scoped BigOperators ENNReal NNReal Classical
open MeasureTheory

noncomputable section
namespace PaperI

theorem map_affineCoefficientMeasure_character (k : ℕ) (c : PhysicalSpace)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.det ≠ 0) :
    Measure.map (affineCoefficientMap k c B) (coefficientMeasure k) =
      ENNReal.ofReal (|B.det| ^ (-(chi k : ℝ))) • coefficientMeasure k := by
  rw [map_affineCoefficientMeasure k c B hB, affineCoefficientMap_abs_det]
  rw [Real.rpow_neg (abs_nonneg _) _, Real.rpow_natCast]

end PaperI
end

/- historical-sources/JetWindowVolume_339dc340ad1839d4.lean -/
/-! The fixed complete-parent coefficient-window estimate, Lemma 2.1(ii).

The constant is chosen from k,M before c,B,K. The window uses the Euclidean
linear jet and the actual coordinate HS norms of the higher tensors. The proof
uses component recovery and a containing box rather than claiming the unproved
two-sided symmetric-tensor coordinate isomorphism. No manuscript is modified.
The k >= 1 result covers the source context k >= 2 and the main range k >= 14.
-/

open scoped BigOperators ENNReal
open MeasureTheory Matrix

noncomputable section
namespace PaperI

def higherJetRadius (M : ℝ) : ℝ := max M 0 + 1

theorem higherJetRadius_nonneg (M : ℝ) : 0 ≤ higherJetRadius M := by
  unfold higherJetRadius
  linarith [le_max_right M 0]

theorem le_higherJetRadius (M : ℝ) : M ≤ higherJetRadius M := by
  unfold higherJetRadius
  linarith [le_max_left M 0]

def jetCoefficientRadius (k : ℕ) (K R : ℝ) (α : MonomialIndex k) : ℝ :=
  if totalDegree α.val = 1 then K else R

def jetCoefficientBox (k : ℕ) (K R : ℝ) : Set (CoefficientSpace k) :=
  Set.Icc (fun α => -jetCoefficientRadius k K R α) (jetCoefficientRadius k K R)

def nonlinearCoefficientCount (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun α : MonomialIndex k => totalDegree α.val ≠ 1)).card

def jetWindowConstant (k : ℕ) (M : ℝ) : ℝ :=
  8 * (2 * higherJetRadius M) ^ nonlinearCoefficientCount k

theorem jetWindowConstant_nonneg (k : ℕ) (M : ℝ) : 0 ≤ jetWindowConstant k M := by
  unfold jetWindowConstant
  exact mul_nonneg (by norm_num) (pow_nonneg
    (mul_nonneg (by norm_num) (higherJetRadius_nonneg M)) _)

def affineJetWindow (k : ℕ) (c : PhysicalSpace) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (K M : ℝ) : Set (CoefficientSpace k) :=
  {F | linearJetEuclideanNorm F c B ≤ K ∧
    ∑ r ∈ Finset.Icc 2 k, jetTensorHSNorm F c B r ≤ M}

theorem affineJetWindow_coefficient_bound (k : ℕ) (c : PhysicalSpace)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (K M : ℝ) (F : CoefficientSpace k)
    (hF : F ∈ affineJetWindow k c B K M) (α : MonomialIndex k) :
    |affineCoefficientMap k c B F α| ≤ jetCoefficientRadius k K (higherJetRadius M) α := by
  by_cases hα : totalDegree α.val = 1
  · simpa only [jetCoefficientRadius, if_pos hα] using
      affineJet_linear_coefficient_bound k c B F K hF.1 α hα
  · have hdegree : 2 ≤ totalDegree α.val := by
      have h := α.property.1
      omega
    simpa only [jetCoefficientRadius, if_neg hα] using
      (affineJet_nonlinear_coefficient_bound k c B F M hF.2 α hdegree).trans
        (le_higherJetRadius M)

theorem affineJetWindow_subset_box_preimage (k : ℕ) (c : PhysicalSpace)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (K M : ℝ) :
    affineJetWindow k c B K M ⊆
      affineCoefficientMap k c B ⁻¹' jetCoefficientBox k K (higherJetRadius M) := by
  intro F hF
  constructor
  · intro α
    exact (abs_le.mp (affineJetWindow_coefficient_bound k c B K M F hF α)).1
  · intro α
    exact (abs_le.mp (affineJetWindow_coefficient_bound k c B K M F hF α)).2

theorem measurableSet_jetCoefficientBox (k : ℕ) (K R : ℝ) :
    MeasurableSet (jetCoefficientBox k K R) := measurableSet_Icc

theorem jetCoefficientBox_measure (k : ℕ) (hk : 1 ≤ k) (K R : ℝ) :
    coefficientMeasure k (jetCoefficientBox k K R) =
      ENNReal.ofReal (2 * K) ^ 3 *
        ENNReal.ofReal (2 * R) ^ nonlinearCoefficientCount k := by
  classical
  rw [coefficientMeasure_eq_volume]
  unfold jetCoefficientBox
  rw [Real.volume_Icc_pi]
  calc
    ∏ α, ENNReal.ofReal (jetCoefficientRadius k K R α - -jetCoefficientRadius k K R α) =
        ∏ α : MonomialIndex k, if totalDegree α.val = 1 then
          ENNReal.ofReal (2 * K) else ENNReal.ofReal (2 * R) := by
      apply Finset.prod_congr rfl
      intro α hα
      by_cases h : totalDegree α.val = 1 <;> simp [jetCoefficientRadius, h, two_mul]
    _ = ENNReal.ofReal (2 * K) ^ 3 * ENNReal.ofReal (2 * R) ^ nonlinearCoefficientCount k := by
      rw [Finset.prod_ite]
      simp only [Finset.prod_const, card_linearMonomialIndices k hk, nonlinearCoefficientCount]

theorem jetCoefficientBox_measure_constant (k : ℕ) (hk : 1 ≤ k) (K M : ℝ) (hK : 1 ≤ K) :
    coefficientMeasure k (jetCoefficientBox k K (higherJetRadius M)) =
      ENNReal.ofReal (jetWindowConstant k M * K ^ 3) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hR0 : 0 ≤ 2 * higherJetRadius M := mul_nonneg (by norm_num) (higherJetRadius_nonneg M)
  have hconstant : ENNReal.ofReal (jetWindowConstant k M) =
      8 * ENNReal.ofReal (2 * higherJetRadius M) ^ nonlinearCoefficientCount k := by
    unfold jetWindowConstant
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow hR0]
    norm_num
  have htwok : ENNReal.ofReal (2 * K) = 2 * ENNReal.ofReal K := by
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [jetCoefficientBox_measure k hk, ENNReal.ofReal_mul (jetWindowConstant_nonneg k M),
    hconstant, ENNReal.ofReal_pow hK0, htwok, mul_pow]
  norm_num
  ring

theorem affineJet_window_volume_bound (k : ℕ) (hk : 1 ≤ k) (M : ℝ) (c : PhysicalSpace)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.det ≠ 0) (K : ℝ) (hK : 1 ≤ K) :
    coefficientMeasure k (affineJetWindow k c B K M) ≤
      ENNReal.ofReal (jetWindowConstant k M * K ^ 3 * |B.det| ^ (-(chi k : ℝ))) := by
  have hm : Measurable (affineCoefficientMap k c B) :=
    (affineCoefficientMap k c B).continuous_of_finiteDimensional.measurable
  calc
    coefficientMeasure k (affineJetWindow k c B K M) ≤
        coefficientMeasure k (affineCoefficientMap k c B ⁻¹'
          jetCoefficientBox k K (higherJetRadius M)) :=
      measure_mono (affineJetWindow_subset_box_preimage k c B K M)
    _ = ENNReal.ofReal (|B.det| ^ (-(chi k : ℝ))) *
        coefficientMeasure k (jetCoefficientBox k K (higherJetRadius M)) := by
      rw [← Measure.map_apply hm (measurableSet_jetCoefficientBox k K (higherJetRadius M)),
        map_affineCoefficientMeasure_character k c B hB, Measure.smul_apply, smul_eq_mul]
    _ = ENNReal.ofReal (jetWindowConstant k M * K ^ 3 * |B.det| ^ (-(chi k : ℝ))) := by
      rw [jetCoefficientBox_measure_constant k hk K M hK,
        ENNReal.ofReal_mul (mul_nonneg (jetWindowConstant_nonneg k M)
          (pow_nonneg (zero_le_one.trans hK) 3))]
      exact mul_comm _ _

theorem affineJet_window_volume_uniform (k : ℕ) (hk : 1 ≤ k) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : PhysicalSpace, ∀ B : Matrix (Fin 3) (Fin 3) ℝ,
      B.det ≠ 0 → ∀ K : ℝ, 1 ≤ K →
        coefficientMeasure k (affineJetWindow k c B K M) ≤
          ENNReal.ofReal (C * K ^ 3 * |B.det| ^ (-(chi k : ℝ))) := by
  refine ⟨jetWindowConstant k M, jetWindowConstant_nonneg k M, ?_⟩
  intro c B hB K hK
  exact affineJet_window_volume_bound k hk M c B hB K hK

end PaperI
end

/- historical-sources/HigherJetNormWindow_866a65fd1e6795e2.lean -/
/-! The nonlinear coefficient window by the original symmetric-tensor norm route.

The first tensor is removed before applying complete-jet norm equivalence, so
its bound K does not enter the radius of the higher coefficients. This retains
exactly three growing linear coordinates in the subsequent volume argument.
-/

noncomputable section
open scoped BigOperators
open Matrix
namespace PaperI

/-- Retain precisely the tensors of orders 2 through k. -/
def higherSymmetricJetPart (k : ℕ) (T : CompleteSymmetricJets k) :
    CompleteSymmetricJets k := fun r => if r.val = 0 then 0 else T r

/-- Reconstruct the coefficient vector after removing the first tensor. -/
def higherJetCoefficientPart (k : ℕ) (F : CoefficientSpace k) : CoefficientSpace k :=
  symmetricJetCoefficientMap k (higherSymmetricJetPart k (completeJetSymmetricMap k F))

theorem completeJetSymmetricMap_higherJetCoefficientPart (k : ℕ)
    (F : CoefficientSpace k) :
    completeJetSymmetricMap k (higherJetCoefficientPart k F) =
      higherSymmetricJetPart k (completeJetSymmetricMap k F) :=
  symmetricJetCoefficientMap_right_inverse k _

theorem iteratedFDeriv_higherJetCoefficientPart (k : ℕ) (F : CoefficientSpace k)
    (n : ℕ) (hn : 2 ≤ n) (hnk : n ≤ k) :
    iteratedFDeriv ℝ n (phase (higherJetCoefficientPart k F)) 0 =
      iteratedFDeriv ℝ n (phase F) 0 := by
  cases n with
  | zero => omega
  | succ n =>
    let r : Fin k := ⟨n, by omega⟩
    have hr : r.val ≠ 0 := by dsimp [r]; omega
    have h := congrArg Subtype.val
      (congrFun (completeJetSymmetricMap_higherJetCoefficientPart k F) r)
    simp only [higherSymmetricJetPart, if_neg hr] at h
    exact h

theorem higherJetCoefficientPart_eq_of_degree_ge_two (k : ℕ)
    (F : CoefficientSpace k) (α : MonomialIndex k) (hα : 2 ≤ totalDegree α.val) :
    higherJetCoefficientPart k F α = F α := by
  have hlen : (coordinateDerivativeOrder (monomialExponent α)).length =
      totalDegree α.val := by rw [coordinateDerivativeOrder_length, sum_monomialExponent]
  have h := congrArg (fun T : TensorSpace
      (coordinateDerivativeOrder (monomialExponent α)).length =>
      T (fun j => Pi.single ((coordinateDerivativeOrder (monomialExponent α)).get j) (1 : ℝ)))
    (iteratedFDeriv_higherJetCoefficientPart k F _
      (by rw [hlen]; exact hα) (by rw [hlen]; exact α.property.2))
  dsimp only at h
  rw [iteratedFDeriv_phase_mixed_zero, iteratedFDeriv_phase_mixed_zero,
    coefficientPolynomial_coeff, coefficientPolynomial_coeff] at h
  have hpos := coordinateFactorialProduct_one_le (monomialExponent α)
  nlinarith

theorem jetTensorHSNorm_higherJetCoefficientPart (k : ℕ)
    (F : CoefficientSpace k) (r : Fin k) :
    jetTensorHSNorm (higherJetCoefficientPart k F) 0 1 (r.val + 1) =
      if r.val = 0 then 0 else jetTensorHSNorm F 0 1 (r.val + 1) := by
  have h := congrArg Subtype.val
    (congrFun (completeJetSymmetricMap_higherJetCoefficientPart k F) r)
  by_cases hr : r.val = 0
  · simp only [higherSymmetricJetPart, if_pos hr] at h
    change iteratedFDeriv ℝ (r.val + 1) (phase (higherJetCoefficientPart k F)) 0 = 0 at h
    simp [jetTensorHSNorm, jetTensorComponent, h, hr]
  · simp only [higherSymmetricJetPart, if_neg hr] at h
    change iteratedFDeriv ℝ (r.val + 1) (phase (higherJetCoefficientPart k F)) 0 =
      iteratedFDeriv ℝ (r.val + 1) (phase F) 0 at h
    simp only [if_neg hr, jetTensorHSNorm, jetTensorComponent, h]

theorem jetTensorHSNorm_affine_positive (k : ℕ) (F : CoefficientSpace k)
    (c : PhysicalSpace) (B : Matrix (Fin 3) (Fin 3) ℝ) (r : ℕ) :
    jetTensorHSNorm (affineCoefficientMap k c B F) 0 1 (r + 1) =
      jetTensorHSNorm F c B (r + 1) := by
  unfold jetTensorHSNorm jetTensorComponent
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.one_mulVec]
  rw [iteratedFDeriv_phase_affine_zero_positive]

/-- After removing the first tensor, the complete HS norm is bounded solely by
k and the higher-tensor budget; no linear-jet bound is used. -/
theorem completeJetHSNorm_higher_affine_bound (k : ℕ) (F : CoefficientSpace k)
    (c : PhysicalSpace) (B : Matrix (Fin 3) (Fin 3) ℝ) (M : ℝ)
    (hM : ∑ r ∈ Finset.Icc 2 k, jetTensorHSNorm F c B r ≤ M) :
    completeJetHSNorm (higherJetCoefficientPart k (affineCoefficientMap k c B F)) 0 1 ≤
      ((k : ℝ) + 1) * higherJetRadius M := by
  let H := higherJetCoefficientPart k (affineCoefficientMap k c B F)
  have hR := higherJetRadius_nonneg M
  have heach (r : Fin k) : jetTensorHSNorm H 0 1 (r.val + 1) ≤ higherJetRadius M := by
    dsimp [H]
    rw [jetTensorHSNorm_higherJetCoefficientPart]
    split_ifs with hr
    · exact hR
    · rw [jetTensorHSNorm_affine_positive]
      have hmem : r.val + 1 ∈ Finset.Icc 2 k := by
        apply Finset.mem_Icc.mpr
        constructor <;> omega
      exact (Finset.single_le_sum (fun n _ => jetTensorHSNorm_nonneg F c B n) hmem).trans
        (hM.trans (le_higherJetRadius M))
  change Real.sqrt (∑ r : Fin k, (jetTensorHSNorm H 0 1 (r.val + 1)) ^ 2) ≤ _
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hs : ∑ r : Fin k, (jetTensorHSNorm H 0 1 (r.val + 1)) ^ 2 ≤
        (k : ℝ) * (higherJetRadius M) ^ 2 := by
      calc
        _ ≤ ∑ _r : Fin k, (higherJetRadius M)^2 := by
          apply Finset.sum_le_sum
          intro r _
          exact pow_le_pow_left₀ (jetTensorHSNorm_nonneg H 0 1 _) (heach r) 2
        _ = _ := by simp
    have hk : (k : ℝ) ≤ ((k : ℝ) + 1)^2 := by
      nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ (k : ℝ) * (higherJetRadius M)^2 := hs
      _ ≤ ((k : ℝ) + 1)^2 * (higherJetRadius M)^2 :=
        mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = (((k : ℝ) + 1) * higherJetRadius M)^2 := by ring

/-- Original norm-equivalence boundedness of all higher normalized coefficients.
The radius is chosen before the center, frame, phase, and linear budget. -/
theorem exists_higherJet_coefficient_radius (k : ℕ) (M : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (c : PhysicalSpace) (B : Matrix (Fin 3) (Fin 3) ℝ)
      (F : CoefficientSpace k),
      (∑ r ∈ Finset.Icc 2 k, jetTensorHSNorm F c B r ≤ M) →
      ∀ α : MonomialIndex k, 2 ≤ totalDegree α.val →
        |affineCoefficientMap k c B F α| ≤ R := by
  obtain ⟨C, hC, hnorm⟩ := completeJet_norm_equivalence k
  have hCpos : 0 < C := by linarith
  refine ⟨C * (((k : ℝ) + 1) * higherJetRadius M), by
    have := higherJetRadius_nonneg M
    positivity, ?_⟩
  intro c B F hM α hα
  let H := higherJetCoefficientPart k (affineCoefficientMap k c B F)
  have hcoef : |affineCoefficientMap k c B F α| ≤ coefficientEuclideanNorm H := by
    rw [← higherJetCoefficientPart_eq_of_degree_ge_two k (affineCoefficientMap k c B F) α hα]
    exact abs_le_sqrt_sum_sq H α
  have hnormH : coefficientEuclideanNorm H ≤ C * completeJetHSNorm H 0 1 := by
    exact (inv_mul_le_iff₀ hCpos).mp (hnorm H).1
  exact hcoef.trans (hnormH.trans (mul_le_mul_of_nonneg_left
    (completeJetHSNorm_higher_affine_bound k F c B M hM) hCpos.le))

end PaperI
end

/- historical-sources/OriginalJetWindowVolume_2e7731e54bb44bc7.lean -/
/-! Manuscript I, Lemma `an:character` (ii), original proof at I199.

The higher coefficient radius comes from the symmetric-tensor norm-equivalence
argument in `HigherJetNormWindow`. Exactly three linear coordinates grow with K;
the containing cube loses only an absolute factor. The affine coefficient change
then supplies |det B|^(-chi k). Constants precede the center, frame, and K.
-/

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Matrix
namespace PaperI

/-- The three linear coordinates account for the full K^3 factor. -/
theorem jetCoefficientBox_measure_scaled (k : ℕ) (hk : 1 ≤ k) (K R : ℝ)
    (hK : 0 ≤ K) (hR : 0 ≤ R) :
    coefficientMeasure k (jetCoefficientBox k K R) =
      ENNReal.ofReal ((8 * (2 * R)^nonlinearCoefficientCount k) * K^3) := by
  rw [jetCoefficientBox_measure k hk,
    ← ENNReal.ofReal_pow (mul_nonneg (by norm_num) hK),
    ← ENNReal.ofReal_pow (mul_nonneg (by norm_num) hR),
    ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num) hK) 3)]
  congr 1
  ring

/-- The manuscript's bounded-jet window estimate, now by its original
symmetric-tensor norm-equivalence and coefficient-change argument. -/
theorem affineJet_window_volume_original_norm_route (k : ℕ) (hk : 1 ≤ k) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : PhysicalSpace, ∀ B : Matrix (Fin 3) (Fin 3) ℝ,
      B.det ≠ 0 → ∀ K : ℝ, 1 ≤ K →
        coefficientMeasure k (affineJetWindow k c B K M) ≤
          ENNReal.ofReal (C * K^3 * |B.det|^(-(chi k : ℝ))) := by
  obtain ⟨R, hR, hcoeff⟩ := exists_higherJet_coefficient_radius k M
  let C : ℝ := 8 * (2 * R)^nonlinearCoefficientCount k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro c B hB K hK
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hsub : affineJetWindow k c B K M ⊆
      affineCoefficientMap k c B ⁻¹' jetCoefficientBox k K R := by
    intro F hF
    have hb (α : MonomialIndex k) :
        |affineCoefficientMap k c B F α| ≤ jetCoefficientRadius k K R α := by
      by_cases hα : totalDegree α.val = 1
      · simpa only [jetCoefficientRadius, if_pos hα] using
          affineJet_linear_coefficient_bound k c B F K hF.1 α hα
      · have hα2 : 2 ≤ totalDegree α.val := by
          have hα1 := α.property.1
          omega
        simpa only [jetCoefficientRadius, if_neg hα] using hcoeff c B F hF.2 α hα2
    exact ⟨fun α => (abs_le.mp (hb α)).1, fun α => (abs_le.mp (hb α)).2⟩
  have hm : Measurable (affineCoefficientMap k c B) :=
    (affineCoefficientMap k c B).continuous_of_finiteDimensional.measurable
  calc
    coefficientMeasure k (affineJetWindow k c B K M) ≤
        coefficientMeasure k (affineCoefficientMap k c B ⁻¹' jetCoefficientBox k K R) :=
      measure_mono hsub
    _ = ENNReal.ofReal (|B.det|^(-(chi k : ℝ))) *
        coefficientMeasure k (jetCoefficientBox k K R) := by
      rw [← Measure.map_apply hm (measurableSet_jetCoefficientBox k K R),
        map_affineCoefficientMeasure_character k c B hB, Measure.smul_apply, smul_eq_mul]
    _ = ENNReal.ofReal (C * K^3 * |B.det|^(-(chi k : ℝ))) := by
      rw [jetCoefficientBox_measure_scaled k hk K R hK0 hR,
        ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hK0 3))]
      exact mul_comm _ _

end PaperI
end

#print axioms PaperI.affineJet_window_volume_original_norm_route
