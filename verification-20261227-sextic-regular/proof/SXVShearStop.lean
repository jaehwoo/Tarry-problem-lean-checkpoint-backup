import CurveSlot
import PaperILean.IndexCombinatorics
import PaperILean.AugmentedOrbit
import PaperILean.DirectionalPolynomialDerivatives
import PaperILean.SampleMinorVolume
import PaperILean.TensorFrameBounds

/-! I1510–1514. For the field (z+e)(b∂x+∂y), division by z+e
uses the next higher z exponent at each step. All coefficients read
from the orbit are nonconstant, even to recover a constant of the
full directional derivative. The physical z column gives the same
translation direction on the physical block. -/
noncomputable section
open PaperI Matrix
namespace PaperII.SVChart

theorem stopped_factor (b e : ℝ) (F : MvPolynomial (Fin 3) ℝ) :
    affineFieldPolynomialMap (upperAffineFieldTranslation ![0,b,b*e,1,e,0])
      (upperAffineFieldLinear ![0,b,b*e,1,e,0]) F =
    (MvPolynomial.X 2 + MvPolynomial.C e) * directionalPolynomialPartial ![b,1,0] F := by
  simp [affineFieldPolynomialMap_apply,affineCoordinate,upperAffineFieldTranslation,
    upperAffineFieldLinear,directionalPolynomialPartial,Fin.sum_univ_succ,MvPolynomial.smul_eq_C_mul]
  ring

private theorem shifted_nonzero (m : Fin 3 →₀ ℕ) :
    Finsupp.single 2 1 + m ≠ 0 := by
  intro h
  have h2 := congrArg (fun a : Fin 3 →₀ ℕ => a 2) h
  simp at h2

theorem stopped_division {Q : MvPolynomial (Fin 3) ℝ} {e N : ℝ}
    (hQ : Q.totalDegree ≤ 5) (hn : 0 ≤ N)
    (hf : ∀ m : Fin 3 →₀ ℕ, m ≠ 0 →
      |MvPolynomial.coeff m ((MvPolynomial.X 2 + MvPolynomial.C e)*Q)| ≤ N)
    (m : Fin 3 →₀ ℕ) :
    |MvPolynomial.coeff m Q| ≤ (1+|e|)^6*N := by
  have rec_bound (n : ℕ) (l : Fin 3 →₀ ℕ) (hl : 6 ≤ l 2 + n) :
      |MvPolynomial.coeff l Q| ≤ (1+|e|)^n*N := by
    induction n generalizing l with
    | zero =>
      have hz : MvPolynomial.coeff l Q = 0 := by
        apply MvPolynomial.not_mem_support_iff.mp
        intro hm
        have := (exponent_le_sum l 2).trans ((MvPolynomial.le_totalDegree hm).trans hQ)
        omega
      rw [hz,abs_zero,pow_zero,one_mul]
      exact hn
    | succ n ih =>
      let p : Fin 3 →₀ ℕ := Finsupp.single 2 1 + l
      have hp : 6 ≤ p 2 + n := by
        have eq : p 2 = 1 + l 2 := by simp [p]
        omega
      have h := hf _ (shifted_nonzero l)
      rw [add_mul,MvPolynomial.coeff_add,MvPolynomial.coeff_X_mul,
        MvPolynomial.coeff_C_mul] at h
      have hu : 1 ≤ (1+|e|)^n := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
      calc
        _ = |MvPolynomial.coeff l Q + e*MvPolynomial.coeff p Q -
              e*MvPolynomial.coeff p Q| := by rw [add_sub_cancel_right]
        _ ≤ |MvPolynomial.coeff l Q + e*MvPolynomial.coeff p Q| +
              |e*MvPolynomial.coeff p Q| := abs_sub _ _
        _ ≤ (1+|e|)^n*N + |e| *((1+|e|)^n*N) := by
          rw [abs_mul]
          exact add_le_add (h.trans (le_mul_of_one_le_left hn hu))
            (mul_le_mul_of_nonneg_left (ih p hp) (abs_nonneg _))
        _ = _ := by rw [pow_succ]; ring
  exact rec_bound 6 m (by omega)

private theorem stopped_coeff (S : AugmentedState 6) (m : Fin 3 →₀ ℕ) :
    |MvPolynomial.coeff m (coefficientPolynomial S.1)| ≤ augmentedStateNorm S := by
  by_cases hz : MvPolynomial.coeff m (coefficientPolynomial S.1) = 0
  · rw [hz,abs_zero]
    exact augmentedStateNorm_nonneg _
  have hm := MvPolynomial.mem_support_iff.mpr hz
  have hs : m ∈ nonconstantExponentSet 6 :=
    (show (↑(coefficientPolynomial S.1).support ⊆ nonconstantExponentSet 6) from
      (coefficientPolynomialEquiv 6 S.1).property) hm
  let α := (monomialIndexEquiv 6).symm ⟨m,hs⟩
  have he : monomialExponent α = m :=
    congrArg Subtype.val ((monomialIndexEquiv 6).apply_symm_apply ⟨m,hs⟩)
  rw [← he,coefficientPolynomial_coeff]
  exact SampleMinorVolume.abs_le_coordinateL2Norm (augmentedStateCoordinates 6 S) (.inl α)

theorem stopped_phase (S : AugmentedState 6) (b e : ℝ) (α : MonomialIndex 6) :
    |directionalCoefficientMap 6 ![b,1,0] S.1 α| ≤
    (1+|e|)^6 * augmentedStateNorm (augmentedOrbitDifferential 6 S ![0,b,b*e,1,e,0]) := by
  rw [← coefficientPolynomial_coeff (directionalCoefficientMap 6 ![b,1,0] S.1) α,polynomial_directionalCoefficientMap,
    MvPolynomial.coeff_sub,MvPolynomial.coeff_C,if_neg (Ne.symm (monomialExponent_ne_zero α)),
    sub_zero]
  refine stopped_division ?_ (augmentedStateNorm_nonneg _) ?_ _
  · exact (totalDegree_directionalPolynomialPartial_le _ _).trans
      (Nat.sub_le_sub_right (coefficientPolynomial_totalDegree S.1) 1)
  · intro m hm
    let V : Fin 6 → ℝ := ![0,b,b*e,1,e,0]
    have hb := stopped_coeff (augmentedOrbitDifferential 6 S V) m
    change |MvPolynomial.coeff m (coefficientPolynomial
      (affineFieldCoefficientMap 6 (upperAffineFieldTranslation V) (upperAffineFieldLinear V) S.1))|
        ≤ _ at hb
    rw [coeff_affineFieldCoefficientMap _ _ _ _ hm,stopped_factor] at hb
    exact hb

theorem stopped_physical (S : AugmentedState 6) (b e : ℝ) (i : Fin 3) :
    (S.2.2 *ᵥ ![b,1,0]) i =
      (augmentedOrbitDifferential 6 S ![0,b,b*e,1,e,0]).2.2 i 2 := by
  change (S.2.2 *ᵥ ![b,1,0]) i =
    (S.2.2 * upperAffineFieldLinear ![0,b,b*e,1,e,0]) i 2
  simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,upperAffineFieldLinear]

theorem stopped_translation_le (S : AugmentedState 6) (b e : ℝ) :
    augmentedStateNorm
      (augmentedOrbitDifferential 6 S (upperAffineTranslationCoordinates ![b,1,0])) ≤
    10*(1+|e|)^6*augmentedStateNorm (augmentedOrbitDifferential 6 S ![0,b,b*e,1,e,0]) := by
  let T := augmentedOrbitDifferential 6 S ![0,b,b*e,1,e,0]
  let R := (1+|e|)^6*augmentedStateNorm T
  have hn := augmentedStateNorm_nonneg T
  have hr : augmentedStateNorm T ≤ R :=
    le_mul_of_one_le_left hn (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  have hc : Real.sqrt (Fintype.card (AugmentedCoordinateIndex 6) : ℝ) ≤ 10 := by
    have eq : Fintype.card (AugmentedCoordinateIndex 6) = 95 := by
      unfold AugmentedCoordinateIndex
      rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,
        Fintype.card_fin,card_monomialIndex]
      rfl
    rw [eq,Real.sqrt_le_iff]
    norm_num
  rw [mul_assoc,augmentedOrbit_translation]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (hn.trans hr))
  apply coordinateL2Norm_le_of_component_bound _ R (hn.trans hr)
  intro i
  rcases i with α | (j | ij)
  · exact stopped_phase S b e α
  · change |(S.2.2 *ᵥ ![b,1,0]) j| ≤ R
    rw [stopped_physical S b e j]
    exact (SampleMinorVolume.abs_le_coordinateL2Norm (augmentedStateCoordinates 6 T)
      (.inr (.inr (j,2)))).trans hr
  · change |(0:ℝ)| ≤ R
    rw [abs_zero]
    exact hn.trans hr

theorem stopped_lower {K : ℝ} {S : AugmentedState 6} (hK : 0 < K)
    (hstop : AugmentedTranslationStopped K S) (b e : ℝ) :
    K⁻¹ ≤ 10*(1+|e|)^6*coordinateL2Norm (augmentedOrbitMatrix 6 S *ᵥ ![0,b,b*e,1,e,0]) := by
  rw [augmentedOrbitMatrix_norm]
  refine le_trans ?_ (stopped_translation_le S b e)
  have hu : 1 ≤ physicalEuclideanNorm ![b,1,0] := by
    have h := SampleMinorVolume.abs_le_coordinateL2Norm ![b,1,0] 1
    change |(1:ℝ)| ≤ _ at h
    rw [abs_one] at h
    exact h
  have ht := ((augmentedTranslationStopped_iff_orbit K S).mp hstop).2 ![b,1,0]
  refine (sq_le_sq₀ (inv_nonneg.mpr hK.le) (augmentedStateNorm_nonneg _)).mp ?_
  refine le_trans ?_ ht
  have he : K ^ (-2:ℤ) = (K⁻¹)^2 := by
    change K ^ (-(↑(2:ℕ):ℤ)) = (K⁻¹)^2
    rw [_root_.zpow_neg,zpow_natCast,inv_pow]
  rw [he]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hu)

#print axioms stopped_factor
#print axioms stopped_division
#print axioms stopped_phase
#print axioms stopped_physical
#print axioms stopped_translation_le
#print axioms stopped_lower
#print axioms shifted_nonzero
#print axioms stopped_coeff
end PaperII.SVChart
