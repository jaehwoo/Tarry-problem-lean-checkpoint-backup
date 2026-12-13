import PaperILean.QSamplingReadout

/-! Paper I I1877--I1893, the whole Q sampling proposition. -/
noncomputable section
open scoped BigOperators
namespace PaperI.QSamplingBound
open QRepresentation QSamplingChains QSamplingMonomials QSamplingQuotient QSamplingReadout
  QSamplingExponent

local instance (k : ℕ) : AddCommGroup (Homogeneous ℝ k) := (Homogeneous ℝ k).addCommGroup
local instance (k : ℕ) : Module ℝ (Homogeneous ℝ k) := (Homogeneous ℝ k).module
local instance (k : ℕ) : DecidableEq (Tuples k) := Classical.decEq _
local instance (k : ℕ) : DecidableEq (SampleIndex k) := Classical.decEq _
local instance (k : ℕ) : DecidableEq (MonomialIndex k) := Classical.decEq _

private theorem natural_grade_lift {k : ℕ} (μ : MonomialIndex k) :
    monomialGrade (liftIndex μ) =
      3*(monomialExponent μ 0 : ℝ) + 2*(monomialExponent μ 1 : ℝ) + (monomialExponent μ 2 : ℝ) := by
  change ((3 * (liftedExponent k (monomialExponent μ)) (0 : Fin 3).castSucc +
    2 * (liftedExponent k (monomialExponent μ)) (1 : Fin 3).castSucc +
    (liftedExponent k (monomialExponent μ)) (2 : Fin 3).castSucc : ℕ) : ℝ) = _
  simp only [liftedExponent_castSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

private theorem natural_exponent_eq_weight_loss {k M : ℕ}
    (ρ : MonomialIndex k → Fin M × MonomialIndex k) :
    diagonalExponent ρ 3 2 1 = (∑ μ : MonomialIndex k, monomialGrade (liftIndex μ)) -
      ∑ μ : MonomialIndex k, monomialGrade (liftIndex (ρ μ).2) := by
  have hs (i : Fin 3) : (∑ μ : MonomialIndex k, (monomialExponent μ i : ℝ)) = chi k :=
    SelectedRowWeightArithmetic.real_monomial_coordinate_sum k i
  simp only [natural_grade_lift, Finset.sum_add_distrib, ← Finset.mul_sum, hs,
    diagonalExponent, coordinateTotal]
  ring

private theorem gain_over_shortened_lengths (M k : ℕ) :
    (∑ q : Tuples k, MixedGain.chainGain M (shortenedLength q)) = EQGain.EQ M k := by
  classical
  rw [EQGain.EQ_shortened]
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Tuples k))
    (fun q => MixedGain.chainGain M (shortenedLength q)) (Finset.mem_univ (top k)),
    shortenedLength_top]
  congr 1
  have hg : (∑ q ∈ (Finset.univ.erase (top k)), MixedGain.chainGain M (shortenedLength q)) =
      ∑ q ∈ (Finset.univ.erase (top k)), MixedGain.chainGain M (EQGain.quadLength q.val) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [shortenedLength_other (Finset.mem_erase.mp hq).1]
  rw [hg]
  let f : EQGain.QuadIndex → ℝ := fun q => MixedGain.chainGain M (EQGain.quadLength q)
  have hleft := Finset.sum_erase_add (Finset.univ : Finset (Tuples k))
    (fun q => f q.val) (Finset.mem_univ (top k))
  have hright := Finset.sum_erase_add (EQGain.quadIndices k) f (EQGain.topIndex_mem k)
  change (∑ q ∈ Finset.univ.erase (top k), f q.val) =
    ∑ q ∈ (EQGain.quadIndices k).erase (EQGain.topIndex k), f q
  apply add_right_cancel (b := f (EQGain.topIndex k))
  rw [← show f (top k).val = f (EQGain.topIndex k) from rfl, hleft]
  change (∑ q : Tuples k, f q.val) =
    (∑ q ∈ (EQGain.quadIndices k).erase (EQGain.topIndex k), f q) + f (EQGain.topIndex k)
  rw [hright]
  exact Finset.sum_coe_sort (EQGain.quadIndices k) f

private theorem exact_grade_gain (M k : ℕ) :
    ((∑ a : SampleIndex k, chainGrade (originalIndex a)) -
      ∑ a : SampleIndex k, chainGrade (outputIndex M a)) = EQGain.EQ M k := by
  rw [← gain_over_shortened_lengths]
  let start (j : Tuples k) : ℝ := (3*(k : ℝ) - (highest j : ℝ))/2 + (chainOffset j : ℝ)
  have h₁ (a : SampleIndex k) : chainGrade (originalIndex a) = start a.1 + (a.2.val : ℝ) := by
    simp only [chainGrade, originalIndex, Nat.cast_add, start]
    ring
  have h₂ (a : SampleIndex k) : chainGrade (outputIndex M a) = start a.1 + (↑(a.2.val / M) : ℝ) := by
    simp only [chainGrade, outputIndex, Nat.cast_add, start]
    ring
  simp only [h₁, h₂]
  exact QChainSampling.total_grade_loss shortenedLength M start

/-- I1837--I1841 for the exact translation-normalized Q matrix. The selected
minor uses all original input columns and has the exact natural exponent. -/
theorem exists_natural_minor (sl2 : PublishedSL2Classification)
    (cubic : QCovariantMultiplicity.PublishedBinaryCubicCovariants)
    (hermite : BalancedHermite.PublishedHermiteUniqueness) (k M : ℕ)
    (hM : 2 ≤ M) (nodes : Fin M → ℝ) (hnodes : Function.Injective nodes) :
    ∃ ρ : MonomialIndex k ↪ (Fin M × MonomialIndex k),
      ((sampleMatrix k nodes).submatrix (⇑ρ) id).det ≠ 0 ∧
        diagonalExponent ρ 3 2 1 = EQGain.EQ M k := by
  classical
  have hM0 : 0 < M := by omega
  obtain ⟨b, hL, hW⟩ := exists_real_chains sl2 cubic k
  let rows := sampleMatrix k nodes
  let combos := rowCombination b hM0
  let e := physicalIndexEquiv b
  let eR := Fintype.equivFin (Fin M × MonomialIndex k)
  let eC := Fintype.equivFin (MonomialIndex k)
  let R := rows.submatrix (⇑eR.symm) (⇑eC.symm)
  let C := combos.submatrix (e ∘ eC.symm) (⇑eR.symm)
  let rowWeight (r : Fin M × MonomialIndex k) : ℝ := monomialGrade (liftIndex r.2)
  let cap (i : SampleIndex k) : ℝ := chainGrade (outputIndex M i)
  have hinj := virtualReadout_injective hermite b hL hW hM0 nodes hnodes
  have hdet := ConicMatrixExtraction.eval_matrix_det_ne_zero (virtualReadout b hM0 nodes) hinj e
  let V : Matrix (MonomialIndex k) (MonomialIndex k) ℝ :=
    fun i j => virtualReadout b hM0 nodes (Pi.single j 1) (e i)
  have hcomp : (C*R) = V.submatrix (⇑eC.symm) (⇑eC.symm) := by
    unfold C R
    rw [Matrix.submatrix_mul_equiv]
    change (rowCombination b hM0 * sampleMatrix k nodes).submatrix (e ∘ eC.symm) (⇑eC.symm) = _
    rw [rowCombination_mul b hW]
    rfl
  have hdetC : (C*R).det ≠ 0 := by
    rw [hcomp, Matrix.det_submatrix_equiv_self]
    exact hdet
  have hsupport (i : Fin (Fintype.card (MonomialIndex k)))
      (r : Fin (Fintype.card (Fin M × MonomialIndex k))) (h : C i r ≠ 0) :
      rowWeight (eR.symm r) = cap (e (eC.symm i)) :=
    (rowCombination_support b hW hM0 _ _ h).2
  obtain ⟨ρFin, hd, hu, _⟩ := RowTransfer.weighted_row_selection R C
    (rowWeight ∘ eR.symm) (cap ∘ e ∘ eC.symm) hdetC (fun i r h => (hsupport i r h).le)
  let ρ : MonomialIndex k ↪ (Fin M × MonomialIndex k) :=
    ⟨fun μ => eR.symm (ρFin (eC μ)), eR.symm.injective.comp (ρFin.injective.comp eC.injective)⟩
  have hminor : (rows.submatrix (⇑ρ) id).det ≠ 0 := by
    have hm : (rows.submatrix (⇑ρ) id).submatrix (⇑eC.symm) (⇑eC.symm) =
        R.submatrix (⇑ρFin) id := by
      ext i j
      change rows (eR.symm (ρFin (eC (eC.symm i)))) (eC.symm j) = _
      rw [eC.apply_symm_apply]
      rfl
    rwa [← hm, Matrix.det_submatrix_equiv_self] at hd
  refine ⟨ρ,hminor,?_⟩
  have he (μ : MonomialIndex k) : rowWeight (ρ μ) = cap (e μ) := by
    have hr := hsupport (eC μ) (ρFin (eC μ)) (hu (eC μ))
    simpa only [Equiv.symm_apply_apply] using hr
  rw [natural_exponent_eq_weight_loss, input_grade_sum b hW]
  change _ - (∑ μ : MonomialIndex k, rowWeight (ρ μ)) = _
  simp only [he, Equiv.sum_comp e]
  exact exact_grade_gain M k

/-- Paper I, Proposition I1877--I1886, for arbitrary fixed distinct real nodes.
The only three external theorem interfaces are the cited complex sl₂
classification, binary-cubic covariants and ordinary Hermite uniqueness. -/
theorem q_sampling_bound (sl2 : PublishedSL2Classification)
    (cubic : QCovariantMultiplicity.PublishedBinaryCubicCovariants)
    (hermite : BalancedHermite.PublishedHermiteUniqueness) (k M : ℕ)
    (hk : 2 ≤ k) (hM : 2 ≤ M) (nodes : Fin M → ℝ) (hnodes : Function.Injective nodes)
    (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ∃ ρ : MonomialIndex k ↪ (Fin M × MonomialIndex k),
      ((sampleMatrix k nodes).submatrix (⇑ρ) id).det ≠ 0 ∧
      min u (min v w) * EQGain.EQ M k ≤ diagonalExponent ρ (u+v+w) (v+w) w ∧
      min u (min v w) * ((13/4 : ℝ)*(1-(M : ℝ)⁻¹) * (chi k : ℝ)) ≤
        min u (min v w) * EQGain.EQ M k := by
  obtain ⟨ρ, hd, heq⟩ := exists_natural_minor sl2 cubic hermite k M hM nodes hnodes
  refine ⟨ρ,hd,?_,?_⟩
  · rw [← heq]
    exact anisotropic_ge_natural nodes ρ hd u v w
  · have hg : 0 ≤ min u (min v w) := le_min hu (le_min hv hw)
    have hm : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have h₁ : 0 ≤ 1 - (M : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hm)
    have hAQ : (13/4 : ℝ) * (chi k : ℝ) ≤ (AQ.AQ k : ℝ) := by
      rw [EQGain.AQ_literal_real]
      exact AQ.cubic_chain_gain_lower_bound_literal_real k hk
    apply mul_le_mul_of_nonneg_left _ hg
    calc
      (13/4 : ℝ)*(1-(M : ℝ)⁻¹) * (chi k : ℝ) =
        (1-(M : ℝ)⁻¹) * ((13/4 : ℝ) * (chi k : ℝ)) := by ring
      _ ≤ (1-(M : ℝ)⁻¹) * (AQ.AQ k : ℝ) := mul_le_mul_of_nonneg_left hAQ h₁
      _ ≤ EQGain.EQ M k := EQGain.eq_bound k M hM

end PaperI.QSamplingBound
