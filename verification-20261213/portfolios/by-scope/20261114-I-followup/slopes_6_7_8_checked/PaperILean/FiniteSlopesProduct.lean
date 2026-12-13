import PaperILean.FiniteSlopesActualData

namespace PaperI.FiniteSlopes

open Polynomial DetCertificate

noncomputable section

noncomputable def totalOrder (D : ℕ) : ℕ :=
  match D with
  | 6 => 73
  | 7 => 121
  | 8 => 189
  | 9 => 282
  | _ => 0

noncomputable def sourceMultiplicity (D : ℕ) : ℕ :=
  match D with
  | 6 => 3
  | 7 => 5
  | 8 => 5
  | 9 => 8
  | _ => 0

/-- Exact source quantification from I2440–2449 in the fixed Taylor-coordinate
normalization. The real exponent A gives the prescribed inverse-power lower bound
for the size a. -/
noncomputable def FiniteSlopeSelection (D : ℕ) (g : ℝ[X]) : Prop :=
  let p := slopePolynomial g (sourceMultiplicity D)
  p.natDegree ≤ totalOrder D ∧ p.eval 0 ≠ 0 ∧
  p.rootMultiplicity (-1) = sourceMultiplicity D ∧
    (∀ s : ℝ, s ≠ -1 → p.rootMultiplicity s ≤ 2) ∧
    (∃ N : ℕ, ∀ P C A a : ℝ, 2 ≤ P → 0 ≤ C → 0 ≤ A →
      0 < a → a ≤ 1 → P ^ (-A) ≤ a →
      ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Set.Icc 0 a) ∧ T.card = p.natDegree + 2 ∧
        ∀ w H r B e : ℝ, H ≤ w → 1 ≤ H → |r| + |B| ≤ P ^ C →
          P ^ (-C) ≤ |B| → |e| ≤ P ^ C * w →
          ∃ t ∈ T, |t * w / H| * H / w ≤ a ∧
            P ^ (-((N : ℝ) + (A+C) * sourceMultiplicity D + C * totalOrder D)) *
              H ^ (-(sourceMultiplicity D : ℤ)) ≤
                |sourceDet D (r/2) (B+r*(e+t*w/H))
                  (B*(e+t*w/H)+(r/2)*(e+t*w/H)^2)|)

private lemma prod_real_range (f : ℕ → ℝ) (n : ℕ) :
    ∏ i ∈ Finset.range n, f i = ((List.range n).map f).prod := by
  rw [Finset.prod_range, Fin.prod_univ_def, ← List.map_coe_finRange n, List.map_map]
  rfl

private lemma sum_nat_range (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  rw [Finset.sum_range, Fin.sum_univ_def, ← List.map_coe_finRange n, List.map_map]
  rfl

private theorem det_sigma_blocks {κ : Type*} {n : κ → ℕ}
    [Fintype κ] [DecidableEq κ] [LinearOrder κ]
    (M : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) :
    (Matrix.blockDiagonal' M).det = ∏ k, (M k).det := by
  have hTri := Matrix.blockTriangular_blockDiagonal' M
  rw [hTri.det_fintype]
  apply Finset.prod_congr rfl
  intro k hk
  let e : Fin (n k) ≃ {i : Sigma fun j => Fin (n j) // i.1 = k} :=
    { toFun := fun i => ⟨⟨k,i⟩,rfl⟩
      invFun := fun i => i.2 ▸ i.1.2
      left_inv := fun i => rfl
      right_inv := by
        rintro ⟨⟨l,i⟩,h⟩
        dsimp at h
        subst l
        rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  funext i j
  simp [Matrix.toSquareBlock, Matrix.toSquareBlockProp, Matrix.toBlock, e,
    Matrix.blockDiagonal'_apply]

/-- Full finite matrix in the bases grouped by source weight, with off-weight entries
set to zero by their verified coefficient equations. -/
noncomputable def orderedSourceMatrix (D : ℕ) (A B C : ℝ) :
    Matrix (Sigma fun w : Fin (2*D) => Fin (blockSize D (w.val+1)))
      (Sigma fun w : Fin (2*D) => Fin (blockSize D (w.val+1))) ℝ :=
  Matrix.blockDiagonal' fun w => Quadratic.normalMatrix
    (blockRow D (w.val+1)) (blockCol D (w.val+1)) A B C

theorem orderedSourceMatrix_det (D : ℕ) (A B C : ℝ) :
    (orderedSourceMatrix D A B C).det = sourceDet D A B C := by
  rw [orderedSourceMatrix, det_sigma_blocks, sourceDet, Finset.prod_range]
  rfl

private theorem weight_blockRow (D w : ℕ) (i : Fin (blockSize D w)) :
    weight (blockRow D w i) = w := by
  have hi : i.val < (blockRows D w).length := i.isLt
  unfold blockRow literalRow
  rw [List.getD_eq_getElem _ _ hi]
  have hmem : (blockRows D w)[i.val] ∈ blockRows D w := List.getElem_mem _
  exact beq_iff_eq.mp (List.mem_filter.mp hmem).2

private theorem weight_blockCol (D w : ℕ)
    (hcol : (blockCols D w).length = blockSize D w) (i : Fin (blockSize D w)) :
    weight (blockCol D w i) = w := by
  have hi : i.val < (blockCols D w).length := by simpa only [hcol] using i.isLt
  unfold blockCol literalCol
  rw [List.getD_eq_getElem _ _ hi]
  have hmem : (blockCols D w)[i.val] ∈ blockCols D w := List.getElem_mem _
  exact beq_iff_eq.mp (List.mem_filter.mp hmem).2

theorem orderedSourceMatrix_entry (D : ℕ) (A B C : ℝ)
    (hsize : ∀ w : Fin (2*D), (blockCols D (w.val+1)).length = blockSize D (w.val+1))
    (i j : Sigma fun w : Fin (2*D) => Fin (blockSize D (w.val+1))) :
    orderedSourceMatrix D A B C i j =
      Quadratic.entry (blockRow D (i.1.val+1) i.2) (blockCol D (j.1.val+1) j.2) A B C := by
  rcases i with ⟨w,i⟩
  rcases j with ⟨v,j⟩
  by_cases h : w = v
  · subst v
    simp [orderedSourceMatrix, Matrix.blockDiagonal'_apply, Quadratic.normalMatrix]
  · have hw : weight (blockRow D (w.val+1) i) ≠ weight (blockCol D (v.val+1) j) := by
      rw [weight_blockRow, weight_blockCol _ _ (hsize v)]
      intro e
      exact h (Fin.ext (Nat.succ.inj e))
    rw [entry_vanishes_between_weights _ _ hw]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ h

/-- Join the checked source factors and characters into their actual determinant value. -/
theorem sourceDet_from_factors (D : ℕ) (g : ℤ[X])
    (factor : ℕ → Coeffs) (order : ℕ → ℕ)
    (he : ∀ w < 2*D, ∀ x : ℝ, sourceBlock D (w+1) x 1 1 =
      Polynomial.eval₂ (Int.castRingHom ℝ) x (decode (factor w)))
    (ho : ∀ w < 2*D, ∀ A B C : ℝ, B ≠ 0 → sourceBlock D (w+1) A B C =
      B ^ order w * sourceBlock D (w+1) (A*C/B^2) 1 1)
    (hall : decode (prod ((List.range (2*D)).map factor)) = g)
    (hman : ((List.range (2*D)).map order).sum = totalOrder D)
    (A B C : ℝ) (hB : B ≠ 0) :
    sourceDet D A B C = B ^ totalOrder D *
      (g.map (Int.castRingHom ℝ)).eval (A * C / B^2) := by
  let x := A*C/B^2
  have hprod : (∏ w ∈ Finset.range (2*D), (sourceBlock D (w+1) A B C)) =
      ∏ w ∈ Finset.range (2*D), B ^ order w *
        Polynomial.eval₂ (Int.castRingHom ℝ) x (decode (factor w)) := by
    apply Finset.prod_congr rfl
    intro w hw
    rw [ho w (Finset.mem_range.mp hw) A B C hB, he w (Finset.mem_range.mp hw)]
  rw [sourceDet, hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_nat_range, hman]
  apply congrArg (B ^ totalOrder D * ·)
  rw [prod_real_range, ← hall, Polynomial.eval_map, decode_prod]
  change _ = (Polynomial.eval₂RingHom (Int.castRingHom ℝ) x)
    (List.map decode (List.map factor (List.range (2 * D)))).prod
  rw [map_list_prod]
  simp only [List.map_map, Function.comp_def]
  rfl

/-- Assemble the whole source conclusion once the four explicit determinant and root
certificates are supplied by their checked modules. -/
theorem finiteSlopes_from_source_data (D : ℕ) (g : ℝ[X])
    (hcov : ∀ A B C : ℝ, B ≠ 0 →
      sourceDet D A B C = B ^ totalOrder D * g.eval (A*C/B^2))
    (hdegree : 2 * g.natDegree + sourceMultiplicity D = totalOrder D)
    (hmu : 2 ≤ sourceMultiplicity D) (h0 : g.eval 0 ≠ 0)
    (hroot : ∀ t : ℝ, t < 1/4 → g.rootMultiplicity t ≤ 2) : FiniteSlopeSelection D g := by
  let μ := sourceMultiplicity D
  let p := slopePolynomial g μ
  have hg : g ≠ 0 := fun h => h0 (by simp [h])
  obtain ⟨hsing, hregular⟩ := finiteSlopes_multiplicity_reduction hg μ hroot
  have hps : p.eval 0 ≠ 0 := by rwa [eval_slopePolynomial_zero]
  have hpmax (s : ℝ) (_h : p.eval s = 0) : p.rootMultiplicity s ≤ μ := by
    by_cases e : s = -1
    · rw [e]
      exact le_of_eq hsing
    · exact (hregular s e).trans hmu
  have hshear := sourceDet_shear_of_covariance D μ g
    (fun A B C hB => by rw [hdegree]; exact hcov A B C hB)
  have hpd := (natDegree_slopePolynomial_le g μ).trans_eq hdegree
  refine ⟨hpd, hps, hsing, hregular, finiteSlopes_sampling_reduction (sourceDet D) p _ μ hps
    (le_trans (by decide : 1 ≤ 2) hmu) hpmax ?_⟩
  intro r B E hB
  rw [← hdegree]
  exact hshear r B E hB

#print axioms finiteSlopes_from_source_data

end
end PaperI.FiniteSlopes
