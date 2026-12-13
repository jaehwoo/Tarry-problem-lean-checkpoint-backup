import PaperILean.OriginalWideFiniteSlopeIndices
import PaperILean.ParentLiftConclusion

/-! The finite slope bound for the literal ordinary parent-atlas determinant
in the degrees used by the wide-ribbon estimate. -/

namespace PaperI.WideRibbon

open PaperI.FiniteSlopes PaperI.StrongAtlas PaperI.StrongAtlasFixedInjectivity
open PaperI.StrongAtlasFixedQuotient (constantRow)
open PaperI.StrongAtlasFixedQuotientInterfaces (zeroIndex)
open PaperI.IteratedNormalFiltrationBasis (FullIndex)
open scoped Polynomial
noncomputable section

private def fullRows {D : ℕ} (hlo : 7≤D) (hhi : D≤9) :
    Unit ⊕ OrderedSlopeIndex D ≃ SelectedRow false D :=
  (Equiv.sumCongr (Equiv.ofUnique _ _) (orderedSlopeRowEquiv hlo hhi)).trans
    (Equiv.sumCompl fun row : SelectedRow false D => row = constantRow false D)

private def fullCols {D : ℕ} (hlo : 7≤D) (hhi : D≤9) :
    Unit ⊕ OrderedSlopeIndex D ≃ FullIndex D :=
  (Equiv.sumCongr (Equiv.ofUnique _ _) (orderedSlopeColEquiv hlo hhi)).trans
    (Equiv.sumCompl fun col : FullIndex D => col = zeroIndex D)

private theorem fullRows_unit {D : ℕ} (hlo : 7≤D) (hhi : D≤9) (u : Unit) :
    (fullRows hlo hhi (.inl u)).val = (0,0,0) := rfl

private theorem fullCols_unit {D : ℕ} (hlo : 7≤D) (hhi : D≤9) (u : Unit) :
    normalColumnIndex (fullCols hlo hhi (.inl u)) = (0,0,0) := rfl

private theorem fullRows_literal {D : ℕ} (hlo : 7≤D) (hhi : D≤9) (i : OrderedSlopeIndex D) :
    (fullRows hlo hhi (.inr i)).val = orderedSlope_row i :=
  orderedSlopeRowEquiv_val hlo hhi i

private theorem fullCols_literal {D : ℕ} (hlo : 7≤D) (hhi : D≤9) (i : OrderedSlopeIndex D) :
    normalColumnIndex (fullCols hlo hhi (.inr i)) = orderedSlope_col i :=
  orderedSlopeColEquiv_val hlo hhi i

private theorem entry_constant (A B C : ℝ) :
    Quadratic.entry (0,0,0) (0,0,0) A B C = 1 := by
  have h : Quadratic.connectedPowers (0,0,0) (0,0,0) = {(0,0,0)} := by decide
  unfold Quadratic.entry
  rw [h, Finset.sum_singleton]
  simp [Quadratic.entryFactor]

theorem quadraticDet_abs_eq_sourceDet {D : ℕ} (hlo : 7≤D) (hhi : D≤9)
    (A B C : ℝ) :
    |ParentLift.quadraticDet D (by omega) false A B C| = |sourceDet D A B C| := by
  classical
  let e := constantCompatibleGauge D (by omega) false
  let M := (substitutedRestrictionMatrix D false (quadraticCoordinates A B C)).submatrix id e
  let er := fullRows hlo hhi
  let ec := fullCols hlo hhi
  let U := orderedSourceMatrix D A B C
  have hMat :
      Matrix.reindex er.symm (ec.trans e.symm).symm M =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 U := by
    ext i j
    change substitutedRestrictionMatrix D false (quadraticCoordinates A B C) (er i) (e (e.symm (ec j))) = _
    rw [Equiv.apply_symm_apply, quadraticRestriction_literal_entry]
    rcases i with i | i <;> rcases j with j | j
    · rw [show (er (.inl i)).val = (0,0,0) from fullRows_unit hlo hhi i,
        show normalColumnIndex (ec (.inl j)) = (0,0,0) from fullCols_unit hlo hhi j,
        Matrix.fromBlocks_apply₁₁, entry_constant, Subsingleton.elim j i]
      simp
    · rw [show (er (.inl i)).val = (0,0,0) from fullRows_unit hlo hhi i,
        show normalColumnIndex (ec (.inr j)) = orderedSlope_col j from fullCols_literal hlo hhi j,
        entry_vanishes_between_weights _ _ (by rw [orderedSlope_col_weight hlo hhi]; simp [weight]),
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · rw [show (er (.inr i)).val = orderedSlope_row i from fullRows_literal hlo hhi i,
        show normalColumnIndex (ec (.inl j)) = (0,0,0) from fullCols_unit hlo hhi j,
        entry_vanishes_between_weights _ _ (by rw [orderedSlope_row_weight]; simp [weight]),
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    · rw [show (er (.inr i)).val = orderedSlope_row i from fullRows_literal hlo hhi i,
        show normalColumnIndex (ec (.inr j)) = orderedSlope_col j from fullCols_literal hlo hhi j,
        Matrix.fromBlocks_apply₂₂]
      exact (orderedSourceMatrix_entry D A B C (orderedSlope_block_col_length hlo hhi) i j).symm
  have h := Matrix.abs_det_reindex er.symm (ec.trans e.symm).symm M
  rw [hMat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, orderedSourceMatrix_det] at h
  exact h.symm

/-- A finite grid chosen before the actual ribbon data, with the original
inverse-power loss `H ^ (-μ_D)` in the ordinary coefficient atlas. -/
theorem finite_wide_slope_selection (D : ℕ) (hlo : 7≤D) (hhi : D≤9) :
    ∃ N : ℕ, ∀ P C A a : ℝ, 2≤P → 0≤C → 0≤A →
      0<a → a≤1 → P^(-A)≤a →
      ∃ T : Finset ℝ, (∀ t∈T, t∈Set.Icc 0 a) ∧ T.card≤totalOrder D+2 ∧
        ∀ w H r B e : ℝ, H≤w → 1≤H → |r|+|B|≤P^C →
          P^(-C)≤|B| → |e|≤P^C*w →
          ∃ t∈T, |t*w/H| * H/w≤a ∧
            P^(-((N:ℝ)+(A+C)*sourceMultiplicity D+C*totalOrder D)) *
              H^(-(sourceMultiplicity D:ℤ)) ≤
                |ParentLift.quadraticDet D (by omega) false (r/2) (B+r*(e+t*w/H))
                  (B*(e+t*w/H)+(r/2)*(e+t*w/H)^2)| := by
  have h := finite_degree_slope_selection D (by omega) hhi
  obtain ⟨N,hN⟩ := h.2.2.2.2
  refine ⟨N,?_⟩
  intro P C A a hP hC hA ha ha' haP
  obtain ⟨T,hT,hCard,hUse⟩ := hN P C A a hP hC hA ha ha' haP
  refine ⟨T,hT,hCard.le.trans (Nat.add_le_add_right h.1 2),?_⟩
  intro w H r B e hHw hH hyr hB he
  obtain ⟨t,ht,hMove,hBound⟩ := hUse w H r B e hHw hH hyr hB he
  refine ⟨t,ht,hMove,?_⟩
  rwa [quadraticDet_abs_eq_sourceDet hlo hhi]

end
end PaperI.WideRibbon
