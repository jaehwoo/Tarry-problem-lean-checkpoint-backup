import PaperILean.StrongAtlasSeedJet
import PaperILean.StrongAtlasGradedMatrix
import Mathlib.Data.Finsupp.Antidiagonal

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial Filter Matrix
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity

abbrev exponentOf {w D} (r : SelectedRow w D) : Fin 2 →₀ ℕ :=
  rowExponent r.val.2.1 r.val.2.2

theorem rowExponent_coordinates (i j : ℕ) :
    rowExponent i j 0 = i ∧ rowExponent i j 1 = j := by
  simp [rowExponent,QuadraticGridRestriction.rowExponent]

theorem rowExponent_expand (e : Fin 2 →₀ ℕ) : rowExponent (e 0) (e 1) = e := by
  ext k
  fin_cases k
  · exact (rowExponent_coordinates _ _).1
  · exact (rowExponent_coordinates _ _).2

theorem graphBound_downward (w : Bool) (D i j k l : ℕ)
    (h : graphBound w D i j) (hk : k ≤ i) (hl : l ≤ j) : graphBound w D k l := by
  cases w <;> simp [graphBound,indexBound] at h ⊢ <;> omega

theorem positiveScalar_subset_graph (w : Bool) (D r i j : ℕ)
    (h : selectedRow w D r i j) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    graphBound w D i j := by
  cases w <;> simp [selectedRow,graphBound,indexBound,hr0,hr1] at h ⊢ <;> omega

theorem index_le_of_rowExponent_le {i j k l : ℕ}
    (h : rowExponent i j ≤ rowExponent k l) : i ≤ k ∧ j ≤ l := by
  have hi := h 0
  have hj := h 1
  simpa only [(rowExponent_coordinates _ _).1,(rowExponent_coordinates _ _).2] using And.intro hi hj

/-- Convolution at a retained row can be computed from all graph rows weakly
below it. The two index coordinates are compared individually. -/
theorem graph_rows_convolution (w : Bool) (D : ℕ) (row : SelectedRow w D)
    (hrow : graphBound w D row.val.2.1 row.val.2.2) (L P : BiPoly) :
    (∑ s : SelectedRow w D, if s.val.1 = 1 ∧ exponentOf s ≤ exponentOf row then
      coeff (exponentOf row - exponentOf s) L * coeff (exponentOf s) P else 0) =
      coeff (exponentOf row) (L * P) := by
  classical
  rw [← Finset.sum_filter, coeff_mul]
  refine Finset.sum_bij (fun s _ => (exponentOf row - exponentOf s,exponentOf s)) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter] at hs
    exact Finset.mem_antidiagonal.mpr (tsub_add_cancel_of_le hs.2.2)
  · intro s hs t ht hst
    have hs1 := (Finset.mem_filter.mp hs).2.1
    have ht1 := (Finset.mem_filter.mp ht).2.1
    have he : exponentOf s = exponentOf t := congrArg Prod.snd hst
    have e0 := congrArg (fun e : Fin 2 →₀ ℕ => e 0) he
    have e1 := congrArg (fun e : Fin 2 →₀ ℕ => e 1) he
    simp only [(rowExponent_coordinates _ _).1,(rowExponent_coordinates _ _).2] at e0 e1
    exact Subtype.ext (Prod.ext (hs1.trans ht1.symm) (Prod.ext e0 e1))
  · intro uv huv
    have hsum : uv.1 + uv.2 = exponentOf row := Finset.mem_antidiagonal.mp huv
    have hle : uv.2 ≤ exponentOf row := by rw [← hsum]; exact le_add_self
    have hrowcoord := index_le_of_rowExponent_le (show
      rowExponent (uv.2 0) (uv.2 1) ≤ exponentOf row from by
        rw [rowExponent_expand]; exact hle)
    have hgraph := graphBound_downward w D _ _ _ _ hrow hrowcoord.1 hrowcoord.2
    let s : SelectedRow w D := ⟨(1,uv.2 0,uv.2 1),Or.inr (Or.inr (Or.inl ⟨rfl,hgraph⟩))⟩
    have hs : exponentOf s = uv.2 := rowExponent_expand _
    refine ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hs.symm ▸ hle⟩,?_⟩
    refine Prod.ext ?_ hs
    change exponentOf row - exponentOf s = uv.1
    rw [hs,← hsum,add_tsub_cancel_right]
  · intro s _
    rfl

private def graphRowOpCoeff {w D} (row s : SelectedRow w D) (L : BiPoly) : ℝ := by
  classical
  exact if s.val.1 = 1 ∧ exponentOf s ≤ exponentOf row then
    coeff (exponentOf row - exponentOf s) L else 0

def graphEliminationMatrix (w : Bool) (D : ℕ) (pivot : BiPoly) (p : ℕ → BiPoly) :
    Matrix (SelectedRow w D) (SelectedRow w D) ℝ := by
  classical
  exact fun row s => if row.val.1 = 1 then -graphRowOpCoeff row s pivot
    else if row.val.1 = 0 then (if row=s then 1 else 0)
    else (if row=s then 1 else 0) - graphRowOpCoeff row s (p (row.val.1+1))

def rowEliminationGrade {w D} (row : SelectedRow w D) : ℕ :=
  2*(row.val.2.1+row.val.2.2) + if row.val.1 = 1 then 0 else 1

private theorem graphEliminationMatrix_diag (w : Bool) (D : ℕ) (pivot : BiPoly) (p : ℕ → BiPoly)
    (row : SelectedRow w D) :
    graphEliminationMatrix w D pivot p row row = if row.val.1 = 1 then - coeff 0 pivot else 1 := by
  classical
  by_cases hr : row.val.1 = 1 <;> simp [graphEliminationMatrix,graphRowOpCoeff,hr]

private theorem graphEliminationMatrix_ne_diag (w : Bool) (D : ℕ) (pivot : BiPoly) (p : ℕ → BiPoly)
    (row s : SelectedRow w D) (hne : row ≠ s) (hle : rowEliminationGrade row ≤ rowEliminationGrade s) :
    graphEliminationMatrix w D pivot p row s = 0 := by
  classical
  have hc : ¬ (s.val.1 = 1 ∧ exponentOf s ≤ exponentOf row) := by
    rintro ⟨hs,hE⟩
    obtain ⟨hi,hj⟩ := index_le_of_rowExponent_le hE
    unfold rowEliminationGrade at hle
    rw [if_pos hs,add_zero] at hle
    by_cases hr : row.val.1 = 1
    · rw [if_pos hr,add_zero] at hle
      apply hne
      exact Subtype.ext (Prod.ext (hr.trans hs.symm)
        (Prod.ext (by omega) (by omega)))
    · rw [if_neg hr] at hle
      omega
  simp [graphEliminationMatrix,graphRowOpCoeff,hne,hc]

/-- A variable pivot contributes only its constant coefficient and the graph
row sign, using the literal retained graph block. -/
theorem graphEliminationMatrix_det (w : Bool) (D : ℕ) (pivot : BiPoly) (p : ℕ → BiPoly) :
    (graphEliminationMatrix w D pivot p).det =
      (-coeff 0 pivot) ^ (Finset.univ.filter (fun r : SelectedRow w D => r.val.1 = 1)).card := by
  classical
  let a := fun row : SelectedRow w D => if row.val.1 = 1 then -coeff 0 pivot else 1
  have hd : atlasDet (Equiv.refl (SelectedRow w D)) (graphEliminationMatrix w D pivot p) =
      atlasDet (Equiv.refl (SelectedRow w D)) (diagonal a) :=
    atlasDet_eq_of_grade_transfer _ _ _ rowEliminationGrade rowEliminationGrade rfl
      (fun r s h => graphEliminationMatrix_ne_diag w D pivot p r s
        (fun h' => by subst s; omega) h.le)
      (fun r s h => diagonal_apply_ne _ (fun h' => by subst s; omega)) (by
        intro r s h
        by_cases hrs : r = s
        · subst s
          rw [diagonal_apply_eq]
          exact graphEliminationMatrix_diag w D pivot p r
        · rw [graphEliminationMatrix_ne_diag w D pivot p r s hrs h.le,diagonal_apply_ne _ hrs])
  change (graphEliminationMatrix w D pivot p).det = (diagonal a).det at hd
  rw [hd,det_diagonal]
  simp only [a,← Finset.prod_filter,Finset.prod_const]

variable {w D} in
theorem graphEliminationMatrix_apply_graph (pivot : BiPoly) (p : ℕ → BiPoly)
    (X : SelectedRow w D → ℝ) (δ : BiPoly) (row : SelectedRow w D)
    (hrow : row.val.1 = 1) (hx : ∀ s : SelectedRow w D, s.val.1 = 1 →
      X s = coeff (exponentOf s) δ) :
    (graphEliminationMatrix w D pivot p *ᵥ X) row = -coeff (exponentOf row) (pivot*δ) := by
  classical
  have hr := row.property
  simp [selectedRow,hrow] at hr
  rw [mulVec, dotProduct,← graph_rows_convolution w D row hr pivot δ,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  change graphEliminationMatrix w D pivot p row s * X s = _
  simp only [graphEliminationMatrix,if_pos hrow,graphRowOpCoeff]
  split_ifs with hs
  · rw [hx s hs.1,neg_mul]
  · simp

variable {w D} in
theorem graphEliminationMatrix_apply_scalar (pivot : BiPoly) (p : ℕ → BiPoly)
    (X : SelectedRow w D → ℝ) (δ : BiPoly) (row : SelectedRow w D)
    (hr : row.val.1 ≠ 1) (hx : ∀ s : SelectedRow w D, s.val.1 = 1 →
      X s = coeff (exponentOf s) δ) :
    (graphEliminationMatrix w D pivot p *ᵥ X) row = X row -
      if row.val.1 = 0 then 0 else coeff (exponentOf row) (p (row.val.1+1)*δ) := by
  classical
  by_cases hr0 : row.val.1 = 0
  · simp [mulVec,dotProduct,graphEliminationMatrix,hr,hr0]
  · rw [if_neg hr0,← graph_rows_convolution w D row
      (positiveScalar_subset_graph w D _ _ _ row.property hr0 hr) (p (row.val.1+1)) δ]
    rw [mulVec,dotProduct]
    simp only [graphEliminationMatrix,if_neg hr,if_neg hr0,sub_mul,Finset.sum_sub_distrib]
    have ha : (∑ s : SelectedRow w D, (if row = s then (1:ℝ) else 0) * X s) = X row := by simp
    rw [ha]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    unfold graphRowOpCoeff
    split_ifs with hs
    · rw [hx s hs.1]
    · simp

end PaperI.StrongAtlas
