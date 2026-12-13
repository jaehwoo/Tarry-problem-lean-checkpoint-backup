import PaperILean.StrongAtlasGradedMatrix

/-! The model Gauss coefficient determinant. The ordinary grade separates
lower scalar and fixed-Gauss-point corrections before any weighted model
calculation. Higher normal orders use actual retained graph rows. -/

noncomputable section
namespace PaperI.GaussAtlas

open Matrix StrongAtlas

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

theorem atlasDet_eq_of_reverse_grade_transfer (e : ι ≃ κ)
    (A B : Matrix ι κ ℝ) (gRow : ι → ℕ) (gCol : κ → ℕ)
    (hSum : (∑ r, gRow r) = ∑ c, gCol c)
    (hA : ∀ r c, gCol c < gRow r → A r c = 0)
    (hB : ∀ r c, gCol c < gRow r → B r c = 0)
    (hGrade : ∀ r c, gRow r = gCol c → A r c = B r c) :
    atlasDet e A = atlasDet e B := by
  classical
  rw [atlasDet,atlasDet,Matrix.det_apply',Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  change (∏ i, A (σ i) (e i)) = ∏ i, B (σ i) (e i)
  by_cases h : ∃ i, gCol (e i) < gRow (σ i)
  · obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hA _ _ hi),
      Finset.prod_eq_zero (Finset.mem_univ i) (hB _ _ hi)]
  · push_neg at h
    have hsum : (∑ i, gRow (σ i)) = ∑ i, gCol (e i) := by
      rw [Equiv.sum_comp σ gRow,Equiv.sum_comp e gCol,hSum]
    apply Finset.prod_congr rfl
    intro i _
    apply hGrade
    apply le_antisymm (h i)
    by_contra! hi
    have ht := Finset.sum_lt_sum (s := Finset.univ)
      (fun i _ => h i) ⟨i, Finset.mem_univ i, hi⟩
    omega

def graphScaleDiagonal (n : ℕ) (order : ι → ℕ) (μ : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun r => if order r = n then μ else 1

def graphElimination (n : ℕ) (order : ι → ℕ) (s : ι → ι) (φ : ι → ℝ) :
    Matrix ι ι ℝ := fun r c =>
  (1 : Matrix ι ι ℝ) r c + if n < order r ∧ c = s r then φ r else 0

/-- Each upper normal-order scalar takes an actual graph coordinate at its
retained tangential index. The coefficient row operation has determinant one. -/
theorem graphElimination_det (n : ℕ) (order : ι → ℕ) (s : ι → ι) (φ : ι → ℝ)
    (hGraph : ∀ r, n < order r → order (s r) = n) :
    (graphElimination n order s φ).det = 1 := by
  classical
  have h := atlasDet_eq_of_grade_transfer (Equiv.refl ι)
    (graphElimination n order s φ) (1 : Matrix ι ι ℝ) order order rfl
    (fun r c h => by
      have hr : r ≠ c := by intro he; subst c; omega
      have hc : ¬(n < order r ∧ c = s r) := by
        rintro ⟨hl, he⟩
        rw [he, hGraph r hl] at h
        omega
      simp [graphElimination, Matrix.one_apply, hr, hc])
    (fun r c h => by
      have hr : r ≠ c := by intro he; subst c; omega
      simp [Matrix.one_apply, hr])
    (fun r c h => by
      have hc : ¬(n < order r ∧ c = s r) := by
        rintro ⟨hl, he⟩
        rw [he, hGraph r hl] at h
        omega
      simp [graphElimination, hc])
  change (graphElimination n order s φ).det = (1 : Matrix ι ι ℝ).det at h
  simpa only [Matrix.det_one] using h

omit [Fintype κ] in
theorem graphElimination_mul_apply (n : ℕ) (order : ι → ℕ) (s : ι → ι) (φ : ι → ℝ)
    (A : Matrix ι κ ℝ) (r : ι) (c : κ) :
    (graphElimination n order s φ * A) r c =
      A r c + if n < order r then φ r * A (s r) c else 0 := by
  classical
  by_cases h : n < order r
  · simp only [Matrix.mul_apply, graphElimination, add_mul, Finset.sum_add_distrib, h,
      true_and, ite_true]
    rw [show (∑ j, (1 : Matrix ι ι ℝ) r j * A j c) = A r c from congrFun
      (congrFun (Matrix.one_mul A) r) c]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · simpa only [Matrix.mul_apply, graphElimination, h, false_and, ite_false, add_zero]
      using congrFun (congrFun (Matrix.one_mul A) r) c

/-- Transfer the determinant from the exact quadratic filtration. The lower
scalar corrections, including the parent Gauss-coordinate correction, have
strictly higher input grade. This is the opposite direction to the higher
order errors from a nonlinear external coordinate change. -/
theorem linearModel_atlasDet_eq (e : ι ≃ κ) (J F : Matrix ι κ ℝ)
    (n : ℕ) (order : ι → ℕ) (gRow : ι → ℕ) (gCol : κ → ℕ)
    (s : ι → ι) (φ : ι → ℝ) (μ : ℝ)
    (hF0 : atlasDet e F ≠ 0)
    (hF : ∀ r c, gRow r ≠ gCol c → F r c = 0)
    (hGraph : ∀ r, n < order r → order (s r) = n)
    (hG : ∀ r c, order r = n → J r c = μ * F r c)
    (hHi : ∀ r c, n < order r → J r c = F r c + φ r * J (s r) c)
    (hLo : ∀ r c, order r < n → gCol c ≤ gRow r → J r c = F r c) :
    atlasDet e J = (∏ r, if order r = n then μ else 1) * atlasDet e F := by
  classical
  let D := graphScaleDiagonal n order μ
  let E := graphElimination n order s (fun r => -φ r)
  have hD (r : ι) (c : κ) : (D * F) r c = (if order r = n then μ else 1) * F r c := by
    simp only [D, graphScaleDiagonal, Matrix.diagonal_mul]
  have hE (r : ι) (c : κ) : (E * J) r c =
      J r c + if n < order r then -φ r * J (s r) c else 0 :=
    graphElimination_mul_apply n order s _ _ _ _
  have hHi' (r : ι) (c : κ) (h : n < order r) : (E * J) r c = F r c := by
    rw [hE, hHi r c h, if_pos h]
    ring
  have hEq (r : ι) (c : κ) (h : gCol c ≤ gRow r) : (E * J) r c = (D * F) r c := by
    rcases lt_trichotomy (order r) n with hl | hg | hh
    · rw [hE, hLo r c hl h, if_neg (by omega : ¬n < order r), add_zero,
          hD, if_neg hl.ne, one_mul]
    · rw [hE, hG r c hg, if_neg (by omega : ¬n < order r), add_zero, hD, if_pos hg]
    · rw [hHi' r c hh, hD, if_neg (ne_of_gt hh), one_mul]
  have hSum := total_grade_eq_of_nonsingular_model e F gRow gCol hF0 hF
  have hFree (r : ι) (c : κ) (h : gCol c < gRow r) : (D * F) r c = 0 := by
    rw [hD, hF r c (ne_of_gt h), mul_zero]
  have hDet := atlasDet_eq_of_reverse_grade_transfer e (E * J) (D * F) gRow gCol hSum
    (fun r c h => (hEq r c h.le).trans (hFree r c h)) hFree
    (fun r c h => hEq r c h.ge)
  have hMul (M : Matrix ι ι ℝ) (L : Matrix ι κ ℝ) :
      atlasDet e (M * L) = M.det * atlasDet e L := by
    change (M * L.submatrix id e).det = _
    exact Matrix.det_mul _ _
  rw [hMul E J, hMul D F, show E.det=1 from graphElimination_det n order s _ hGraph,
      one_mul, show D.det = ∏ r, if order r = n then μ else 1 from Matrix.det_diagonal] at hDet
  exact hDet

end PaperI.GaussAtlas
