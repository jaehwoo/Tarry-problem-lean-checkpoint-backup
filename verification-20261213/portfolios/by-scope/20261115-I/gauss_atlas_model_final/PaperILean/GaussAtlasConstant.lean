import PaperILean.GaussAtlasLocal

/-! The literal global constant of the scalar output is the sole quotient
column and row, already at the model used for determinant comparison. -/

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedInjectivity (BiPoly rowExponent)
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open IteratedNormalFiltrationBasis (FullIndex)
open NormalFiltrationComplete (Orders weightedRowEquiv WeightedNormalRows)

private theorem row_eq_constant_iff {k : ℕ} (w : Bool) (a : Rows k) :
    a = constantRow k w ↔ a.1.val = 0 ∧ rowPair w a = (0,0) := by
  constructor
  · rintro rfl
    exact ⟨congrArg Fin.val (constantRow_order k w),constantRow_pair k w⟩
  · rintro ⟨ha,hp⟩
    cases w
    · rcases a with ⟨o,⟨i,j⟩⟩
      have ho : o = 0 := Fin.ext ha
      subst o
      have hi : i = 0 := Fin.ext (congrArg Prod.fst hp)
      have hj : j = 0 := Fin.ext (congrArg Prod.snd hp)
      subst i; subst j
      rfl
    · apply (weightedRowEquiv k).injective
      change weightedRowEquiv k a = (weightedRowEquiv k) ((weightedRowEquiv k).symm ⟨0, ⟨(0,0), by simp⟩⟩)
      rw [Equiv.apply_symm_apply]
      let b : WeightedNormalRows k := weightedRowEquiv k a
      change b = _
      have ho : b.1 = 0 := Fin.ext ha
      have hp' : b.2.val = (0,0) := hp
      rcases b with ⟨o,j⟩
      change o = 0 at ho
      subst o
      congr 1
      exact Subtype.ext hp'

private theorem modelRestriction_constant (k r : ℕ) (A B C' : ℝ) :
    modelRestriction k r A B C' (zeroIndex k) = if r = 0 then 1 else 0 := by
  rw [modelRestriction_expansion]
  have hc (i : Fin 3) : (zeroIndex k).val i = 0 := rfl
  cases r <;> simp [hc,Nat.descFactorial_eq_zero_iff_lt]

private theorem coeff_one_read (i j : ℕ) : coeff (rowExponent i j) (1 : BiPoly) =
    if (i,j) = (0,0) then 1 else 0 := by
  have h : (0 = rowExponent i j) ↔ (i,j) = (0,0) := by
    constructor
    · intro hp
      apply Prod.ext
      · have h0 := congrArg (fun e : Fin 2 →₀ ℕ => e 0) hp
        simpa only [Finsupp.zero_apply,(rowExponent_coordinates i j).1,eq_comm] using h0
      · have h1 := congrArg (fun e : Fin 2 →₀ ℕ => e 1) hp
        simpa only [Finsupp.zero_apply,(rowExponent_coordinates i j).2,eq_comm] using h1
    · intro hp
      have h0 := congrArg Prod.fst hp
      have h1 := congrArg Prod.snd hp
      change i = 0 at h0
      change j = 0 at h1
      subst i; subst j
      ext i
      fin_cases i <;> simp [rowExponent,QuadraticGridRestriction.rowExponent]
  rw [coeff_one,if_congr h rfl rfl]

theorem modelMovingMatrix_constant_column (k : ℕ) (n : Orders k) (hn : 1 ≤ n.val) (w : Bool)
    (A B C' κ ℓ r₀ : ℝ) (e : Tangent) (φ : ℕ → ℝ) (a : Rows k) :
    modelMovingMatrix k n w A B C' κ ℓ r₀ e φ a (zeroIndex k) =
      (Pi.single (constantRow k w) (1 : ℝ) : Rows k → ℝ) a := by
  rw [modelMovingMatrix_read_poly]
  have hn0 : n.val ≠ 0 := by omega
  have hK := modelRestriction_constant k n.val A B C'
  rw [if_neg hn0] at hK
  by_cases ha : a.1 = n
  · have ha0 : a.1.val ≠ 0 := by rw [ha]; exact hn0
    have hne : a ≠ constantRow k w := fun h => ha0 ((row_eq_constant_iff w a).mp h).1
    simp [modelRowPolynomial,ha,hK,readPoly,Pi.single_eq_of_ne hne]
  · rw [show modelRowPolynomial k n A B C' κ ℓ r₀ e φ a (zeroIndex k) =
      modelRestriction k a.1.val A B C' (zeroIndex k) by
        simp [modelRowPolynomial,ha,hK,modelDirectional]]
    rw [modelRestriction_constant]
    by_cases ha0 : a.1.val = 0
    · rw [if_pos ha0]
      unfold readPoly
      rw [coeff_one_read]
      have he : ((rowPair w a).1,(rowPair w a).2) = rowPair w a := Prod.eta _
      rw [he]
      simp only [Pi.single_apply]
      have hh : (rowPair w a = (0,0)) ↔ a = constantRow k w := by
        rw [row_eq_constant_iff]
        simp [ha0]
      rw [if_congr hh rfl rfl]
    · have hne : a ≠ constantRow k w := fun h => ha0 ((row_eq_constant_iff w a).mp h).1
      rw [if_neg ha0]
      simp [readPoly,Pi.single_eq_of_ne hne]

theorem modelReducedDet_eq (k : ℕ) (n : Orders k) (hn : 1 ≤ n.val) (w : Bool)
    (A B C' κ ℓ r₀ : ℝ) (e : Tangent) (φ : ℕ → ℝ) :
    atlasDet (constantGaussGauge k w) (modelMovingMatrix k n w A B C' κ ℓ r₀ e φ) =
    (Matrix.of fun a c : RetainedRows k w =>
      modelMovingMatrix k n w A B C' κ ℓ r₀ e φ a.val (constantGaussGauge k w c.val)).det :=
  atlasDet_remove_global_constant w _ (modelMovingMatrix_constant_column k n hn w A B C' κ ℓ r₀ e φ)

end PaperI.GaussAtlas
