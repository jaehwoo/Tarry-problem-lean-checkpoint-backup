import PaperILean.StrongAtlasGradedMatrix
import PaperILean.StrongAtlasPolynomialGrades
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Matrix.Notation

/-! Finite graph-row restoration for a fixed triangular tangential shear.
The ordering is the exponent of the shifted variable. Curved rows that
are not selected for restoration remain the original output coordinates. -/

noncomputable section
namespace PaperI.NullSlice

open MvPolynomial Matrix

abbrev GraphPolynomial := MvPolynomial (Fin 2) ℝ
abbrev SeedPolynomial := MvPolynomial (Fin 1) ℝ

private def verticalVariable : Fin 1 → Fin 2 := fun _ => 1

def liftVertical (P : SeedPolynomial) : GraphPolynomial := rename verticalVariable P

private theorem verticalVariable_injective : Function.Injective verticalVariable :=
  fun _ _ _ => Subsingleton.elim _ _

private theorem liftVertical_coeff_zero (P : SeedPolynomial) (e : Fin 2 →₀ ℕ) (he : e 0 ≠ 0) :
    coeff e (liftVertical P) = 0 := by
  apply coeff_rename_eq_zero
  intro u hu
  have hx : u.mapDomain verticalVariable 0 = 0 :=
    Finsupp.mapDomain_notin_range u 0 (by simp [verticalVariable])
  exact (he (hu ▸ hx)).elim

private theorem liftVertical_X : liftVertical (X 0) = (X 1 : GraphPolynomial) := rename_X _ _

/-- Literal forward substitution; use `-P` for the inverse. -/
def shearGraph (P : SeedPolynomial) : GraphPolynomial →ₐ[ℝ] GraphPolynomial :=
  aeval ![X 0 + liftVertical P, X 1]

theorem shearGraph_liftVertical (P Q : SeedPolynomial) : shearGraph P (liftVertical Q) = liftVertical Q := by
  change ((shearGraph P).comp (rename verticalVariable)) Q = (rename verticalVariable) Q
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  rw [AlgHom.comp_apply, rename_X]
  simp [verticalVariable, shearGraph]

theorem shearGraph_inverse (P : SeedPolynomial) (Q : GraphPolynomial) :
    shearGraph (-P) (shearGraph P Q) = Q := by
  have H : (shearGraph (-P)).comp (shearGraph P) = AlgHom.id ℝ GraphPolynomial := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · rw [AlgHom.comp_apply]
      change shearGraph (-P) (shearGraph P (X 0)) = X 0
      have h₀ (R : SeedPolynomial) : shearGraph R (X 0) = X 0 + liftVertical R := by simp [shearGraph]
      rw [h₀, map_add, h₀, shearGraph_liftVertical]
      unfold liftVertical
      rw [map_neg, neg_add_cancel_right]
    · rw [AlgHom.comp_apply]
      simp [shearGraph]
  exact DFunLike.congr_fun H Q

private theorem two_exponents (e : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1) = e := by
  ext k
  fin_cases k <;> simp [Finsupp.single_apply]

private def shiftedTerm (P : SeedPolynomial) (i j a : ℕ) : GraphPolynomial :=
  monomial (Finsupp.single 0 a) (i.choose a : ℝ) *
    liftVertical (P ^ (i-a) * (X 0) ^ j)

private theorem coeff_shiftedTerm_horizontal (P : SeedPolynomial) (i j a : ℕ)
    (e : Fin 2 →₀ ℕ) (h : e 0 ≠ a) : coeff e (shiftedTerm P i j a) = 0 := by
  unfold shiftedTerm
  rw [coeff_monomial_mul']
  split_ifs with hle
  · rw [liftVertical_coeff_zero, mul_zero]
    have hh : a ≤ e 0 := by simpa using hle 0
    change e 0 - (Finsupp.single (0 : Fin 2) a) 0 ≠ 0
    simp only [Finsupp.single_eq_same]
    omega
  · rfl

private theorem shiftedTerm_self (P : SeedPolynomial) (i j : ℕ) :
    shiftedTerm P i j i = monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 := by
  unfold shiftedTerm liftVertical
  rw [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, map_pow, rename_X]
  change monomial (Finsupp.single 0 i) 1 * (X 1 : GraphPolynomial) ^ j = _
  rw [X_pow_eq_monomial, monomial_mul, one_mul]

private theorem shearGraph_monomial_sum (P : SeedPolynomial) (i j : ℕ) :
    shearGraph P (monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1) =
      ∑ a ∈ Finset.range (i + 1), shiftedTerm P i j a := by
  rw [← one_mul (1 : ℝ), ← monomial_mul]
  rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, map_mul, map_pow, map_pow]
  have h0 : shearGraph P (X 0) = X 0 + liftVertical P := by simp [shearGraph]
  have h1 : shearGraph P (X 1) = X 1 := by simp [shearGraph]
  rw [h0,h1,add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  unfold shiftedTerm liftVertical
  rw [show monomial (Finsupp.single (0 : Fin 2) a) (i.choose a : ℝ) =
      C (i.choose a : ℝ) * monomial (Finsupp.single 0 a) 1 by rw [C_mul_monomial,mul_one],
    ← X_pow_eq_monomial, map_mul, map_pow, map_pow, rename_X]
  change _ = C _ * _ * (_ * X 1 ^ j)
  rw [← map_natCast C]
  ac_rfl

/-- An entry of the exact inverse shear is zero above the horizontal degree
of its input monomial. At equal degree it is the unchanged input row. -/
theorem shearGraph_entry_horizontal (P : SeedPolynomial) (r s : Fin 2 →₀ ℕ) :
    (s 0 < r 0 → coeff r (shearGraph P (monomial s 1)) = 0) ∧
    (s 0 = r 0 → coeff r (shearGraph P (monomial s 1)) = if r = s then 1 else 0) := by
  have he : coeff r (shearGraph P (monomial s 1)) =
      ∑ a ∈ Finset.range (s 0+1), coeff r (shiftedTerm P (s 0) (s 1) a) := by
    conv_lhs => rw [← two_exponents s, shearGraph_monomial_sum, coeff_sum]
  constructor
  · intro h
    rw [he]
    apply Finset.sum_eq_zero
    intro a ha
    have hle := Finset.mem_range.mp ha
    exact coeff_shiftedTerm_horizontal P (s 0) (s 1) a r (by omega)
  · intro h
    rw [he, Finset.sum_eq_single (s 0)]
    · rw [shiftedTerm_self,two_exponents,coeff_monomial]
      by_cases hrs : r = s
      · simp [hrs]
      · simp [hrs,Ne.symm hrs]
    · intro a ha hne
      exact coeff_shiftedTerm_horizontal P (s 0) (s 1) a r (by omega)
    · intro h'
      exact (h' (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

private theorem univariateWeight (e : Fin 1 →₀ ℕ) :
    Finsupp.weight (fun _ : Fin 1 => 1) e = e 0 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype]

private theorem shiftedTerm_exponents (P : SeedPolynomial) (h : ℕ)
    (hP : ∀ e : Fin 1 →₀ ℕ, e 0 < h → coeff e P = 0)
    (i j a : ℕ) (r : Fin 2 →₀ ℕ)
    (hnz : coeff r (shiftedTerm P i j a) ≠ 0) :
    r 0 = a ∧ h*(i-a)+j ≤ r 1 := by
  have ha : r 0 = a := by
    by_contra hne
    exact hnz (coeff_shiftedTerm_horizontal P i j a r hne)
  refine ⟨ha,?_⟩
  rw [shiftedTerm,coeff_monomial_mul'] at hnz
  split_ifs at hnz with he
  · have hR : coeff (r-Finsupp.single 0 a) (liftVertical (P^(i-a) * (X 0)^j)) ≠ 0 :=
      fun hd => hnz (by rw [hd,mul_zero])
    obtain ⟨u,hu,hnz'⟩ := coeff_rename_ne_zero verticalVariable _ _ hR
    have hu' : u 0 = r 1 := by
      rw [← Finsupp.mapDomain_apply verticalVariable_injective,hu]
      simp [verticalVariable,Finsupp.tsub_apply]
    let w := fun _ : Fin 1 => (1 : ℕ)
    have hWP : StrongAtlas.WeightAtLeast w h P := fun e he => hP e ((univariateWeight e) ▸ he)
    have hWX : StrongAtlas.WeightAtLeast w 1 (X 0 : SeedPolynomial) := by
      rw [X]
      have he : Finsupp.weight w (Finsupp.single (0 : Fin 1) 1) = 1 := by
        rw [univariateWeight,Finsupp.single_eq_same]
      simpa only [he] using StrongAtlas.weightAtLeast_monomial (w:=w) (Finsupp.single 0 1) (1 : ℝ)
    have hW := StrongAtlas.weightAtLeast_mul (StrongAtlas.weightAtLeast_pow hWP (i-a))
      (StrongAtlas.weightAtLeast_pow hWX j)
    by_contra! hc
    apply hnz'
    apply hW
    rw [univariateWeight,hu',one_mul]
    exact hc
  · exact (hnz rfl).elim

/-- All contributing source indices have smaller graded order. For a
centered seed use order one; for the nonlinear part of a long-first
seed use order two. -/
theorem shearGraph_entry_support (P : SeedPolynomial) (h : ℕ)
    (hP : ∀ e : Fin 1 →₀ ℕ, e 0 < h → coeff e P = 0)
    (r s : Fin 2 →₀ ℕ) (hnz : coeff r (shearGraph P (monomial s 1)) ≠ 0) :
    r 0 ≤ s 0 ∧ h*(s 0-r 0)+s 1 ≤ r 1 := by
  have he : coeff r (shearGraph P (monomial s 1)) =
      ∑ a ∈ Finset.range (s 0+1), coeff r (shiftedTerm P (s 0) (s 1) a) := by
    conv_lhs => rw [← two_exponents s,shearGraph_monomial_sum,coeff_sum]
  obtain ⟨a,ha,hv⟩ : ∃ a ∈ Finset.range (s 0+1), coeff r (shiftedTerm P (s 0) (s 1) a) ≠ 0 := by
    by_contra! H
    exact hnz (he.trans (Finset.sum_eq_zero H))
  obtain ⟨h0,h1⟩ := shiftedTerm_exponents P h hP _ _ _ r hv
  refine ⟨?_,by simpa only [h0] using h1⟩
  have hap := Finset.mem_range.mp ha
  omega

/-- The complete lower total-degree window suffices for restoring each
of its rows, even if other output rows are kept in curved coordinates. -/
theorem shearGraph_entry_total (P : SeedPolynomial) (hP : coeff 0 P = 0)
    (r s : Fin 2 →₀ ℕ) (hnz : coeff r (shearGraph P (monomial s 1)) ≠ 0) :
    s 0 + s 1 ≤ r 0 + r 1 := by
  have hc (e : Fin 1 →₀ ℕ) (he : e 0 < 1) : coeff e P = 0 := by
    have hz : e = 0 := by
      apply Finsupp.ext
      intro i
      rw [Subsingleton.elim i (0 : Fin 1),Finsupp.zero_apply]
      omega
    rw [hz,hP]
  obtain ⟨hx,hy⟩ := shearGraph_entry_support P 1 hc r s hnz
  simp only [one_mul] at hy
  omega

/-- In the long-first weighted chart the exponent in the short variable
has weight two. The two exceptional rows admit no foreign source. -/
theorem shearGraph_entry_weighted (P : SeedPolynomial)
    (hP : ∀ e : Fin 1 →₀ ℕ, e 0 < 2 → coeff e P = 0)
    (D : ℕ) (r s : Fin 2 →₀ ℕ)
    (hr : r 1+2*r 0 ≤ 2*(D-3) ∨
      (r 1 = 0 ∧ r 0 = D-2) ∨ (r 1 = 1 ∧ r 0 = D-3))
    (hnz : coeff r (shearGraph P (monomial s 1)) ≠ 0) :
    s 1+2*s 0 ≤ 2*(D-3) ∨
      (s 1 = 0 ∧ s 0 = D-2) ∨ (s 1 = 1 ∧ s 0 = D-3) := by
  obtain ⟨hx,hy⟩ := shearGraph_entry_support P 2 hP r s hnz
  rcases hr with H | H | H
  · exact Or.inl (by omega)
  · right
    left
    omega
  · right
    right
    have hw : s 0 = r 0 := by omega
    have hs : r = s := by
      by_contra hne
      exact hnz ((shearGraph_entry_horizontal P r s).2 hw |>.trans (if_neg hne))
    exact hs ▸ H

section Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One fixed row change retaining each of the selected high curved rows.
The other rows are exactly the indicated rows of the inverse shear. -/
def partialGraphRestoration (exponent : ι → Fin 2 →₀ ℕ) (restore : ι → Bool)
    (P : SeedPolynomial) : Matrix ι ι ℝ := fun r s =>
  if restore r then coeff (exponent r) (shearGraph P (monomial (exponent s) 1))
  else if r = s then 1 else 0

private theorem shearGraph_monomial_scalar (P : SeedPolynomial) (e : Fin 2 →₀ ℕ) (c : ℝ) :
    shearGraph P (monomial e c) = c • shearGraph P (monomial e 1) := by
  rw [← map_smul]
  congr 1
  simp [smul_monomial,smul_eq_mul]

/-- When the exact inverse uses only represented inputs, multiplication by
the finite matrix recovers literal original rows. Other curved rows are
preserved without using scalar outputs or discarded Taylor coefficients. -/
theorem partialGraphRestoration_readout (exponent : ι → Fin 2 →₀ ℕ)
    (hExp : Function.Injective exponent) (restore : ι → Bool) (P : SeedPolynomial)
    (hClosed : ∀ r, restore r = true → ∀ e,
      coeff (exponent r) (shearGraph P (monomial e 1)) ≠ 0 → e ∈ Set.range exponent)
    (Q : GraphPolynomial) :
    partialGraphRestoration exponent restore P *ᵥ (fun q => coeff (exponent q) Q) =
      fun r => if restore r then coeff (exponent r) (shearGraph P Q) else coeff (exponent r) Q := by
  classical
  funext r
  cases hb : restore r with
  | false =>
    simp only [Matrix.mulVec]
    rw [show (partialGraphRestoration exponent restore P) r = (1 : Matrix ι ι ℝ) r by
      funext j
      simp [partialGraphRestoration,hb,Matrix.one_apply]]
    have hh : ((1 : Matrix ι ι ℝ) r) ⬝ᵥ (fun q => coeff (exponent q) Q) =
      coeff (exponent r) Q :=
      congrFun (Matrix.one_mulVec (fun q => coeff (exponent q) Q)) r
    simpa [hb] using hh
  | true =>
    simp only [partialGraphRestoration,hb,if_true,Matrix.mulVec,dotProduct]
    let J : ι ↪ (Fin 2 →₀ ℕ) := ⟨exponent,hExp⟩
    let a : (Fin 2 →₀ ℕ) → ℝ := fun e => coeff (exponent r) (shearGraph P (monomial e 1)) * coeff e Q
    have hsum : coeff (exponent r) (shearGraph P Q) = ∑ e ∈ Q.support, a e := by
      conv_lhs => rw [Q.as_sum,map_sum,coeff_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [shearGraph_monomial_scalar,coeff_smul,smul_eq_mul,mul_comm]
    rw [hsum]
    change (∑ s, a (J s)) = _
    rw [← Finset.sum_map]
    let L := (Finset.univ : Finset ι).map J
    change (∑ s ∈ L, a s) = _
    calc
      (∑ e ∈ L, a e) = ∑ e ∈ (L ∪ Q.support), a e := by
        apply Finset.sum_subset Finset.subset_union_left
        intro e he hne
        have h : coeff (exponent r) (shearGraph P (monomial e 1)) = 0 := by
          by_contra hc
          obtain ⟨s,hs⟩ := hClosed r hb e hc
          exact hne (Finset.mem_map.mpr ⟨s,Finset.mem_univ _,hs⟩)
        simp [a,h]
      _ = ∑ e ∈ Q.support, a e := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro e he hne
        have h : coeff e Q = 0 := not_mem_support_iff.mp hne
        simp [a,h]

theorem partialGraphRestoration_det (exponent : ι → Fin 2 →₀ ℕ)
    (hExp : Function.Injective exponent) (restore : ι → Bool) (P : SeedPolynomial) :
    (partialGraphRestoration exponent restore P).det = 1 := by
  classical
  let H := Finset.univ.sup (fun r : ι => exponent r 0)
  let grade := fun r : ι => H - exponent r 0
  have hb (r : ι) : exponent r 0 ≤ H :=
    Finset.le_sup (f := fun s : ι => exponent s 0) (Finset.mem_univ r)
  let A := partialGraphRestoration exponent restore P
  let B := Matrix.diagonal (fun _ : ι => (1 : ℝ))
  have Hdet := StrongAtlas.atlasDet_eq_of_grade_transfer (Equiv.refl ι) A B grade grade rfl
    (fun r s hrs => by
      have hh : exponent s 0 < exponent r 0 := by
        dsimp [grade] at hrs
        have hR := hb r
        have hS := hb s
        omega
      have hn : r ≠ s := fun h => (lt_irrefl _ (h ▸ hh))
      simp [A,partialGraphRestoration,hn,(shearGraph_entry_horizontal P _ _).1 hh])
    (fun r s hrs => Matrix.diagonal_apply_ne _ (fun h => (lt_irrefl _ (h ▸ hrs))))
    (fun r s hrs => by
      have hh : exponent s 0 = exponent r 0 := by
        dsimp [grade] at hrs
        have hR := hb r
        have hS := hb s
        omega
      simp [A,B,partialGraphRestoration,Matrix.diagonal_apply,Matrix.one_apply,
        (shearGraph_entry_horizontal P _ _).2 hh,
        hExp.eq_iff])
  change A.det = B.det at Hdet
  exact Hdet.trans (by simp [B,Matrix.det_diagonal])

end Matrix

end PaperI.NullSlice
