import PaperILean.StrongAtlasRestrictionEntries
import PaperILean.FiniteSlopesQuadraticCovariance
import Mathlib.Data.Nat.Choose.Multinomial

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial
open StrongAtlasFixedInjectivity
open IteratedNormalFiltrationBasis (FullIndex)
open PaperI.FiniteSlopes.Quadratic (entry entryFactor connectedPowers mem_connectedPowers)

def normalColumnIndex {D : ℕ} (c : FullIndex D) : ℕ × ℕ × ℕ :=
  (c.val 0,c.val 1,c.val 2)

private def quadraticTerm (A B C' : ℝ) : Fin 3 → BiPoly :=
  ![C A * X 0^2,C B * X 0*X 1,C C' * X 1^2]

private theorem quadraticGraph_eq_sum (A B C' : ℝ) :
    quadraticGraph A B C' = ∑ i, quadraticTerm A B C' i := by
  simp [quadraticGraph,quadraticTerm,Fin.sum_univ_succ,add_assoc]

private theorem quadraticTerm_monomials (A B C' : ℝ) :
    quadraticTerm A B C' 0 = monomial (rowExponent 2 0) A ∧
    quadraticTerm A B C' 1 = monomial (rowExponent 1 1) B ∧
    quadraticTerm A B C' 2 = monomial (rowExponent 0 2) C' := by
  refine ⟨?_,?_,?_⟩
  · change C A * (X (0 : Fin 2) : BiPoly)^2 = _
    rw [X_pow_eq_monomial,C_mul_monomial,mul_one]
    simp [rowExponent,QuadraticGridRestriction.rowExponent]
  · change C B * (X (0 : Fin 2) : BiPoly) * X 1 = _
    simp [MvPolynomial.X,C_mul_monomial,monomial_mul,rowExponent,QuadraticGridRestriction.rowExponent]
  · change C C' * (X (1 : Fin 2) : BiPoly)^2 = _
    rw [X_pow_eq_monomial,C_mul_monomial,mul_one]
    simp [rowExponent,QuadraticGridRestriction.rowExponent]

private theorem rowExponent_smul (k i j : ℕ) :
    k • rowExponent i j = rowExponent (k*i) (k*j) := by
  ext a
  fin_cases a
  · simp [Finsupp.smul_apply,(rowExponent_coordinates _ _).1,nsmul_eq_mul]
  · simp [Finsupp.smul_apply,(rowExponent_coordinates _ _).2,nsmul_eq_mul]

private theorem rowExponent_add (i j a b : ℕ) :
    rowExponent i j + rowExponent a b = rowExponent (i+a) (j+b) := by
  ext k
  fin_cases k
  · change rowExponent i j 0 + rowExponent a b 0 = rowExponent (i+a) (j+b) 0
    simp only [(rowExponent_coordinates _ _).1]
  · change rowExponent i j 1 + rowExponent a b 1 = rowExponent (i+a) (j+b) 1
    simp only [(rowExponent_coordinates _ _).2]

private theorem rowExponent_eq_iff (i j a b : ℕ) :
    rowExponent i j = rowExponent a b ↔ i=a ∧ j=b := by
  constructor
  · intro h
    exact ⟨by simpa only [(rowExponent_coordinates _ _).1] using
        congrArg (fun e : Fin 2 →₀ ℕ => e 0) h,
      by simpa only [(rowExponent_coordinates _ _).2] using
        congrArg (fun e : Fin 2 →₀ ℕ => e 1) h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem quadratic_pow_scaled_monomial (A B C' : ℝ) (p : Fin 3 → ℕ) (b c : ℕ) :
    (∏ i : Fin 3, quadraticTerm A B C' i ^ p i) * X 0 ^ b * X 1 ^ c =
      monomial (rowExponent (2*p 0+p 1+b) (p 1+2*p 2+c))
        (A^p 0*B^p 1*C'^p 2) := by
  obtain ⟨h0,h1,h2⟩ := quadraticTerm_monomials A B C'
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two,mul_one,h0,h1,h2]
  simp only [monomial_pow,rowExponent_smul,monomial_mul,rowExponent_add,
    X_pow_eq_monomial,mul_one, zero_mul, mul_zero, zero_add, add_zero]
  apply congrArg₂ (fun (e : Fin 2 →₀ ℕ) (z : ℝ) => monomial e z)
  · ext k
    fin_cases k <;>
      simp [rowExponent,QuadraticGridRestriction.rowExponent,Finsupp.single_apply,
        Finsupp.smul_apply,nsmul_eq_mul] <;> ring
  · ring

private def chosenPowers (p : Fin 3 → ℕ) : ℕ × ℕ × ℕ := (p 0,p 1,p 2)

private theorem chosenPowers_injective : Function.Injective chosenPowers := by
  intro p q h
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg (fun v : ℕ × ℕ × ℕ => v.2.1) h
  · exact congrArg (fun v : ℕ × ℕ × ℕ => v.2.2) h

private theorem normalCast_mul_multinomial (a r : ℕ) (p : Fin 3 → ℕ)
    (hp : p 0+p 1+p 2 = a-r) (hr : r ≤ a) :
    ((a.descFactorial r * Nat.multinomial Finset.univ p : ℕ) : ℝ) =
      (entryFactor (a,0,0) (chosenPowers p) : ℝ) := by
  have hF : (p 0).factorial * (p 1).factorial * (p 2).factorial *
      Nat.multinomial Finset.univ p = (a-r).factorial := by
    have h := Nat.multinomial_spec Finset.univ p
    have hsum : (∑ i : Fin 3, p i) = a-r := by simpa [Fin.sum_univ_succ,add_assoc] using hp
    rw [hsum] at h
    simpa only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,
      Fin.succ_zero_eq_one,Fin.succ_one_eq_two,mul_assoc] using h
  have he : ((p 0).factorial * (p 1).factorial * (p 2).factorial) *
      (a.descFactorial r * Nat.multinomial Finset.univ p) = a.factorial := by
    rw [← Nat.factorial_mul_descFactorial hr,← hF]
    ac_rfl
  exact_mod_cast (show a.descFactorial r * Nat.multinomial Finset.univ p =
      entryFactor (a,0,0) (chosenPowers p) from by
    rw [entryFactor,chosenPowers,← he,Nat.mul_div_cancel_left _ (by positivity)])

theorem quadraticRestriction_literal_entry (D : ℕ) (w : Bool) (A B C' : ℝ)
    (r : SelectedRow w D) (c : FullIndex D) :
    substitutedRestrictionMatrix D w (quadraticCoordinates A B C') r c =
      entry r.val (normalColumnIndex c) A B C' := by
  classical
  rw [substitutedRestrictionMatrix_entry]
  let a := c.val 0
  let b := c.val 1
  let c' := c.val 2
  let n := r.val.1
  let i := r.val.2.1
  let j := r.val.2.2
  change (a.descFactorial n : ℝ) *
      coeff (rowExponent i j) (quadraticGraph A B C'^(a-n)*X 0^b*X 1^c') =
    entry (n,i,j) (a,b,c') A B C'
  by_cases hn : n ≤ a
  · rw [quadraticGraph_eq_sum,Finset.sum_pow_eq_sum_piAntidiag]
    simp only [Finset.sum_mul,coeff_sum,Finset.mul_sum]
    unfold entry
    let S : Finset (Fin 3 → ℕ) := (Finset.univ.piAntidiag (a-n)).filter
      (fun p => 2*p 0+p 1+b=i ∧ p 1+2*p 2+c'=j)
    have hterm (p : Fin 3 → ℕ) :
        (a.descFactorial n : ℝ) * coeff (rowExponent i j)
          ((Nat.multinomial Finset.univ p : BiPoly) *
            (∏ i : Fin 3, quadraticTerm A B C' i ^ p i) * X 0 ^ b * X 1 ^ c') =
        if 2*p 0+p 1+b=i ∧ p 1+2*p 2+c'=j then
          (a.descFactorial n : ℝ) * (Nat.multinomial Finset.univ p : ℝ) *
            (A ^ p 0 * B ^ p 1 * C' ^ p 2) else 0 := by
      rw [show (Nat.multinomial Finset.univ p : BiPoly) =
          C (Nat.multinomial Finset.univ p : ℝ) by exact (map_natCast C _).symm]
      rw [show C (Nat.multinomial Finset.univ p : ℝ) *
          (∏ i : Fin 3, quadraticTerm A B C' i ^ p i) * X 0 ^ b * X 1 ^ c' =
        C (Nat.multinomial Finset.univ p : ℝ) *
          ((∏ i : Fin 3, quadraticTerm A B C' i ^ p i) * X 0 ^ b * X 1 ^ c') by ring,
        quadratic_pow_scaled_monomial, coeff_C_mul,coeff_monomial]
      simp only [rowExponent_eq_iff]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    change ∑ p ∈ S, _ = _
    apply Finset.sum_bij (fun p _ => chosenPowers p)
    · intro p hp
      obtain ⟨hp,hij⟩ := Finset.mem_filter.mp hp
      have hsum := (Finset.mem_piAntidiag.mp hp).1
      change (∑ i : Fin 3, p i) = a-n at hsum
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two,← add_assoc] at hsum
      apply mem_connectedPowers.mpr
      exact ⟨by change p 0+p 1+p 2+n = a; omega,hij.1,hij.2⟩
    · intro p _ q _ h
      exact chosenPowers_injective h
    · intro p hp
      obtain ⟨hs,hi,hj⟩ := mem_connectedPowers.mp hp
      let q : Fin 3 → ℕ := ![p.1,p.2.1,p.2.2]
      have hsq : (∑ i : Fin 3, q i) = a-n := by
        simp [q,Fin.sum_univ_succ]
        change p.1+p.2.1+p.2.2+n=a at hs
        omega
      have hq : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr
        ⟨hsq,fun _ _ => Finset.mem_univ _⟩,hi,hj⟩
      exact ⟨q,hq,by cases p; rfl⟩
    · intro p hp
      have hs := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hp).1).1
      change (∑ i : Fin 3, p i) = a-n at hs
      have hsum : p 0+p 1+p 2 = a-n := by simpa [Fin.sum_univ_succ,add_assoc] using hs
      rw [← Nat.cast_mul,normalCast_mul_multinomial a n p hsum hn]
      unfold entryFactor chosenPowers
      ring
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hn),Nat.cast_zero,zero_mul]
    unfold entry
    symm
    apply Finset.sum_eq_zero
    intro p hp
    have h := (mem_connectedPowers.mp hp).1
    change p.1+p.2.1+p.2.2+n=a at h
    omega

end PaperI.StrongAtlas
