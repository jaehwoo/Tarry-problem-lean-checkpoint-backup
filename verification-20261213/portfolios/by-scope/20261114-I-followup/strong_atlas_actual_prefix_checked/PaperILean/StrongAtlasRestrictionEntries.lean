import PaperILean.StrongAtlasMovingDeterminant
import PaperILean.StrongAtlasPolynomialGrades

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial Matrix
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open IteratedNormalFiltrationBasis (FullIndex fullPolynomial)
open QuadraticGridRestriction (sourceMonomial)

attribute [local irreducible] normalValue

theorem normalDerivative_sourceMonomial (r : ℕ) (e : Fin 3 → ℕ) :
    NormalFiltrationAction.normalDerivative r (sourceMonomial e) =
      C ((e 0).descFactorial r : ℝ) * ((X (0 : Fin 3))^(e 0-r) * X 1 ^ e 1 * X 2 ^ e 2) := by
  induction r with
  | zero => simp [NormalFiltrationAction.normalDerivative,sourceMonomial]
  | succ r ih =>
    have hs := Function.iterate_succ_apply' (pderiv (0 : Fin 3) : TriPoly → TriPoly)
      r (sourceMonomial e)
    change NormalFiltrationAction.normalDerivative (r+1) (sourceMonomial e) =
      pderiv 0 (NormalFiltrationAction.normalDerivative r (sourceMonomial e)) at hs
    rw [hs,ih,Nat.descFactorial_succ,Nat.cast_mul]
    have hpowY : pderiv (0 : Fin 3) ((X (1 : Fin 3) : TriPoly) ^ e 1) = 0 := by
      rw [pderiv_pow,pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),mul_zero]
    have hpowZ : pderiv (0 : Fin 3) ((X (2 : Fin 3) : TriPoly) ^ e 2) = 0 := by
      rw [pderiv_pow,pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),mul_zero]
    simp only [pderiv_mul,pderiv_C,pderiv_pow,pderiv_X_self,zero_mul,mul_one,mul_zero,
      add_zero,zero_add,map_mul,hpowY,hpowZ]
    rw [show e 0 - r - 1 = e 0 - (r+1) by omega, ← map_natCast C]
    ring

theorem fullPolynomial_single (D : ℕ) (c : FullIndex D) :
    (fullPolynomial D (Pi.single c (1 : ℝ))).val = sourceMonomial c.val := by
  change ((IteratedNormalFiltrationBasis.fullCoefficientEquiv D).symm (Pi.single c 1)).val = _
  rw [← IteratedNormalFiltrationBasis.fullCoefficientEquiv_basis_fun,LinearEquiv.symm_apply_apply]
  exact IteratedNormalFiltrationBasis.fullMonomialBasis_coe_apply D c

/-- The exact fixed-graph matrix entry for a monomial coefficient direction. -/
theorem substitutedRestrictionMatrix_entry (D : ℕ) (w : Bool) (q : Fin 3 → BiPoly)
    (r : SelectedRow w D) (c : FullIndex D) :
    substitutedRestrictionMatrix D w q r c =
      (c.val 0).descFactorial r.val.1 *
        coeff (exponentOf r) (q 0 ^ (c.val 0-r.val.1) * q 1 ^ c.val 1 * q 2 ^ c.val 2) := by
  change coeff (exponentOf r)
    (aeval q (NormalFiltrationAction.normalDerivative r.val.1
      (fullPolynomial D (Pi.single c (1 : ℝ))).val)) = _
  rw [fullPolynomial_single,normalDerivative_sourceMonomial]
  rw [map_mul,aeval_C,algebraMap_eq,coeff_C_mul]
  congr 1
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,aeval_X,aeval_X,aeval_X]

def quadraticGraph (A B C' : ℝ) : BiPoly :=
  C A * X 0 ^ 2 + C B * X 0 * X 1 + C C' * X 1 ^ 2

def quadraticCoordinates (A B C' : ℝ) : Fin 3 → BiPoly :=
  ![quadraticGraph A B C',X 0,X 1]

def fullOrdinaryColGrade (c : Fin 3 → ℕ) : ℕ := 2*c 0+c 1+c 2

def fullOrdinaryRowGrade {w D} (row : SelectedRow w D) : ℕ :=
  2*row.val.1 + row.val.2.1 + row.val.2.2

theorem weight_rowExponent (w : Fin 2 → ℕ) (i j : ℕ) :
    Finsupp.weight w (rowExponent i j) = i*w 0+j*w 1 := by
  change Finsupp.weight w (Finsupp.single 0 i + Finsupp.single 1 j) = _
  rw [map_add,Finsupp.weight_single,Finsupp.weight_single]
  rfl

theorem weightAtLeast_X (w : Fin 2 → ℕ) (i : Fin 2) :
    WeightAtLeast w (w i) (X i : BiPoly) := by
  rw [MvPolynomial.X,← show Finsupp.weight w (Finsupp.single i 1) = w i by
    rw [Finsupp.weight_single,one_nsmul]]
  exact weightAtLeast_monomial _ _

theorem weightAtLeast_of_homogeneous (w : Fin 2 → ℕ) (n : ℕ) (P : BiPoly)
    (h : P.IsWeightedHomogeneous w n) : WeightAtLeast w n P :=
  fun e he => h.coeff_eq_zero e he.ne

theorem quadraticGraph_homogeneous (A B C' : ℝ) :
    (quadraticGraph A B C').IsWeightedHomogeneous (fun _ : Fin 2 => (1:ℕ)) 2 := by
  let w := fun _ : Fin 2 => (1:ℕ)
  have ha := (isWeightedHomogeneous_C w A).mul ((isWeightedHomogeneous_X ℝ w (0 : Fin 2)).pow 2)
  have hb := ((isWeightedHomogeneous_C w B).mul (isWeightedHomogeneous_X ℝ w (0 : Fin 2))).mul
    (isWeightedHomogeneous_X ℝ w (1 : Fin 2))
  have hc := (isWeightedHomogeneous_C w C').mul ((isWeightedHomogeneous_X ℝ w (1 : Fin 2)).pow 2)
  have hA : (C A * X 0^2 : BiPoly).IsWeightedHomogeneous w 2 := by simpa [w] using ha
  have hB : (C B * X 0*X 1 : BiPoly).IsWeightedHomogeneous w 2 := by simpa [w] using hb
  have hC : (C C' * X 1^2 : BiPoly).IsWeightedHomogeneous w 2 := by simpa [w] using hc
  exact (hA.add hB).add hC

theorem quadraticRestriction_exact_grade (D : ℕ) (w : Bool) (A B C' : ℝ)
    (r : SelectedRow w D) (c : FullIndex D)
    (h : fullOrdinaryRowGrade r ≠ fullOrdinaryColGrade c.val) :
    substitutedRestrictionMatrix D w (quadraticCoordinates A B C') r c = 0 := by
  rw [substitutedRestrictionMatrix_entry]
  by_cases hrc : r.val.1 ≤ c.val 0
  · have he : (Finsupp.weight (fun _ : Fin 2 => (1:ℕ))) (exponentOf r) ≠
        (c.val 0-r.val.1) • (2:ℕ) + (c.val 1) • (1:ℕ) + (c.val 2) • (1:ℕ) := by
      rw [weight_rowExponent]
      simp only [mul_one,nsmul_eq_mul,Nat.cast_id]
      simp only [fullOrdinaryRowGrade,fullOrdinaryColGrade] at h
      omega
    have hg := (((quadraticGraph_homogeneous A B C').pow (c.val 0-r.val.1)).mul
      ((isWeightedHomogeneous_X ℝ (fun _ : Fin 2 => (1:ℕ)) (0 : Fin 2)).pow (c.val 1))).mul
      ((isWeightedHomogeneous_X ℝ (fun _ : Fin 2 => (1:ℕ)) (1 : Fin 2)).pow (c.val 2))
    change _ * coeff (exponentOf r)
      (quadraticGraph A B C' ^ (c.val 0-r.val.1) * X 0 ^ c.val 1 * X 1 ^ c.val 2) = 0
    rw [hg.coeff_eq_zero _ he,mul_zero]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hrc),Nat.cast_zero,zero_mul]


theorem substitutedRestrictionMatrix_eq_base (D : ℕ) (w : Bool)
    (r : SelectedRow w D) (c : FullIndex D) :
    substitutedRestrictionMatrix D w
        (quadraticCoordinates (if w then 1 else 0) (if w then 0 else 1) 0) r c =
      StrongAtlasFixedQuotientInterfaces.coefficientMap w D (Pi.single c (1 : ℝ)) r := by
  rfl

theorem quadraticRestriction_base_det_ne_zero (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (e : SelectedRow w D ≃ FullIndex D) :
    atlasDet e (substitutedRestrictionMatrix D w
      (quadraticCoordinates (if w then 1 else 0) (if w then 0 else 1) 0)) ≠ 0 := by
  classical
  let L := StrongAtlasFixedQuotientInterfaces.coefficientMap w D
  let g : (SelectedRow w D → ℝ) →ₗ[ℝ] (SelectedRow w D → ℝ) :=
    L ∘ₗ (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap
  have he (r c : SelectedRow w D) :
      (LinearMap.toMatrix' g) r c =
        substitutedRestrictionMatrix D w
          (quadraticCoordinates (if w then 1 else 0) (if w then 0 else 1) 0) r (e c) := by
    rw [substitutedRestrictionMatrix_eq_base]
    change g (Pi.single c 1) r = _
    have hp : (LinearEquiv.funCongrLeft ℝ ℝ e.symm) (Pi.single c 1) = Pi.single (e c) 1 := by
      ext k
      change (Pi.single c 1 : SelectedRow w D → ℝ) (e.symm k) =
        (Pi.single (e c) 1 : FullIndex D → ℝ) k
      simp [Pi.single_apply,e.symm_apply_eq]
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,hp]
  have hmat : LinearMap.toMatrix' g =
      (substitutedRestrictionMatrix D w
        (quadraticCoordinates (if w then 1 else 0) (if w then 0 else 1) 0)).submatrix id e := by
    ext r c
    exact he r c
  have hbij : Function.Bijective g :=
    (StrongAtlasFixedQuotientInterfaces.coefficientMap_bijective w D hD).comp
      (LinearEquiv.funCongrLeft ℝ ℝ e.symm).bijective
  rw [atlasDet,← hmat,LinearMap.det_toMatrix']
  exact (LinearEquiv.ofBijective g hbij).isUnit_det'.ne_zero

private theorem weightAtLeast_product_transfer (w : Fin 2 → ℕ)
    (a b c : ℕ) (Q Q' U U' V V' : BiPoly)
    (hQ : WeightAtLeast w 2 Q) (hQ' : WeightAtLeast w 2 Q')
    (hU : WeightAtLeast w 1 U) (hU' : WeightAtLeast w 1 U')
    (hV : WeightAtLeast w 1 V) (hV' : WeightAtLeast w 1 V')
    (hQe : WeightAtLeast w 3 (Q-Q')) (hUe : WeightAtLeast w 2 (U-U'))
    (hVe : WeightAtLeast w 2 (V-V')) :
    WeightAtLeast w (2*a+b+c+1) (Q^a*U^b*V^c-Q'^a*U'^b*V'^c) := by
  have h := weightAtLeast_pow_sub_pow hQ hQ' hQe a
  have h' := weightAtLeast_pow_sub_pow hU hU' hUe b
  have h'' := weightAtLeast_pow_sub_pow hV hV' hVe c
  have h1 := weightAtLeast_mul (weightAtLeast_mul h (weightAtLeast_pow hU b))
    (weightAtLeast_pow hV c)
  have h2 := weightAtLeast_mul (weightAtLeast_mul (weightAtLeast_pow hQ' a) h')
    (weightAtLeast_pow hV c)
  have h3 := weightAtLeast_mul
    (weightAtLeast_mul (weightAtLeast_pow hQ' a) (weightAtLeast_pow hU' b)) h''
  rw [show Q^a*U^b*V^c-Q'^a*U'^b*V'^c =
      (Q^a-Q'^a)*U^b*V^c + Q'^a*(U^b-U'^b)*V^c + Q'^a*U'^b*(V^c-V'^c) by ring]
  apply weightAtLeast_add (weightAtLeast_add _ _) _
  · simpa only [one_mul,Nat.add_right_comm (2*a) 1 b,Nat.add_right_comm (2*a+b) 1 c] using h1
  · simpa only [one_mul,← Nat.add_assoc,Nat.add_right_comm (2*a+b) 1 c] using h2
  · simpa only [one_mul,← Nat.add_assoc] using h3

theorem substitutedRestriction_ordinaryGrade_transfer (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (e : SelectedRow w D ≃ FullIndex D) (q : Fin 3 → BiPoly) (A B C' : ℝ)
    (hQ : WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) 2 (q 0))
    (hU : WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) 1 (q 1))
    (hV : WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) 1 (q 2))
    (hQe : WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) 3 (q 0-quadraticGraph A B C'))
    (hUe : WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) 2 (q 1-X 0))
    (hVe : WeightAtLeast (fun _ : Fin 2 => (1:ℕ)) 2 (q 2-X 1)) :
    atlasDet e (substitutedRestrictionMatrix D w q) =
      atlasDet e (substitutedRestrictionMatrix D w (quadraticCoordinates A B C')) := by
  let rowG : SelectedRow w D → ℕ := fullOrdinaryRowGrade
  let colG : FullIndex D → ℕ := fun col => fullOrdinaryColGrade col.val
  have hbal := total_grade_eq_of_nonsingular_model e _ rowG colG
    (quadraticRestriction_base_det_ne_zero D hD w e)
    (quadraticRestriction_exact_grade D w _ _ _)
  apply atlasDet_eq_of_grade_transfer e _ _ rowG colG hbal
  · intro r c h
    rw [substitutedRestrictionMatrix_entry]
    by_cases hr : r.val.1 ≤ c.val 0
    · have hp := weightAtLeast_mul
        (weightAtLeast_mul (weightAtLeast_pow hQ (c.val 0-r.val.1)) (weightAtLeast_pow hU (c.val 1)))
        (weightAtLeast_pow hV (c.val 2))
      have hi : Finsupp.weight (fun _ : Fin 2 => (1:ℕ)) (exponentOf r) <
          2*(c.val 0-r.val.1)+1*c.val 1+1*c.val 2 := by
        rw [weight_rowExponent]
        simp only [one_mul,mul_one,rowG,colG,fullOrdinaryRowGrade,fullOrdinaryColGrade] at *
        omega
      rw [hp _ hi,mul_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hr),Nat.cast_zero,zero_mul]
  · intro r c h
    exact quadraticRestriction_exact_grade D w A B C' r c h.ne
  · intro r c he
    rw [substitutedRestrictionMatrix_entry,substitutedRestrictionMatrix_entry]
    by_cases hr : r.val.1 ≤ c.val 0
    · have ht := weightAtLeast_product_transfer (fun _ : Fin 2 => (1:ℕ))
        (c.val 0-r.val.1) (c.val 1) (c.val 2) (q 0) (quadraticGraph A B C')
        (q 1) (X 0) (q 2) (X 1) hQ
        (weightAtLeast_of_homogeneous _ _ _ (quadraticGraph_homogeneous A B C')) hU
        (weightAtLeast_X _ 0) hV (weightAtLeast_X _ 1) hQe hUe hVe
      have hei : Finsupp.weight (fun _ : Fin 2 => (1:ℕ)) (exponentOf r) =
          2*(c.val 0-r.val.1)+c.val 1+c.val 2 := by
        rw [weight_rowExponent]
        simp only [mul_one,rowG,colG,fullOrdinaryRowGrade,fullOrdinaryColGrade] at *
        omega
      exact congrArg (_ * ·) (weightAtLeast_coeff_eq ht hei)
    · simp only [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hr),Nat.cast_zero,zero_mul]

end PaperI.StrongAtlas
