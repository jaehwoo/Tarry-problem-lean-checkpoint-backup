import PaperILean.GaussAtlasRows
import PaperILean.GaussAtlasGrade
import PaperILean.StrongAtlasRestrictionEntries

/-! Exact full matrix at the quadratic-profile model with affine scalar
seed. The directional correction is in physical y, expressed in the
same fixed reference directions as the graph rows. -/

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedInjectivity (BiPoly rowExponent)
open IteratedNormalFiltrationBasis (FullIndex)
open NormalFiltrationComplete (Orders fullRowEquiv)
open QuadraticGridRestriction (sourceMonomial)
open scoped BigOperators

abbrev coefficientGauge (k : ℕ) : Rows k ≃ FullIndex k := (fullRowEquiv k).symm

def modelRestriction (k r : ℕ) (A B C' : ℝ) (c : FullIndex k) : BiPoly :=
  substitutedRestriction k (quadraticCoordinates A B C') r (Pi.single c 1)

def readPoly (w : Bool) {k : ℕ} (a : Rows k) (P : BiPoly) : ℝ :=
  coeff (rowExponent (rowPair w a).1 (rowPair w a).2) P

def modelDirectional (e : Tangent) (P : BiPoly) : BiPoly :=
  C (e 0) * pderiv 0 P + C (e 1) * pderiv 1 P

def modelBaseMatrix (k : ℕ) (w : Bool) (A B C' : ℝ) : Matrix (Rows k) (FullIndex k) ℝ :=
  fun a c => readPoly w a (modelRestriction k a.1.val A B C' c)

def modelRowPolynomial (k : ℕ) (n : Orders k) (A B C' κ ell r₀ : ℝ)
    (e : Tangent) (φ : ℕ → ℝ) (a : Rows k) (c : FullIndex k) : BiPoly :=
  let K := modelRestriction k n.val A B C' c
  let W := C (-κ⁻¹) * K
  if a.1 = n then W
  else modelRestriction k a.1.val A B C' c + C (φ (a.1.val+1)) * W -
    if a.1.val = 0 then C (ell/r₀) * (C (-κ⁻¹) * modelDirectional e K) else 0

def modelMovingMatrix (k : ℕ) (n : Orders k) (w : Bool) (A B C' κ ell r₀ : ℝ)
    (e : Tangent) (φ : ℕ → ℝ) : Matrix (Rows k) (FullIndex k) ℝ :=
  fun a c =>
    let K := modelRestriction k n.val A B C' c
    let μ := -κ⁻¹
    if a.1 = n then μ * readPoly w a K
    else modelBaseMatrix k w A B C' a c + φ (a.1.val+1) * (μ * readPoly w a K) -
      if a.1.val = 0 then ell / r₀ * (μ * readPoly w a (modelDirectional e K)) else 0

theorem modelMovingMatrix_read_poly (k : ℕ) (n : Orders k) (w : Bool) (A B C' κ ell r₀ : ℝ)
    (e : Tangent) (φ : ℕ → ℝ) (a : Rows k) (c : FullIndex k) :
    modelMovingMatrix k n w A B C' κ ell r₀ e φ a c =
      readPoly w a (modelRowPolynomial k n A B C' κ ell r₀ e φ a c) := by
  by_cases h : a.1 = n
  · simp [modelMovingMatrix,modelRowPolynomial,h,readPoly,coeff_C_mul]
  · by_cases h0 : a.1.val = 0 <;>
      simp [modelMovingMatrix,modelRowPolynomial,h,h0,modelBaseMatrix,readPoly,
        coeff_add,coeff_sub,coeff_C_mul]

def modelRowGrade {k : ℕ} (w : Bool) (a : Rows k) : ℕ :=
  2*a.1.val + (rowPair w a).1 + (rowPair w a).2

def modelColGrade {k : ℕ} (c : FullIndex k) : ℕ :=
  fullOrdinaryColGrade c.val

theorem modelRestriction_expansion (k r : ℕ) (A B C' : ℝ) (c : FullIndex k) :
    modelRestriction k r A B C' c =
      C ((c.val 0).descFactorial r : ℝ) *
        (quadraticGraph A B C' ^ (c.val 0-r) * X 0 ^ c.val 1 * X 1 ^ c.val 2) := by
  change aeval (quadraticCoordinates A B C') (NormalFiltrationAction.normalDerivative r
    (IteratedNormalFiltrationBasis.fullPolynomial k (Pi.single c (1 : ℝ))).val) = _
  rw [fullPolynomial_single,normalDerivative_sourceMonomial]
  simp only [map_mul,map_pow,aeval_C,algebraMap_eq,aeval_X]
  rfl

theorem modelRestriction_exact_support (k r : ℕ) (A B C' : ℝ) (c : FullIndex k)
    (a : Fin 2 →₀ ℕ) (ha : Finsupp.weight (fun _ : Fin 2 => (1:ℕ)) a + 2*r ≠
      modelColGrade c) :
    coeff a (modelRestriction k r A B C' c) = 0 := by
  rw [modelRestriction_expansion]
  by_cases hn : r ≤ c.val 0
  · have hQ := (((quadraticGraph_homogeneous A B C').pow (c.val 0-r)).mul
      ((isWeightedHomogeneous_X ℝ (fun _ : Fin 2 => (1:ℕ)) (0 : Fin 2)).pow (c.val 1))).mul
      ((isWeightedHomogeneous_X ℝ (fun _ : Fin 2 => (1:ℕ)) (1 : Fin 2)).pow (c.val 2))
    have hne : Finsupp.weight (fun _ : Fin 2 => (1:ℕ)) a ≠
        (c.val 0 - r) • (2 : ℕ) + c.val 1 • (1 : ℕ) + c.val 2 • (1 : ℕ) := by
      simp only [nsmul_eq_mul,mul_one,Nat.cast_id]
      simp only [modelColGrade,fullOrdinaryColGrade] at ha
      omega
    rw [coeff_C_mul,hQ.coeff_eq_zero _ hne,mul_zero]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hn),Nat.cast_zero,map_zero,zero_mul,coeff_zero]

theorem modelBaseMatrix_exact_grade (k : ℕ) (w : Bool) (A B C' : ℝ)
    (a : Rows k) (c : FullIndex k) (h : modelRowGrade w a ≠ modelColGrade c) :
    modelBaseMatrix k w A B C' a c = 0 := by
  apply modelRestriction_exact_support
  rw [weight_rowExponent]
  simpa only [Nat.mul_one,modelRowGrade,add_comm,add_left_comm,add_assoc] using h

theorem coeff_pderiv_shift (P : BiPoly) (i : Fin 2) (t : Fin 2 →₀ ℕ) :
    coeff t (pderiv i P) = ((t i + 1 : ℕ) : ℝ) * coeff (Finsupp.single i 1 + t) P := by
  classical
  rw [← coeff_X_mul t i (pderiv i P)]
  induction P using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [X_mul_pderiv_monomial,smul_monomial]
    by_cases he : s = Finsupp.single i 1 + t
    · subst s
      simp only [coeff_monomial,if_pos rfl,if_true,Finsupp.add_apply,Finsupp.single_eq_same,
        nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      rw [add_comm (1:ℝ)]
    · have he' : Finsupp.single i 1 + t ≠ s := Ne.symm he
      simp [coeff_monomial,he,he']
  | add P Q hP hQ =>
    rw [map_add,mul_add,coeff_add,coeff_add,hP,hQ,mul_add]

theorem modelDirectional_zero_of_lower_grade {k : ℕ} (r : ℕ) (A B C' : ℝ)
    (c : FullIndex k) (e : Tangent) (a : Fin 2 →₀ ℕ)
    (h : modelColGrade c < Finsupp.weight (fun _ : Fin 2 => (1:ℕ)) a+2*r+1) :
    coeff a (modelDirectional e (modelRestriction k r A B C' c)) = 0 := by
  have hz (i : Fin 2) : coeff a (pderiv i (modelRestriction k r A B C' c)) = 0 := by
    rw [coeff_pderiv_shift,modelRestriction_exact_support, mul_zero]
    rw [map_add,Finsupp.weight_single,one_nsmul]
    omega
  rw [modelDirectional,coeff_add,coeff_C_mul,coeff_C_mul,hz,hz,mul_zero,mul_zero,add_zero]

theorem linearModel_det_transfer (k : ℕ) (n : Orders k) (hn : 1 ≤ n.val)
    (w : Bool) (A B C' κ ell r₀ : ℝ) (e : Tangent) (φ : ℕ → ℝ)
    (hBase : atlasDet (coefficientGauge k) (modelBaseMatrix k w A B C') ≠ 0) :
    atlasDet (coefficientGauge k) (modelMovingMatrix k n w A B C' κ ell r₀ e φ) =
      (∏ a : Rows k, if a.1.val = n.val then -κ⁻¹ else 1) *
      atlasDet (coefficientGauge k) (modelBaseMatrix k w A B C') := by
  apply linearModel_atlasDet_eq _ _ _ n.val (fun a => a.1.val) (modelRowGrade w) modelColGrade
    (highGraphRow n w) (fun a => φ (a.1.val+1)) (-κ⁻¹) hBase
  · exact modelBaseMatrix_exact_grade k w A B C'
  · intro a h
    exact congrArg Fin.val (highGraphRow_order n w a h)
  · intro a c h
    have he : a.1 = n := Fin.ext h
    simp [modelMovingMatrix,he,modelBaseMatrix,h]
  · intro a c h
    have he : a.1 ≠ n := fun h' => by
      have hh := congrArg Fin.val h'
      omega
    have hr : a.1.val ≠ 0 := by omega
    have hs := highGraphRow_order n w a h
    simp only [modelMovingMatrix,he,if_false,hr,sub_zero,hs,if_true,highGraphRow_pair n w a h]
    unfold readPoly
    rw [highGraphRow_pair n w a h]
  · intro a c h hCol
    have he : a.1 ≠ n := fun h' => by
      have hh := congrArg Fin.val h'
      omega
    have hp : readPoly w a (modelRestriction k n.val A B C' c) = 0 := by
      unfold readPoly
      apply modelRestriction_exact_support
      rw [weight_rowExponent]
      simp only [Nat.mul_one]
      simp only [modelRowGrade] at hCol
      omega
    have hy : readPoly w a (modelDirectional e (modelRestriction k n.val A B C' c)) = 0 := by
      unfold readPoly
      apply modelDirectional_zero_of_lower_grade
      rw [weight_rowExponent]
      simp only [Nat.mul_one]
      simp only [modelRowGrade] at hCol
      omega
    simp [modelMovingMatrix,he,hp,hy]

end PaperI.GaussAtlas
