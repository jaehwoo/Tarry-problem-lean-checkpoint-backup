import PaperILean.NullSliceLinear
import PaperILean.StrongAtlasRowElimination
import Mathlib.LinearAlgebra.Matrix.Block

/-! Four physical Taylor coefficients of the null graph, at the original
ordered tangential coordinates rather than after an external shear. -/

noncomputable section

namespace PaperI.NullSlice

open Filter Matrix MvPolynomial OrderMIncidence StrongAtlas StrongAtlasFixedInjectivity
open scoped Topology Matrix

abbrev NormalRows := Fin 4 → ℝ

/-- The four removed rows in I2349, as tangential exponents. -/
def nullGraphExponent (i : Fin 4) : Fin 2 →₀ ℕ :=
  StrongAtlasFixedInjectivity.rowExponent (OrderMSlice.Chart.null.yOrders i)
    (OrderMSlice.Chart.null.zOrders i)

private theorem nullGraphExponent_coordinates (i : Fin 4) :
    nullGraphExponent i 0 = ![0,1,0,0] i ∧
      nullGraphExponent i 1 = ![0,0,1,2] i := by
  fin_cases i <;> exact rowExponent_coordinates _ _

theorem nullGraphExponent_injective : Function.Injective nullGraphExponent := by
  intro i j h
  have h0 := congrArg (fun e : Fin 2 →₀ ℕ => e 0) h
  have h1 := congrArg (fun e : Fin 2 →₀ ℕ => e 1) h
  simp only [(nullGraphExponent_coordinates _).1] at h0
  simp only [(nullGraphExponent_coordinates _).2] at h1
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem nullGraphExponent_order {i j : Fin 4}
    (h : nullGraphExponent j ≤ nullGraphExponent i) : j ≤ i := by
  have h0 := h 0
  have h1 := h 1
  simp only [(nullGraphExponent_coordinates _).1] at h0
  simp only [(nullGraphExponent_coordinates _).2] at h1
  fin_cases i <;> fin_cases j <;> first | decide | (simp at h0 h1)

private theorem nullGraphExponent_eq (e : Fin 2 →₀ ℕ) (j : Fin 4)
    (h0 : e 0 = ![0,1,0,0] j) (h1 : e 1 = ![0,0,1,2] j) :
    e = nullGraphExponent j := by
  ext k
  fin_cases k
  · exact h0.trans (nullGraphExponent_coordinates _).1.symm
  · exact h1.trans (nullGraphExponent_coordinates _).2.symm

/-- The four rows form a downward closed set. No mixed term may replace
one of these four rows when truncating a product of two physical jets. -/
theorem nullGraphExponent_downward (i : Fin 4) (e : Fin 2 →₀ ℕ)
    (he : e ≤ nullGraphExponent i) : ∃ j : Fin 4, e = nullGraphExponent j := by
  have h0 := he 0
  have h1 := he 1
  simp only [(nullGraphExponent_coordinates _).1] at h0
  simp only [(nullGraphExponent_coordinates _).2] at h1
  fin_cases i <;> simp at h0 h1
  · exact ⟨0, nullGraphExponent_eq e 0 (by simp; omega) (by simp; omega)⟩
  · by_cases h : e 0 = 0
    · exact ⟨0, nullGraphExponent_eq e 0 h (by simp; omega)⟩
    · exact ⟨1, nullGraphExponent_eq e 1 (by simp; omega) (by simp; omega)⟩
  · by_cases h : e 1 = 0
    · exact ⟨0, nullGraphExponent_eq e 0 (by simp; omega) h⟩
    · exact ⟨2, nullGraphExponent_eq e 2 (by simp; omega) (by simp; omega)⟩
  · by_cases h : e 1 = 0
    · exact ⟨0, nullGraphExponent_eq e 0 (by simp; omega) h⟩
    by_cases h' : e 1 = 1
    · exact ⟨2, nullGraphExponent_eq e 2 (by simp; omega) h'⟩
    · exact ⟨3, nullGraphExponent_eq e 3 (by simp; omega) (by simp; omega)⟩

def physicalFourJet (P : BiPoly) : NormalRows := fun i => coeff (nullGraphExponent i) P

def physicalFourProduct (P : BiPoly) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if nullGraphExponent j ≤ nullGraphExponent i
    then coeff (nullGraphExponent i - nullGraphExponent j) P else 0

theorem physicalFourProduct_apply (P Q : BiPoly) :
    physicalFourProduct P *ᵥ physicalFourJet Q = physicalFourJet (P * Q) := by
  funext i
  simp only [mulVec, dotProduct, physicalFourProduct, physicalFourJet, ite_mul, zero_mul, coeff_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => (nullGraphExponent i-nullGraphExponent j,nullGraphExponent j)) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_antidiagonal.mpr (tsub_add_cancel_of_le (Finset.mem_filter.mp hj).2)
  · intro j hj s hs hjs
    exact nullGraphExponent_injective (congrArg Prod.snd hjs)
  · intro p hp
    have hp' : p.1 + p.2 = nullGraphExponent i := Finset.mem_antidiagonal.mp hp
    have hle : p.2 ≤ nullGraphExponent i := by rw [← hp']; exact le_add_self
    obtain ⟨j,hj⟩ := nullGraphExponent_downward i p.2 hle
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj ▸ hle⟩, Prod.ext ?_ hj.symm⟩
    change nullGraphExponent i - nullGraphExponent j = p.1
    rw [← hj, ← hp', add_tsub_cancel_right]
  · intro j hj
    rfl

theorem physicalFourProduct_det (P : BiPoly) :
    (physicalFourProduct P).det = (coeff 0 P) ^ 4 := by
  have htri : (physicalFourProduct P).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hneq : ¬nullGraphExponent j ≤ nullGraphExponent i := fun h =>
      (not_lt_of_ge (nullGraphExponent_order h)) hij
    exact if_neg hneq
  rw [Matrix.det_of_lowerTriangular _ htri]
  simp [physicalFourProduct]

def physicalFourLinear (P : BiPoly) : NormalRows →L[ℝ] NormalRows :=
  (physicalFourProduct P).toLin'.toContinuousLinearMap

@[simp] theorem physicalFourLinear_apply (P : BiPoly) (v : NormalRows) :
    physicalFourLinear P v = physicalFourProduct P *ᵥ v := rfl

@[simp] theorem physicalFourLinear_det (P : BiPoly) :
    (physicalFourLinear P).det = (coeff 0 P) ^ 4 := by
  change LinearMap.det (physicalFourProduct P).toLin' = _
  rw [LinearMap.det_toLin', physicalFourProduct_det]

/-- Exact differentiation of the low physical graph identity. The columns
are ordinary monomial directions even when the full graph map uses a shear.
`Q` is the coefficient of the divided difference of the normal polynomial;
its off-diagonal graph terms are retained, rather than replacing it by its
constant tangent coefficient. -/
theorem physical_constraint_differential
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → NormalRows) (Q : E → Fin 4 → Fin 4 → ℝ)
    (L : E →L[ℝ] NormalRows) (a : E) (e : ℝ)
    (hf : DifferentiableAt ℝ f a) (hQ : DifferentiableAt ℝ Q a)
    (hbase : f a = 0)
    (hIdentity : (fun v => Q v *ᵥ f v) =ᶠ[𝓝 a] (fun v => (-e) • L v)) :
    ∀ v, Q a *ᵥ (fderiv ℝ f a v) = (-e) • L v := by
  intro v
  funext i
  have hg : (fun x => (Q x *ᵥ f x) i) =ᶠ[𝓝 a] (fun x => ((-e) • L x) i) :=
    hIdentity.mono (fun x hx => congrFun hx i)
  let Lrow : (Fin 4 → Fin 4 → ℝ) →L[ℝ] NormalRows := ContinuousLinearMap.proj i
  let Lentry (j : Fin 4) : NormalRows →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hQij (j : Fin 4) : HasFDerivAt (fun x => Q x i j)
      ((Lentry j).comp (Lrow.comp (fderiv ℝ Q a))) a :=
    (Lentry j).hasFDerivAt.comp a (Lrow.hasFDerivAt.comp a hQ.hasFDerivAt)
  have hfj (j : Fin 4) : HasFDerivAt (fun x => f x j)
      ((Lentry j).comp (fderiv ℝ f a)) a :=
    (Lentry j).hasFDerivAt.comp a hf.hasFDerivAt
  have hprod (j : Fin 4) := (hQij j).mul (hfj j)
  have hs := HasFDerivAt.sum (u := Finset.univ) fun j _ => hprod j
  have hq : HasFDerivAt (fun x => (Q x *ᵥ f x) i)
      (∑ j : Fin 4, Q a i j • (Lentry j).comp (fderiv ℝ f a)) a := by
    change HasFDerivAt (fun x => ∑ j : Fin 4, Q x i j * f x j) _ a
    convert hs using 1
    simp only [hbase,Pi.zero_apply,smul_zero,zero_smul,add_zero,zero_add]
  let d := Lentry i ∘L ((-e) • L)
  have ht : HasFDerivAt (fun x => ((-e) • L x) i) d a :=
    (Lentry i).hasFDerivAt.comp a (((-e) • L).hasFDerivAt)
  have hj := congrArg (fun T : E →L[ℝ] ℝ => T v)
    ((hq.congr_of_eventuallyEq hg.symm).fderiv.symm.trans ht.fderiv)
  simpa [mulVec,dotProduct,d,Lentry,ContinuousLinearMap.sum_apply,smul_eq_mul] using hj

end PaperI.NullSlice
