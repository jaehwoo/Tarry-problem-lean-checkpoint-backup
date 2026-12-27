import SXScale
import AGrade

/-! II1307–1405. Compare the degree-six affine entries on each preserved
grade before summing over determinant permutations. Pa is evaluated on
its limiting slice b=d=0. RQUniform handles nonzero mixing. -/
noncomputable section
open PaperI MvPolynomial
open PaperII.SVChart (inputIndex inputEquiv inputExponentSums)
open PaperII.FChart (TopPair det_top)

namespace PaperII.AChart.Agree
theorem affine_six (g g' : Fin 6 → ℝ) (hd : g 3 = 0) (hd' : g' 3 = 0) (he : g 4 = g' 4)
    (h : Agree b b (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2))
      (X 0+C (g' 0)*X 1+C (g' 1)*X 2+C (g' 2))) (ν μ : MonomialIndex 6) :
    TopPair ((μ.val 0).val*b+(μ.val 2).val) ((ν.val 0).val*b+(ν.val 2).val)
      (SamplingScaling.entry 6 (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ)
      (SamplingScaling.entry 6 (SamplingScaling.sourceShift g') (SamplingScaling.sourceLinear g') ν μ) := by
  have hy : Agree b 0 (X 1+C (g 3)*X 2+C (g 4)) (X 1+C (g' 3)*X 2+C (g' 4)) := by
    simp only [hd,hd',he,map_zero,zero_mul,add_zero]
    exact (variable_term 1 (by simp [grade])).add (scalar _)
  have hz : Agree b 1 (X 2+C (g 5)) (X 2+C (g' 5)) :=
    (variable_term 2 (by simp [grade])).add (shift _ _)
  have hp := ((h.pow (μ.val 0).val).mul (hy.pow (μ.val 1).val)).mul (hz.pow (μ.val 2).val)
  rw [mul_one,mul_zero,add_zero] at hp
  rw [SamplingScaling.source_entry_literal, SamplingScaling.source_entry_literal]
  exact hp (monomialExponent ν)


#print axioms affine_six
end PaperII.AChart.Agree
namespace PaperII.SRChart.Z
open PaperII.AChart (Agree)
def inGrade (b : ℕ) (j : Fin 83) : ℕ :=
  ((inputIndex j).val 0).val*b + ((inputIndex j).val 2).val

def outGrade (b : ℕ) (m : Model) (i : Fin 83) : ℕ :=
  ((literalRows m i).2.val 0).val*b + ((literalRows m i).2.val 2).val

theorem input_grade (b : ℕ) : ∑ j, inGrade b j = 126*b+126 := by
  unfold inGrade
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show (∑ j, ((inputIndex j).val 0).val) = 126 from congrFun inputExponentSums 0,
    show (∑ j, ((inputIndex j).val 2).val) = 126 from congrFun inputExponentSums 2]

theorem output_grade (b : ℕ) (m : Model) :
    ∑ j, outGrade b m j = exponents m 0*b+exponents m 2 := by
  unfold outGrade
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show (∑ j, ((literalRows m j).2.val 0).val) = _ from congrFun (rowExponentSums m) 0,
    show (∑ j, ((literalRows m j).2.val 2).val) = _ from congrFun (rowExponentSums m) 2]

theorem parab_grade (h h' : Fin 4 → Fin 6 → ℝ) (ha : ∀ i, h i 0 = h' i 0)
    (hb : ∀ i, h i 1 = 0) (hb' : ∀ i, h' i 1 = 0) (hc : ∀ i, h i 2 = h' i 2)
    (hd : ∀ i, h i 3 = 0) (hd' : ∀ i, h' i 3 = 0) (he : ∀ i, h i 4 = h' i 4) :
    (minorMatrix .Pa h).det = (minorMatrix .Pa h').det := by
  refine det_top _ _ (inGrade 0) (outGrade 0 .Pa) ?_ ?_
  · rw [input_grade,output_grade]; rfl
  intro i j
  let t := (literalRows .Pa i).1
  exact Agree.affine_six (h t) (h' t) (hd t) (hd' t) (he t)
    (Agree.parab _ _ (hb t) (hb' t) (ha t) (hc t)) (literalRows .Pa i).2 (inputEquiv j)

theorem mixed_grade (h h' : Fin 4 → Fin 6 → ℝ) (hb : ∀ i, h i 1 = h' i 1)
    (hd : ∀ i, h i 3 = 0) (hd' : ∀ i, h' i 3 = 0) (he : ∀ i, h i 4 = h' i 4) :
    (minorMatrix .Me h).det = (minorMatrix .Me h').det := by
  refine det_top _ _ (inGrade 1) (outGrade 1 .Me) ?_ ?_
  · rw [input_grade,output_grade]; rfl
  intro i j
  let t := (literalRows .Me i).1
  exact Agree.affine_six (h t) (h' t) (hd t) (hd' t) (he t)
    (Agree.mixed _ _ (hb t)) (literalRows .Me i).2 (inputEquiv j)


#print axioms input_grade
#print axioms output_grade
#print axioms parab_grade
#print axioms mixed_grade
end PaperII.SRChart.Z

namespace PaperII.FChart.Agree
theorem affine_six (g g' : Fin 6 → ℝ) (hf : g 5 = g' 5)
    (h : Agree n (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2))
      (X 0+C (g' 0)*X 1+C (g' 1)*X 2+C (g' 2))) (ν μ : MonomialIndex 6) :
    TopPair ((μ.val 0).val*n+(μ.val 1).val) (ν.val 1).val
      (SamplingScaling.entry 6 (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ)
      (SamplingScaling.entry 6 (SamplingScaling.sourceShift g') (SamplingScaling.sourceLinear g') ν μ) := by
  have hy : Agree 1 (X 1+C (g 3)*X 2+C (g 4)) (X 1+C (g' 3)*X 2+C (g' 4)) :=
    ((variable_term 1 (by simp)).add (low _ _)).add (shift _ _)
  have hz : Agree 0 (X 2+C (g 5)) (X 2+C (g' 5)) := by
    rw [hf]
    exact (variable_term 2 (by simp)).add (scalar _)
  have he := ((h.pow (μ.val 0).val).mul (hy.pow (μ.val 1).val)).mul (hz.pow (μ.val 2).val)
  rw [mul_one,mul_zero,add_zero] at he
  rw [SamplingScaling.source_entry_literal, SamplingScaling.source_entry_literal]
  exact he (monomialExponent ν)


#print axioms affine_six
end PaperII.FChart.Agree
namespace PaperII.SRChart.Y
open PaperII.FChart (Agree)
def inGrade (n : ℕ) (j : Fin 83) : ℕ :=
  ((inputIndex j).val 0).val*n + ((inputIndex j).val 1).val

def outGrade (m : Model) (i : Fin 83) : ℕ :=
  ((literalRows m i).2.val 1).val

theorem input_grade (n : ℕ) : ∑ j, inGrade n j = 126*n+126 := by
  unfold inGrade
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show (∑ j, ((inputIndex j).val 0).val) = 126 from congrFun inputExponentSums 0,
    show (∑ j, ((inputIndex j).val 1).val) = 126 from congrFun inputExponentSums 1]

theorem parab_grade (h h' : Fin 4 → Fin 6 → ℝ) (ha : ∀ i, h i 0 = 0)
    (ha' : ∀ i, h' i 0 = 0) (hb : ∀ i, h i 1 = h' i 1)
    (hc : ∀ i, h i 2 = h' i 2) (hf : ∀ i, h i 5 = h' i 5) :
    (minorMatrix .Pf h).det = (minorMatrix .Pf h').det := by
  refine det_top _ _ (inGrade 0) (outGrade .Pf) ?_ ?_
  · rw [input_grade]
    exact (congrFun (rowExponentSums .Pf) 1).symm
  intro i j
  let t := (literalRows .Pf i).1
  exact Agree.affine_six (h t) (h' t) (hf t)
    (Agree.firstP _ _ (ha t) (ha' t) (hb t) (hc t)) (literalRows .Pf i).2 (inputEquiv j)


#print axioms input_grade
#print axioms parab_grade
end PaperII.SRChart.Y

namespace PaperII.SRChart.XY
open PaperII.FChart (Poly)
def grade (b : ℕ) (e : Fin 3 →₀ ℕ) : ℕ := e 0*b + e 1

theorem grade_add (b : ℕ) (e f : Fin 3 →₀ ℕ) : grade b (e+f) = grade b e + grade b f := by
  simp only [grade,Finsupp.add_apply,add_mul]
  omega

def Agree (b n : ℕ) (p q : Poly) : Prop :=
  ∀ e : Fin 3 →₀ ℕ, TopPair n (grade b e) (coeff e p) (coeff e q)

namespace Agree
variable {b n k : ℕ} {p q r s : Poly}

theorem add (h : Agree b n p q) (g : Agree b n r s) : Agree b n (p+r) (q+s) := by
  intro e he
  rw [coeff_add,coeff_add]
  exact ⟨congrArg₂ (· + ·) (h e he).1 (g e he).1,
    fun hi => by rw [(h e he).2 hi,(g e he).2 hi,add_zero]⟩

theorem mul (h : Agree b n p q) (g : Agree b k r s) : Agree b (n+k) (p*r) (q*s) := by
  intro e he
  rw [coeff_mul,coeff_mul]
  have aux (v : (Fin 3 →₀ ℕ) × (Fin 3 →₀ ℕ)) (hv : v ∈ Finset.antidiagonal e) :
      TopPair (n+k) (grade b e) (coeff v.1 p * coeff v.2 r) (coeff v.1 q * coeff v.2 s) := by
    rw [← Finset.mem_antidiagonal.mp hv, grade_add]
    exact (h v.1).mul (g v.2)
  exact ⟨Finset.sum_congr rfl (fun v hv => (aux v hv he).1),
    fun hi => Finset.sum_eq_zero (fun v hv => (aux v hv he).2 hi)⟩

theorem pow (h : Agree b n p q) (a : ℕ) : Agree b (a*n) (p^a) (q^a) := by
  induction a with
  | zero =>
    rw [zero_mul,pow_zero,pow_zero]
    intro e _
    refine ⟨rfl,fun he => ?_⟩
    rw [coeff_one,if_neg]
    rintro rfl
    simp [grade] at he
  | succ a ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ]
    exact ih.mul h

theorem variable_term (i : Fin 3) (hi : grade b (Finsupp.single i 1) ≤ n) :
    Agree b n (X i) (X i) := by
  intro e _
  refine ⟨rfl,fun he => ?_⟩
  rw [coeff_X',if_neg]
  rintro rfl
  exact (not_lt.mpr hi) he

theorem scalar (x : ℝ) : Agree b n (C x) (C x) := by
  intro e _
  refine ⟨rfl,fun he => ?_⟩
  rw [coeff_C,if_neg]
  rintro rfl
  simp [grade] at he

theorem shift (x y : ℝ) : Agree b 1 (C x) (C y) := by
  intro e he
  have hn : (0 : Fin 3 →₀ ℕ) ≠ e := by
    rintro rfl
    simp [grade] at he
  rw [coeff_C,coeff_C,if_neg hn,if_neg hn]
  exact ⟨rfl,fun _ => rfl⟩



theorem low (x y : ℝ) : Agree 1 1 (C x * X 2) (C y * X 2) :=
  (shift _ _).mul (variable_term 2 (n := 0) (by simp [grade]))
theorem firstM (g g' : Fin 6 → ℝ) (ha : g 0 = g' 0) :
    Agree 1 1 (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2)) (X 0+C (g' 0)*X 1+C (g' 1)*X 2+C (g' 2)) := by
  rw [ha]
  have h : Agree 1 1 (C (g' 0)*X 1) (C (g' 0)*X 1) :=
    (scalar (n := 0) _).mul (variable_term 1 (n := 1) (by simp [grade]))
  exact (((variable_term 0 (by simp [grade])).add h).add (low _ _)).add (shift _ _)

theorem affine (g g' : Fin 6 → ℝ) (hf : g 5 = g' 5)
    (h : Agree 1 1 (X 0+C (g 0)*X 1+C (g 1)*X 2+C (g 2))
      (X 0+C (g' 0)*X 1+C (g' 1)*X 2+C (g' 2))) (ν μ : MonomialIndex 6) :
    TopPair ((μ.val 0).val*1+(μ.val 1).val) ((ν.val 0).val*1+(ν.val 1).val)
      (SamplingScaling.entry 6 (SamplingScaling.sourceShift g) (SamplingScaling.sourceLinear g) ν μ)
      (SamplingScaling.entry 6 (SamplingScaling.sourceShift g') (SamplingScaling.sourceLinear g') ν μ) := by
  have hy : Agree 1 1 (X 1+C (g 3)*X 2+C (g 4)) (X 1+C (g' 3)*X 2+C (g' 4)) :=
    ((variable_term 1 (by simp [grade])).add (low _ _)).add (shift _ _)
  have hz : Agree 1 0 (X 2+C (g 5)) (X 2+C (g' 5)) := by
    rw [hf]
    exact (variable_term 2 (by simp [grade])).add (scalar _)
  have he := ((h.pow (μ.val 0).val).mul (hy.pow (μ.val 1).val)).mul (hz.pow (μ.val 2).val)
  rw [mul_one (μ.val 1).val,mul_zero,add_zero] at he
  rw [SamplingScaling.source_entry_literal, SamplingScaling.source_entry_literal]
  exact he (monomialExponent ν)

end Agree

def inGrade (b : ℕ) (j : Fin 83) : ℕ :=
  ((inputIndex j).val 0).val*b + ((inputIndex j).val 1).val

def outGrade (b : ℕ) (m : Model) (i : Fin 83) : ℕ :=
  ((literalRows m i).2.val 0).val*b + ((literalRows m i).2.val 1).val

theorem input_grade (b : ℕ) : ∑ j, inGrade b j = 126*b+126 := by
  unfold inGrade
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show (∑ j, ((inputIndex j).val 0).val) = 126 from congrFun inputExponentSums 0,
    show (∑ j, ((inputIndex j).val 1).val) = 126 from congrFun inputExponentSums 1]

theorem output_grade (b : ℕ) (m : Model) :
    ∑ j, outGrade b m j = exponents m 0*b+exponents m 1 := by
  unfold outGrade
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [show (∑ j, ((literalRows m j).2.val 0).val) = _ from congrFun (rowExponentSums m) 0,
    show (∑ j, ((literalRows m j).2.val 1).val) = _ from congrFun (rowExponentSums m) 1]

theorem mixed_grade (h h' : Fin 4 → Fin 6 → ℝ) (ha : ∀ i, h i 0 = h' i 0)
    (hf : ∀ i, h i 5 = h' i 5) :
    (minorMatrix .Mf h).det = (minorMatrix .Mf h').det := by
  refine det_top _ _ (inGrade 1) (outGrade 1 .Mf) ?_ ?_
  · rw [input_grade,output_grade]; rfl
  intro i j
  let t := (literalRows .Mf i).1
  exact Agree.affine (h t) (h' t) (hf t) (Agree.firstM _ _ (ha t))
    (literalRows .Mf i).2 (inputEquiv j)

#print axioms grade_add
#print axioms Agree.add
#print axioms Agree.mul
#print axioms Agree.pow
#print axioms Agree.variable_term
#print axioms Agree.scalar
#print axioms Agree.shift
#print axioms Agree.low
#print axioms Agree.firstM
#print axioms Agree.affine
#print axioms input_grade
#print axioms output_grade
#print axioms mixed_grade
end PaperII.SRChart.XY
