import PaperILean.PaperIIVOutputBand
import PaperILean.PaperIIQuarticConnection
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import PaperILean.PolynomialLineTaylor

open Filter MvPolynomial
open scoped Topology BigOperators

noncomputable section
namespace PaperII.ExactSixth

open PaperII.VOutputBand
open PaperII.QuarticConnection (coeffAt graphLift)

abbrev Phase := MvPolynomial (Fin 3) ℝ
private abbrev Exponent := Fin 3 →₀ ℕ

private def exponent (i j k : ℕ) : Exponent :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

private theorem exponent_coords (i j k : ℕ) :
    (exponent i j k) 0 = i ∧ (exponent i j k) 1 = j ∧ (exponent i j k) 2 = k := by
  simp [exponent, Finsupp.add_apply, Finsupp.single_apply, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

@[simp] private theorem exponent_x (i j k : ℕ) : (exponent i j k) 0 = i :=
  (exponent_coords i j k).1

@[simp] private theorem exponent_y (i j k : ℕ) : (exponent i j k) 1 = j :=
  (exponent_coords i j k).2.1

@[simp] private theorem exponent_z (i j k : ℕ) : (exponent i j k) 2 = k :=
  (exponent_coords i j k).2.2

private theorem pivot_exponents_ne : exponent 1 0 3 ≠ exponent 2 0 0 := by
  intro h
  have hj := congrArg (fun a : Exponent => a 0) h
  simp at hj

private theorem exponent_of_coords {e : Exponent} {i j k : ℕ}
    (hi : e 0 = i) (hj : e 1 = j) (hk : e 2 = k) : e = exponent i j k := by
  obtain ⟨h0, h1, h2⟩ := exponent_coords i j k
  ext u
  fin_cases u
  · exact hi.trans h0.symm
  · exact hj.trans h1.symm
  · exact hk.trans h2.symm

private theorem coeff_exponent (J : Phase) (i j k : ℕ) :
    coeff (exponent i j k) J = coeffAt i j k J := rfl

private theorem z_degree {J : Phase} {e : Exponent} (he : e ∈ J.support) :
    e 2 ≤ J.totalDegree := by
  have hd := le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_three] at hd
  omega

private theorem x_only_lower_vanish (J : Phase)
    (h0 : coeffAt 1 0 0 J = 0) (h1 : coeffAt 1 0 1 J = 0)
    (h2 : coeffAt 1 0 2 J = 0) {e : Exponent}
    (he : e ∈ J.support) (hx : e 0 = 1) (hy : e 1 = 0) :
    3 ≤ e 2 := by
  have hne := mem_support_iff.mp he
  by_contra! hlt
  have hz : e 2 = 0 ∨ e 2 = 1 ∨ e 2 = 2 := by omega
  rcases hz with hz | hz | hz
  · exact hne ((congrArg (fun m => coeff m J) (exponent_of_coords hx hy hz)).trans h0)
  · exact hne ((congrArg (fun m => coeff m J) (exponent_of_coords hx hy hz)).trans h1)
  · exact hne ((congrArg (fun m => coeff m J) (exponent_of_coords hx hy hz)).trans h2)

private def pureZ (J : Phase) : Polynomial ℝ :=
  ∑ e ∈ J.support, if e 0 = 0 ∧ e 1 = 0 then Polynomial.monomial (e 2) (coeff e J) else 0

private def normalTail (J : Phase) (z : ℝ) : ℝ :=
  ∑ e ∈ J.support, if e 0 = 1 ∧ e 1 = 0 then coeff e J * z ^ (e 2 - 3) else 0

private def normalPivotTerm (J : Phase) (x z : ℝ) : ℝ :=
  ∑ e ∈ J.support, if 2 ≤ e 0 ∧ e 1 = 0 then
    coeff e J * (e 0 : ℝ) * x ^ (e 0 - 2) * z ^ e 2 else 0

private def valueBody (J : Phase) (h : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ e ∈ J.support, if e 0 = 1 ∧ e 1 = 0 then coeff e J * h z * z ^ (e 2 - 3) else
    if 2 ≤ e 0 ∧ e 1 = 0 then
      coeff e J * h z ^ e 0 * z ^ (3 * e 0 + e 2 - 6) else 0

private theorem normal_factor (J : Phase)
    (h0 : coeffAt 1 0 0 J = 0) (h1 : coeffAt 1 0 1 J = 0)
    (h2 : coeffAt 1 0 2 J = 0) (x z : ℝ) :
    eval ![x, 0, z] (pderiv (0 : Fin 3) J) =
      z ^ 3 * normalTail J z + x * normalPivotTerm J x z := by
  conv_lhs => rw [J.as_sum, map_sum, map_sum]
  unfold normalTail normalPivotTerm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [pderiv_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by intro; simp),
    Fin.prod_univ_three]
  simp only [Finsupp.sub_apply, Finsupp.single_eq_same, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, Finsupp.single_eq_of_ne, tsub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ]
  by_cases hy : e 1 = 0
  · simp only [hy, pow_zero, mul_one, and_true]
    rcases (show e 0 = 0 ∨ e 0 = 1 ∨ 2 ≤ e 0 by omega) with hx | hx | hx
    · simp [hx]
    · have hz := x_only_lower_vanish J h0 h1 h2 he hx hy
      have hpow : z ^ e 2 = z ^ 3 * z ^ (e 2 - 3) := by
        rw [← pow_add, Nat.add_sub_of_le hz]
      simp [hy, hx, hpow]
      ring
    · have hneq : e 0 ≠ 1 := by omega
      have hpow : x ^ (e 0 - 1) = x * x ^ (e 0 - 2) := by
        rw [← pow_succ']
        congr 1
        omega
      simp [hy, hneq, hx, hpow]
      ring
  · simp [hy, zero_pow hy]

private theorem value_factor (J : Phase)
    (h0 : coeffAt 1 0 0 J = 0) (h1 : coeffAt 1 0 1 J = 0)
    (h2 : coeffAt 1 0 2 J = 0) (h : ℝ → ℝ) (z : ℝ) :
    eval ![z ^ 3 * h z, 0, z] J = (pureZ J).eval z + z ^ 6 * valueBody J h z := by
  rw [eval_eq']
  unfold pureZ valueBody
  rw [Polynomial.eval_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ]
  by_cases hy : e 1 = 0
  · simp only [hy, pow_zero, mul_one, and_true]
    rcases (show e 0 = 0 ∨ e 0 = 1 ∨ 2 ≤ e 0 by omega) with hx | hx | hx
    · simp [hx]
    · have hz := x_only_lower_vanish J h0 h1 h2 he hx hy
      have hpow : z ^ e 2 = z ^ 3 * z ^ (e 2 - 3) := by
        rw [← pow_add, Nat.add_sub_of_le hz]
      simp [hy, hx, hpow]
      ring
    · have hne0 : e 0 ≠ 0 := by omega
      have hne1 : e 0 ≠ 1 := by omega
      simp only [hne0, hne1, if_false, if_pos hx, Polynomial.eval_zero, zero_add, mul_pow,
        ← pow_mul]
      have hz : (z ^ (3 * e 0) * z ^ e 2) =
          z ^ 6 * z ^ (3 * e 0 + e 2 - 6) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le (by omega)]
      calc
        coeff e J * (z ^ (3 * e 0) * h z ^ e 0 * z ^ e 2) =
            coeff e J * h z ^ e 0 * (z ^ (3 * e 0) * z ^ e 2) := by ring
        _ = z ^ 6 * (coeff e J * h z ^ e 0 * z ^ (3 * e 0 + e 2 - 6)) := by rw [hz]; ring
  · simp [hy, zero_pow hy]

private theorem sum_single_coeff (J : Phase) (e₀ : Exponent) (k : ℝ) :
    (∑ e ∈ J.support, if e = e₀ then coeff e J * k else 0) = coeff e₀ J * k := by
  classical
  by_cases he : e₀ ∈ J.support
  · rw [Finset.sum_eq_single_of_mem e₀ he]
    · simp
    · intro b hb hne
      simp [hne]
  · have h₀ := not_mem_support_iff.mp he
    rw [h₀, zero_mul]
    exact Finset.sum_eq_zero fun e hmem => if_neg (ne_of_mem_of_not_mem hmem he)

private theorem normalTail_zero (J : Phase)
    (h0 : coeffAt 1 0 0 J = 0) (h1 : coeffAt 1 0 1 J = 0)
    (h2 : coeffAt 1 0 2 J = 0) :
    normalTail J 0 = coeffAt 1 0 3 J := by
  classical
  unfold normalTail
  rw [← coeff_exponent, ← mul_one (coeff (exponent 1 0 3) J), ← sum_single_coeff]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : e 0 = 1 ∧ e 1 = 0
  · have hz := x_only_lower_vanish J h0 h1 h2 he h.1 h.2
    by_cases hz3 : e 2 = 3
    · simp [h, hz3, exponent_of_coords h.1 h.2 hz3]
    · have hne : e ≠ exponent 1 0 3 := fun eq =>
        hz3 ((congrArg (fun a : Exponent => a 2) eq).trans (exponent_coords 1 0 3).2.2)
      have hpos : e 2 - 3 ≠ 0 := by omega
      simp [h, hne, zero_pow hpos]
  · have hne : e ≠ exponent 1 0 3 := by
      rintro rfl
      exact h ⟨exponent_x 1 0 3, exponent_y 1 0 3⟩
    simp [h, hne]

private theorem normalPivotTerm_zero (J : Phase) :
    normalPivotTerm J 0 0 = 2 * coeffAt 2 0 0 J := by
  classical
  unfold normalPivotTerm
  rw [← coeff_exponent, mul_comm (2 : ℝ), ← sum_single_coeff]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : 2 ≤ e 0 ∧ e 1 = 0
  · by_cases hz : e 2 = 0
    · by_cases hx : e 0 = 2
      · simp [h, hx, hz, exponent_of_coords hx h.2 hz]
      · have hne : e ≠ exponent 2 0 0 := fun eq =>
          hx ((congrArg (fun a : Exponent => a 0) eq).trans (exponent_coords 2 0 0).1)
        have hpos : e 0 - 2 ≠ 0 := by omega
        simp [h, hne, zero_pow hpos, hz]
    · have hne : e ≠ exponent 2 0 0 := fun eq =>
        hz ((congrArg (fun a : Exponent => a 2) eq).trans (exponent_coords 2 0 0).2.2)
      simp [h, hne, zero_pow hz]
  · have hne : e ≠ exponent 2 0 0 := by
      rintro rfl
      have ⟨hx, hy, hz⟩ := exponent_coords 2 0 0
      exact h ⟨hx.ge, hy⟩
    simp [h, hne]

private theorem valueBody_zero (J : Phase)
    (h0 : coeffAt 1 0 0 J = 0) (h1 : coeffAt 1 0 1 J = 0)
    (h2 : coeffAt 1 0 2 J = 0) (h : ℝ → ℝ) :
    valueBody J h 0 = coeffAt 2 0 0 J * h 0 ^ 2 + coeffAt 1 0 3 J * h 0 := by
  classical
  unfold valueBody
  rw [← coeff_exponent, ← coeff_exponent, ← sum_single_coeff, ← sum_single_coeff,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hA : e 0 = 1 ∧ e 1 = 0
  · have hneq : e ≠ exponent 2 0 0 := fun eq => by
      have hx := (congrArg (fun a : Exponent => a 0) eq).trans (exponent_coords 2 0 0).1
      omega
    have hz := x_only_lower_vanish J h0 h1 h2 he hA.1 hA.2
    by_cases hz3 : e 2 = 3
    · simp [hA, hneq, hz3, exponent_of_coords hA.1 hA.2 hz3, pivot_exponents_ne]
    · have hne : e ≠ exponent 1 0 3 := fun eq =>
        hz3 ((congrArg (fun a : Exponent => a 2) eq).trans (exponent_coords 1 0 3).2.2)
      have hpos : e 2 - 3 ≠ 0 := by omega
      simp [hA, hne, hneq, zero_pow hpos]
  · have hneq : e ≠ exponent 1 0 3 := by
      rintro rfl
      exact hA ⟨(exponent_coords 1 0 3).1, (exponent_coords 1 0 3).2.1⟩
    by_cases hB : 2 ≤ e 0 ∧ e 1 = 0
    · by_cases hz : e 2 = 0 ∧ e 0 = 2
      · simp [hA, hB, hneq, hz.1, hz.2, exponent_of_coords hz.2 hB.2 hz.1, pivot_exponents_ne.symm]
      · have hne : e ≠ exponent 2 0 0 := by
          rintro rfl
          exact hz ⟨(exponent_coords 2 0 0).2.2, (exponent_coords 2 0 0).1⟩
        have hpos : 3 * e 0 + e 2 - 6 ≠ 0 := by omega
        have hx1 : e 0 ≠ 1 := by have := hB.1; omega
        simp [hA, hB, hne, hneq, hx1, zero_pow hpos]
    · have hne : e ≠ exponent 2 0 0 := by
        rintro rfl
        exact hB ⟨(exponent_coords 2 0 0).1.ge, (exponent_coords 2 0 0).2.1⟩
      simp [hA, hB, hne, hneq]

private theorem pureZ_sixth (J : Phase) (hJ : J.totalDegree ≤ 5) :
    iteratedDeriv 6 (fun z => (pureZ J).eval z) 0 = 0 := by
  let P := pureZ J
  have hp : P.natDegree ≤ 5 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro e he
    split
    · exact (Polynomial.natDegree_monomial_le _).trans ((z_degree he).trans hJ)
    · simp
  rw [PaperI.iteratedDeriv_polynomial_eval_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 6), mul_zero]

private theorem polynomial_smooth (P : Polynomial ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z => P.eval z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rw [show (fun y => P.eval y) = fun y => ∑ i ∈ P.support, P.coeff i * y ^ i by
    funext y
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]]
  exact ContDiffAt.sum fun i hi => contDiffAt_const.mul (contDiffAt_id.pow i)

private theorem smooth_deriv {f : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) : ContDiffAt ℝ n (deriv f) x := by
  simpa only [fderiv_deriv] using (hf.fderiv_right (by simp)).clm_apply
    (contDiffAt_const (c := (1 : ℝ)))

/-- Only the derivative which removes the full vanishing power can have a
nonzero value at zero. The remaining factor need only be locally smooth. -/
private theorem iteratedDeriv_pow_mul_at_zero {f : ℝ → ℝ} (n m : ℕ) (hm : n ≤ m)
    (hf : ContDiffAt ℝ n f 0) :
    iteratedDeriv n (fun z => z ^ m * f z) 0 =
      if n = m then (Nat.factorial n : ℝ) * f 0 else 0 := by
  induction n generalizing m f with
  | zero =>
    cases m <;> simp
  | succ n ih =>
    have hmn : n ≤ m - 1 := by omega
    have hmpos : m ≠ 0 := by omega
    have hn : n ≤ m := by omega
    have hf' : ContDiffAt ℝ n f 0 := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hfd : ContDiffAt ℝ n (deriv f) 0 := smooth_deriv hf
    have hsum : (deriv fun z => z ^ m * f z) =ᶠ[𝓝 (0 : ℝ)] fun z =>
        (m : ℝ) * (z ^ (m - 1) * f z) + z ^ m * deriv f z := by
      filter_upwards [hf.eventually (by simp)] with z hz
      rw [deriv_mul ((hasDerivAt_pow m z).differentiableAt)
        (hz.differentiableAt (by exact_mod_cast Nat.succ_pos n)), deriv_pow]
      ring
    rw [iteratedDeriv_succ', hsum.iteratedDeriv_eq n]
    have hp : ContDiffAt ℝ n (fun z : ℝ => z ^ (m - 1) * f z) 0 :=
      (contDiffAt_id.pow (m - 1)).mul hf'
    have hp' : ContDiffAt ℝ n (fun z : ℝ => z ^ m * deriv f z) 0 :=
      (contDiffAt_id.pow m).mul hfd
    change iteratedDeriv n ((fun z => (m : ℝ) * (z ^ (m - 1) * f z)) +
      (fun z => z ^ m * deriv f z)) 0 = _
    rw [iteratedDeriv_add (contDiffAt_const.mul hp) hp',
      iteratedDeriv_const_mul hp, ih (m - 1) hmn hf', ih m hn hfd]
    have hlt : n ≠ m := by omega
    by_cases hEq : n + 1 = m
    · have hm' : n = m - 1 := by omega
      rw [if_pos hm', if_neg hlt, if_pos hEq, add_zero, Nat.factorial_succ,
        Nat.cast_mul, ← hEq, Nat.cast_succ]
      ring
    · have hm' : n ≠ m - 1 := by omega
      simp [hEq, hlt, hm']

private def frozenLine (z : ℝ) : GraphPlane := (0, z)

private theorem frozenLine_smooth {n : WithTop ℕ∞} : ContDiff ℝ n frozenLine :=
  contDiff_const.prodMk contDiff_id

private def graphZIterate (n : ℕ) (c : GraphPlane → ℝ) : GraphPlane → ℝ :=
  (graphZ^[n]) c

private theorem graphZIterate_succ (n : ℕ) (c : GraphPlane → ℝ) :
    graphZIterate (n + 1) c = graphZIterate n (graphZ c) := Function.iterate_succ_apply _ _ _

private theorem graphZ_smooth {n : ℕ} {c : GraphPlane → ℝ} {x : GraphPlane}
    (h : ContDiffAt ℝ (n + 1 : ℕ) c x) : ContDiffAt ℝ n (graphZ c) x :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem iteratedDeriv_frozenLine {c : GraphPlane → ℝ} (n : ℕ)
    (hc : ContDiffAt ℝ n c (0 : GraphPlane)) :
    iteratedDeriv n (fun z => c (frozenLine z)) 0 = graphZIterate n c 0 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have hder : (deriv fun z => c (frozenLine z)) =ᶠ[𝓝 (0 : ℝ)]
        fun z => graphZ c (frozenLine z) := by
      have hf : ContinuousAt frozenLine (0 : ℝ) := (frozenLine_smooth (n := 0)).continuous.continuousAt
      have ht : Tendsto frozenLine (𝓝 (0 : ℝ)) (𝓝 (0 : GraphPlane)) := hf.tendsto
      filter_upwards [ht.eventually (hc.eventually (by simp))] with z hz
      have hl : HasFDerivAt frozenLine
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) z :=
        (hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z)
      have hz' := ((hz.differentiableAt (by exact_mod_cast Nat.succ_pos n)).hasFDerivAt.comp
        z hl).fderiv
      change fderiv ℝ (fun t => c (frozenLine t)) z = _ at hz'
      rw [← fderiv_deriv, hz']
      rfl
    rw [iteratedDeriv_succ', hder.iteratedDeriv_eq n, graphZIterate_succ]
    exact ih (graphZ_smooth hc)

private theorem tail_smooth (J : Phase) {n : WithTop ℕ∞} :
    ContDiff ℝ n (normalTail J) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  apply ContDiffAt.sum
  intro e he
  split
  · exact contDiffAt_const.mul (contDiffAt_id.pow _)
  · exact contDiffAt_const

private theorem pivot_smooth (J : Phase) {X : ℝ → ℝ} {n : WithTop ℕ∞}
    (hX : ContDiffAt ℝ n X 0) : ContDiffAt ℝ n (fun z => normalPivotTerm J (X z) z) 0 := by
  apply ContDiffAt.sum
  intro e he
  split
  · exact (contDiffAt_const.mul (hX.pow _)).mul (contDiffAt_id.pow _)
  · exact contDiffAt_const

private theorem body_smooth (J : Phase) {h : ℝ → ℝ} {n : WithTop ℕ∞}
    (hh : ContDiffAt ℝ n h 0) : ContDiffAt ℝ n (valueBody J h) 0 := by
  apply ContDiffAt.sum
  intro e he
  split
  · exact (contDiffAt_const.mul hh).mul (contDiffAt_id.pow _)
  · split
    · exact (contDiffAt_const.mul (hh.pow _)).mul (contDiffAt_id.pow _)
    · exact contDiffAt_const

/-- Paper II, II3092–3097. Both the critical value and the null rate use the
actual normalized sheet; the direction of differentiation in the value
is frozen at the base point, where the normalized null slope is zero. -/
theorem exact_sixth_critical_derivative (J : Phase) (hJ : J.totalDegree ≤ 5)
    (c d : GraphPlane → ℝ) (hc : ContDiffAt ℝ 6 c 0) (hc0 : c 0 = 0)
    (hcrit : ∀ᶠ w in 𝓝 (0 : GraphPlane), eval (graphLift c w) (pderiv 0 J) = 0)
    (hₓ : coeffAt 1 0 0 J = 0) (_hₓᵧ : coeffAt 1 1 0 J = 0)
    (hₓz : coeffAt 1 0 1 J = 0) (hₓzz : coeffAt 1 0 2 J = 0)
    (ha : coeffAt 2 0 0 J ≠ 0) (hd : DifferentiableAt ℝ d 0) (hd₀ : d 0 = 0)
    (hnull : (fun w =>
      graphZ (graphZ c) w + 2 * d w * graphZ (graphY c) w + d w ^ 2 * graphY (graphY c) w)
          =ᶠ[𝓝 (0 : GraphPlane)] 0) :
    iteratedDeriv 6 (fun z => eval (graphLift c (0, z)) J) 0 =
      -80 * coeffAt 2 0 0 J * (graphZ (graphY c) 0) ^ 2 * (nullRate d 0) ^ 2 := by
  let X := fun z => c (frozenLine z)
  let a := coeffAt 2 0 0 J
  let b := coeffAt 1 0 3 J
  let P := fun z => normalPivotTerm J (X z) z
  let h := fun z => -normalTail J z / P z
  have hX : ContDiffAt ℝ 6 X 0 := hc.comp 0 frozenLine_smooth.contDiffAt
  have hP : ContDiffAt ℝ 6 P 0 := pivot_smooth J hX
  have hP0 : P 0 = 2 * a := by
    change normalPivotTerm J (c 0) 0 = _
    rw [hc0, normalPivotTerm_zero]
  have hPn : P 0 ≠ 0 := by rw [hP0]; exact mul_ne_zero two_ne_zero ha
  have hh : ContDiffAt ℝ 6 h 0 := (tail_smooth J).contDiffAt.neg.div hP hPn
  have hh0 : h 0 = -b / (2 * a) := by
    dsimp [h]
    rw [hP0, normalTail_zero J hₓ hₓz hₓzz]
  have hloc : X =ᶠ[𝓝 (0 : ℝ)] fun z => z ^ 3 * h z := by
    have hf : ContinuousAt frozenLine (0 : ℝ) := (frozenLine_smooth (n := 0)).continuous.continuousAt
    have ht : Tendsto frozenLine (𝓝 (0 : ℝ)) (𝓝 (0 : GraphPlane)) := hf.tendsto
    filter_upwards [ht.eventually hcrit, hP.continuousAt.eventually_ne hPn] with z hz hp
    change eval ![X z, 0, z] (pderiv 0 J) = 0 at hz
    rw [normal_factor J hₓ hₓz hₓzz] at hz
    change X z = z ^ 3 * (-normalTail J z / P z)
    rw [← mul_div_assoc]
    apply (eq_div_iff hp).2
    change X z * P z = z ^ 3 * -normalTail J z
    linarith only [hz]
  have hc3 : ContDiffAt ℝ 3 c (0 : GraphPlane) := hc.of_le (by exact_mod_cast (show (3 : ℕ) ≤ 6 by decide))
  have hh3 : ContDiffAt ℝ 3 h 0 := hh.of_le (by exact_mod_cast (show (3 : ℕ) ≤ 6 by decide))
  have hthird := iteratedDeriv_frozenLine 3 hc3
  change iteratedDeriv 3 X 0 = graphZ (graphZ (graphZ c)) 0 at hthird
  have hrow := ordinary_graph_row hc3 hd hd₀ hnull
  rw [← hthird, hloc.iteratedDeriv_eq 3, iteratedDeriv_pow_mul_at_zero 3 3 le_rfl hh3] at hrow
  norm_num [Nat.factorial] at hrow
  have hvalue : (fun z => eval (graphLift c (0, z)) J) =ᶠ[𝓝 (0 : ℝ)] fun z =>
      (pureZ J).eval z + z ^ 6 * valueBody J h z := by
    filter_upwards [hloc] with z hz
    change eval ![X z, 0, z] J = _
    rw [hz, value_factor J hₓ hₓz hₓzz]
  rw [hvalue.iteratedDeriv_eq 6]
  change iteratedDeriv 6 ((fun z => (pureZ J).eval z) + (fun z => z ^ 6 * valueBody J h z)) 0 = _
  have hp6 : ContDiffAt ℝ 6 (fun z : ℝ => z ^ 6 * valueBody J h z) 0 :=
    (contDiffAt_id.pow 6).mul (body_smooth J hh)
  rw [iteratedDeriv_add (polynomial_smooth (pureZ J)).contDiffAt hp6, pureZ_sixth J hJ,
    iteratedDeriv_pow_mul_at_zero 6 6 le_rfl (body_smooth J hh), valueBody_zero J hₓ hₓz hₓzz]
  change 0 + ite (6 = 6) ((Nat.factorial 6 : ℝ) * (a * h 0 ^ 2 + b * h 0)) 0 = _
  norm_num [Nat.factorial]
  have hbh : b = -(2 * a) * h 0 := by
    rw [hh0]
    field_simp [ha]
  rw [hbh]
  have hhr : h 0 = -(graphZ (graphY c) 0 * nullRate d 0) / 3 := by linarith only [hrow]
  rw [hhr]
  dsimp [a]
  ring

end PaperII.ExactSixth
