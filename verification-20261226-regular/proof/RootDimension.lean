import QPoly
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic.FieldSimp

/-! Coarse isolated-root bound for the use in II520. This proves the perturbed
finite-system step independently of the sharp external Bézout estimate. -/
noncomputable section
namespace PaperII.Chart.Reduction
open MvPolynomial
abbrev Poly := MvPolynomial (Fin 6) ℝ
abbrev Exponent := Fin 6 →₀ ℕ
abbrev Digit := Fin 6 → Fin 9
def powers (d : Digit) : Exponent := Finsupp.equivFunOnFinite.symm fun i => (d i).val
def wt (e : Exponent) := e.sum fun _ n => n
variable {ι : Type}
def values (q : ι → Arg) (p : Poly) : ι → ℝ := fun j => eval (q j) p
def basisValues (q : ι → Arg) (d : Digit) := values q (monomial (powers d) 1)
def space (q : ι → Arg) := Submodule.span ℝ (Set.range (basisValues q))

theorem small {e : Exponent} (h : ∀ i, e i < 9) (q : ι → Arg) (c : ℝ) :
    values q (monomial e c) ∈ space q := by
  let d : Digit := fun i => ⟨e i,h i⟩
  have he : powers d = e := by ext i; rfl
  have hv : values q (monomial e c) = c • basisValues q d := by
    funext j
    simp only [values,basisValues,he,Pi.smul_apply,smul_eq_mul]
    rw [← mul_one c, ← C_mul_monomial, map_mul, eval_C, mul_one]
  rw [hv]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨d,rfl⟩)

theorem expand (q : ι → Arg) (p : Poly)
    (h : ∀ e, wt e ≤ p.totalDegree → ∀ c, values q (monomial e c) ∈ space q) :
    values q p ∈ space q := by
  have he : values q p = ∑ e ∈ p.support, values q (monomial e (coeff e p)) := by
    funext j
    simp only [values,Finset.sum_apply,← map_sum,support_sum_monomial_coeff]
  rw [he]
  exact Submodule.sum_mem _ fun e h' => h e (le_totalDegree h') _

theorem reduce_all (q : ι → Arg) (p : Fin 6 → Poly) (hp : ∀ i, (p i).totalDegree ≤ 8)
    {t : ℝ} (ht : t ≠ 0) (hq : ∀ j i, eval (q j) (p i) + t * (q j i)^9 = 0)
    (f : Poly) : values q f ∈ space q := by
  suffices aux : ∀ n : ℕ, ∀ e : Exponent, wt e = n → ∀ c, values q (monomial e c) ∈ space q from
    expand q f (fun e _ => aux (wt e) e rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro e en c
    by_cases h : ∀ i, e i < 9
    · exact small h q c
    push_neg at h
    obtain ⟨i,hi⟩ := h
    let a : Exponent := e - Finsupp.single i 9
    have he : a + Finsupp.single i 9 = e := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have ha : wt a + 9 = n := by
      rw [← en,← he]
      unfold wt
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),Finsupp.sum_single_index (by rfl)]
    let u : Poly := monomial a c * (C (-t⁻¹) * p i)
    have hu : u.totalDegree < n := by
      have b : (monomial a c : Poly).totalDegree ≤ wt a := totalDegree_monomial_le a c
      have l := (totalDegree_mul (monomial a c) (C (-t⁻¹) * p i)).trans
        (Nat.add_le_add b ((totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_C (-t⁻¹)).le (hp i))))
      exact l.trans_lt (by omega)
    have eq : values q (monomial e c) = values q u := by
      have split : (monomial e c : Poly) = monomial a c * X i ^ 9 := by
        rw [X_pow_eq_monomial,monomial_mul,he,mul_one]
      funext j
      simp only [split,values,u,map_mul,map_pow,eval_X,eval_C]
      have hh : eval (q j) (p i) = -(t * (q j i)^9) := eq_neg_of_add_eq_zero_left (hq j i)
      rw [hh,neg_mul_neg,inv_mul_cancel_left₀ ht]
    rw [eq]
    exact expand q u (fun b hb => ih (wt b) (hb.trans_lt hu) b rfl)

variable [Fintype ι]

/-- Polynomial interpolation on any finite set of pairwise distinct points. -/
theorem interpolation (q : ι → Arg) (gi : Function.Injective q) (z : ι → ℝ) :
    ∃ p : Poly, values q p = z := by
  classical
  have sep (a b : ι) : ∃ p : Poly, eval (q a) p = 1 ∧ (a ≠ b → eval (q b) p = 0) := by
    by_cases h : a = b
    · exact ⟨1,by simp,fun ne => (ne h).elim⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (gi.ne h)
    refine ⟨((X k : Poly) - (C (q b k) : Poly)) * (C ((q a k - q b k)⁻¹) : Poly),?_,?_⟩
    · simp [sub_ne_zero.mpr hk]
    · simp
  choose p pe pa using sep
  refine ⟨∑ i, C (z i) * ∏ j, p i j, ?_⟩
  funext i
  simp only [values,map_sum,map_mul,eval_C,map_prod]
  rw [Finset.sum_eq_single i]
  · simp [pe]
  · intro j _ h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (pa j i h),mul_zero]
  · simp

theorem perturbed_card (q : ι → Arg) (gi : Function.Injective q)
    (p : Fin 6 → Poly) (hp : ∀ i, (p i).totalDegree ≤ 8) {t : ℝ} (ht : t ≠ 0)
    (hq : ∀ j i, eval (q j) (p i) + t * (q j i)^9 = 0) :
    Fintype.card ι ≤ 9^6 := by
  have eq : space q = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨f,rfl⟩ := interpolation q gi z
    exact reduce_all q p hp ht hq f
  have h : Module.finrank ℝ (ι → ℝ) ≤ Fintype.card Digit := finrank_le_of_span_eq_top eq
  simpa [Module.finrank_pi,Digit,Fintype.card_fun] using h

#print axioms perturbed_card
