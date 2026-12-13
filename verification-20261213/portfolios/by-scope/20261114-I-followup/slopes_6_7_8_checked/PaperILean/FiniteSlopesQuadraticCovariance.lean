import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.List.Nodup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The literal Taylor coefficient in S1446, before fixing the normalized
quadratic. Clearing the two diagonal rescalings uses natural exponents only. -/

namespace PaperI.FiniteSlopes.Quadratic

open scoped BigOperators Polynomial

def powerCandidates (row col : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (col.1 + 1)).flatMap fun α =>
    (List.range (col.1 + 1)).map fun β => (α, β, col.1 - row.1 - α - β)

def matchesPowers (row col p : ℕ × ℕ × ℕ) : Bool :=
  (p.1 + p.2.1 + p.2.2 + row.1 == col.1) &&
  (2 * p.1 + p.2.1 + col.2.1 == row.2.1) &&
  (p.2.1 + 2 * p.2.2 + col.2.2 == row.2.2)

def matchingPowers (row col : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  (powerCandidates row col).filter (matchesPowers row col)

def connectedPowers (row col : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (matchingPowers row col).toFinset

theorem mem_connectedPowers {row col p : ℕ × ℕ × ℕ} :
    p ∈ connectedPowers row col ↔
      p.1 + p.2.1 + p.2.2 + row.1 = col.1 ∧
      2 * p.1 + p.2.1 + col.2.1 = row.2.1 ∧
      p.2.1 + 2 * p.2.2 + col.2.2 = row.2.2 := by
  rcases p with ⟨α, β, γ⟩
  simp only [connectedPowers, matchingPowers, List.mem_toFinset, List.mem_filter, matchesPowers,
    Bool.and_eq_true, beq_iff_eq, and_assoc]
  constructor
  · exact fun h => h.2
  · rintro ⟨h, h₁, h₂⟩
    refine ⟨?_, h, h₁, h₂⟩
    change α + β + γ + row.1 = col.1 at h
    have hα : α < col.1 + 1 := by omega
    have hβ : β < col.1 + 1 := by omega
    have hγ : col.1 - row.1 - α - β = γ := by omega
    apply List.mem_flatMap.mpr
    exact ⟨α, List.mem_range.mpr hα, List.mem_map.mpr ⟨β, List.mem_range.mpr hβ, by rw [hγ]⟩⟩

theorem matchingPowers_nodup (row col : ℕ × ℕ × ℕ) : (matchingPowers row col).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  constructor
  · intro α _
    apply List.Nodup.map _ List.nodup_range
    intro x y h
    exact congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h
  · apply List.nodup_range.pairwise_of_forall_ne
    intro α _ β _ hne
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hq
    exact hne (congrArg Prod.fst hv).symm

def entryFactor (col p : ℕ × ℕ × ℕ) : ℕ :=
  Nat.factorial col.1 / (Nat.factorial p.1 * Nat.factorial p.2.1 * Nat.factorial p.2.2)

noncomputable def univariateEntry (row col : ℕ × ℕ × ℕ) : ℤ[X] :=
  ∑ p ∈ connectedPowers row col, Polynomial.monomial p.1 (entryFactor col p : ℤ)

theorem univariateEntry_eq_list_sum (row col : ℕ × ℕ × ℕ) :
    univariateEntry row col =
      ((matchingPowers row col).map fun p => Polynomial.monomial p.1 (entryFactor col p : ℤ)).sum := by
  unfold univariateEntry connectedPowers
  generalize h : matchingPowers row col = ps
  have hps : ps.Nodup := h ▸ matchingPowers_nodup row col
  clear h
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hps
    simp [List.toFinset_cons, hp, Finset.sum_insert, ih hps]

noncomputable def entry (row col : ℕ × ℕ × ℕ) (A B C : ℝ) : ℝ :=
  ∑ p ∈ connectedPowers row col, (entryFactor col p : ℝ) * A ^ p.1 * B ^ p.2.1 * C ^ p.2.2

theorem univariateEntry_eval (row col : ℕ × ℕ × ℕ) (A : ℝ) :
    Polynomial.eval₂ (Int.castRingHom ℝ) A (univariateEntry row col) = entry row col A 1 1 := by
  simp [univariateEntry, entry, Polynomial.eval₂_finset_sum, Polynomial.eval₂_monomial]

theorem entry_diagonal_scaling (row col : ℕ × ℕ × ℕ) (Q u C : ℝ) :
    C ^ row.1 * u ^ col.2.1 * entry row col (Q * C * u ^ 2) (C * u) C =
      u ^ row.2.1 * C ^ col.1 * entry row col Q 1 1 := by
  unfold entry
  simp only [one_pow, mul_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hC, hu, _⟩ := mem_connectedPowers.mp hp
  rw [← hC, ← hu]
  simp only [mul_pow, pow_add, pow_mul]
  ring

noncomputable def normalMatrix {n : ℕ} (rows cols : Fin n → ℕ × ℕ × ℕ) (A B C : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun k l => entry (rows k) (cols l) A B C

private theorem det_diagonal_scaling {n : ℕ} (rows cols : Fin n → ℕ × ℕ × ℕ)
    (Q u C : ℝ) :
    ((C ^ (∑ k, (rows k).1)) * (u ^ (∑ l, (cols l).2.1))) *
      (normalMatrix rows cols (Q * C * u ^ 2) (C * u) C).det =
    ((u ^ (∑ k, (rows k).2.1)) * (C ^ (∑ l, (cols l).1))) *
      (normalMatrix rows cols Q 1 1).det := by
  let A := normalMatrix rows cols (Q * C * u ^ 2) (C * u) C
  let A' := normalMatrix rows cols Q 1 1
  let l k := C ^ (rows k).1
  let r k := u ^ (cols k).2.1
  let l' k := u ^ (rows k).2.1
  let r' k := C ^ (cols k).1
  have hm : Matrix.diagonal l * A * Matrix.diagonal r = Matrix.diagonal l' * A' * Matrix.diagonal r' := by
    ext k j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, A, A', normalMatrix, l, r, l', r']
    simpa only [mul_right_comm] using entry_diagonal_scaling (rows k) (cols j) Q u C
  have hd := congrArg Matrix.det hm
  simp only [Matrix.det_mul, Matrix.det_diagonal, l, r, l', r', Finset.prod_pow_eq_pow_sum] at hd
  simpa only [mul_right_comm] using hd

theorem det_at_nonzero_mixed_last {n t : ℕ} (rows cols : Fin n → ℕ × ℕ × ℕ)
    (hn : (∑ l, (cols l).1) = (∑ k, (rows k).1) + t)
    (hy : (∑ k, (rows k).2.1) = (∑ l, (cols l).2.1) + t)
    (A B C : ℝ) (hB : B ≠ 0) (hC : C ≠ 0) :
    (normalMatrix rows cols A B C).det = B ^ t * (normalMatrix rows cols (A*C/B^2) 1 1).det := by
  let u := B/C
  let Q := A*C/B^2
  have hu : u ≠ 0 := div_ne_zero hB hC
  have huB : C * u = B := by dsimp [u]; field_simp
  have hQ : Q * C * u^2 = A := by dsimp [Q,u]; field_simp; ring
  have h := det_diagonal_scaling rows cols Q u C
  rw [hQ, huB, hn, hy, pow_add, pow_add] at h
  have key :
      C ^ (∑ k, (rows k).1) * u ^ (∑ l, (cols l).2.1) * (normalMatrix rows cols A B C).det =
      C ^ (∑ k, (rows k).1) * u ^ (∑ l, (cols l).2.1) *
        ((C * u)^t * (normalMatrix rows cols Q 1 1).det) := by
    rw [h, mul_pow]
    ring
  have hnz : C ^ (∑ k, (rows k).1) * u ^ (∑ l, (cols l).2.1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hC) (pow_ne_zero _ hu)
  simpa only [huB] using mul_left_cancel₀ hnz key

theorem det_at_nonzero_mixed {n t : ℕ} (rows cols : Fin n → ℕ × ℕ × ℕ)
    (hn : (∑ l, (cols l).1) = (∑ k, (rows k).1) + t)
    (hy : (∑ k, (rows k).2.1) = (∑ l, (cols l).2.1) + t)
    (A B C : ℝ) (hB : B ≠ 0) :
    (normalMatrix rows cols A B C).det = B ^ t * (normalMatrix rows cols (A*C/B^2) 1 1).det := by
  have hc₁ : Continuous fun c : ℝ => (normalMatrix rows cols A B c).det := by
    apply Continuous.matrix_det
    apply continuous_pi fun i => continuous_pi fun j => ?_
    unfold normalMatrix entry
    fun_prop
  have hc₂ : Continuous fun c : ℝ => B ^ t * (normalMatrix rows cols (A*c/B^2) 1 1).det := by
    apply continuous_const.mul
    apply Continuous.matrix_det
    apply continuous_pi fun i => continuous_pi fun j => ?_
    unfold normalMatrix entry
    fun_prop
  have hdense : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
  exact congrFun (Continuous.ext_on hdense hc₁ hc₂
    (fun c hc => det_at_nonzero_mixed_last rows cols hn hy A B c hB (by simpa using hc))) C

end PaperI.FiniteSlopes.Quadratic
