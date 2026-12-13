import PaperILean.StrongAtlasMixedJet
import PaperILean.BinaryExternalJetTransport
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.GroupTheory.Perm.Sign

noncomputable section

namespace PaperI.StrongAtlas

open Filter Function
open scoped Topology
open StrongAtlasActualConstantColumn

private theorem finite_smooth_near {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : X → Y} {p : X} {b : ℕ}
    (hS : ContDiffAt ℝ b S p) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ b S q := by
  obtain ⟨U,hU,hp,hSU⟩ := hS.contDiffOn' (m := (b : WithTop ℕ∞)) le_rfl (by simp)
  have hSU' : ContDiffOn ℝ b S U := by
    simpa only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] using hSU
  exact (hU.eventually_mem hp).mono (fun q hq => hSU'.contDiffAt (hU.mem_nhds hq))

private theorem iteratedFDeriv_cons_of_tail_germ {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ} {x v : X} {b : ℕ}
    {m m' : Fin b → X} (hf : ContDiffAt ℝ ((b+1 : ℕ) : WithTop ℕ∞) f x)
    (heq : (fun q => iteratedFDeriv ℝ b f q m) =ᶠ[𝓝 x]
      (fun q => iteratedFDeriv ℝ b f q m')) :
    iteratedFDeriv ℝ (b+1) f x (Fin.cons v m) =
      iteratedFDeriv ℝ (b+1) f x (Fin.cons v m') := by
  have hT : DifferentiableAt ℝ (iteratedFDeriv ℝ b f) x :=
    (hf.iteratedFDeriv_right (by exact_mod_cast (show 1+b ≤ b+1 by omega))).differentiableAt le_rfl
  have h := congrArg (fun L : X →L[ℝ] ℝ => L v) heq.fderiv_eq
  simpa only [fderiv_continuousMultilinear_apply_const_apply hT,
    iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons] using h

private theorem iteratedFDeriv_swap_first {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} {x a b : X} {n : ℕ} (v : Fin n → X)
    (hf : ContDiffAt ℝ ((n+2 : ℕ) : WithTop ℕ∞) f x) :
    iteratedFDeriv ℝ (n+2) f x (Fin.cons a (Fin.cons b v)) =
      iteratedFDeriv ℝ (n+2) f x (Fin.cons b (Fin.cons a v)) := by
  rw [iteratedFDeriv_cons_eq_snoc f x a (n+1) (Fin.cons b v) hf, ← Fin.cons_snoc_eq_snoc_cons]
  apply iteratedFDeriv_cons_of_tail_germ hf
  filter_upwards [finite_smooth_near hf] with q hq
  exact (iteratedFDeriv_cons_eq_snoc f q a n v (hq.of_le (by
    exact_mod_cast Nat.le_succ (n+1)))).symm

private theorem iteratedFDeriv_adjacent {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (n : ℕ) (x : X) (v : Fin (n+1) → X) (i : Fin n)
    (hf : ContDiffAt ℝ ((n+1 : ℕ) : WithTop ℕ∞) f x) :
    iteratedFDeriv ℝ (n+1) f x (v ∘ Equiv.swap i.castSucc i.succ) =
      iteratedFDeriv ℝ (n+1) f x v := by
  classical
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have he : v ∘ Equiv.swap (0 : Fin (n+1)).castSucc (0 : Fin (n+1)).succ =
          Fin.cons (v 1) (Fin.cons (v 0) (Fin.tail (Fin.tail v))) := by
        funext k
        refine Fin.cases ?_ (fun r => ?_) k
        · simp [Fin.castSucc_zero, Fin.succ_zero_eq_one]
        · refine Fin.cases ?_ (fun s => ?_) r
          · simp [Fin.castSucc_zero, Fin.succ_zero_eq_one]
          · have h0 : s.succ.succ ≠ (0 : Fin (n+2)) := Fin.succ_ne_zero _
            have h1 : s.succ.succ ≠ (0 : Fin (n+1)).succ :=
              fun h => Fin.succ_ne_zero s (Fin.succ_injective _ h)
            simp only [Function.comp_apply, Fin.castSucc_zero,
              Equiv.swap_apply_of_ne_of_ne h0 h1, Fin.cons_succ, Fin.tail]
      rw [he]
      have he' : Fin.cons (v 0) (Fin.cons (v 1) (Fin.tail (Fin.tail v))) = v := by
        have ht : Fin.cons (v 1) (Fin.tail (Fin.tail v)) = Fin.tail v := by
          simpa only [Fin.tail,Fin.succ_zero_eq_one] using Fin.cons_self_tail (Fin.tail v)
        rw [ht,Fin.cons_self_tail]
      exact (iteratedFDeriv_swap_first (f := f) (x := x) (a := v 1) (b := v 0)
        (Fin.tail (Fin.tail v)) hf).trans (congrArg _ he')
    · have he : v ∘ Equiv.swap j.succ.castSucc j.succ.succ =
          Fin.cons (v 0) (Fin.tail v ∘ Equiv.swap j.castSucc j.succ) := by
        funext k
        refine Fin.cases ?_ (fun r => ?_) k
        · have h0 : (0 : Fin (n+2)) ≠ j.succ.castSucc := by
            intro h
            have hh := congrArg Fin.val h
            simp at hh
          simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 (Fin.succ_ne_zero _).symm]
        · change v (Equiv.swap (j.castSucc.succ) (j.succ.succ) r.succ) =
            v ((Equiv.swap j.castSucc j.succ r).succ)
          rw [Function.Injective.map_swap (Fin.succ_injective _)]
      conv_rhs => rw [← Fin.cons_self_tail v]
      rw [he]
      apply iteratedFDeriv_cons_of_tail_germ hf
      filter_upwards [finite_smooth_near hf] with q hq
      exact ih q (Fin.tail v) j (hq.of_le (by exact_mod_cast Nat.le_succ (n+1)))

/-- The finite-order actual scalar derivative tensor is permutation symmetric. -/
theorem iteratedFDeriv_finite_comp_perm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → ℝ) (n : ℕ) (x : X) (v : Fin n → X) (σ : Equiv.Perm (Fin n))
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f x) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  classical
  cases n with
  | zero =>
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n =>
    let S : Set (Equiv.Perm (Fin (n+1))) :=
      Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ)
    have hσ : σ ∈ Submonoid.closure S := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ n]
      trivial
    have step (ρ : Equiv.Perm (Fin (n+1))) (hρ : ρ ∈ Submonoid.closure S) :
        ∀ w : Fin (n+1) → X, iteratedFDeriv ℝ (n+1) f x (w ∘ ρ) =
          iteratedFDeriv ℝ (n+1) f x w := by
      induction hρ using Submonoid.closure_induction with
      | mem ρ hρ =>
        obtain ⟨i,rfl⟩ := hρ
        intro w
        exact iteratedFDeriv_adjacent f n x w i hf
      | one => intro w; rfl
      | mul ρ τ hρ hτ ihρ ihτ =>
        intro w
        change iteratedFDeriv ℝ (n+1) f x ((w ∘ ρ) ∘ τ) = _
        rw [ihτ,ihρ]
    exact step σ hσ v

end PaperI.StrongAtlas

namespace PaperI.StrongAtlas

open MvPolynomial Function
open StrongAtlasActualConstantColumn

private def truncatedTensorSeries (N : ℕ) (f : Tangent → ℝ) :
    FormalMultilinearSeries ℝ Tangent ℝ :=
  fun n => if n ≤ N then (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 else 0

private theorem truncatedTensorSeries_finite (N : ℕ) (f : Tangent → ℝ) :
    ∀ n, N+1 ≤ n → truncatedTensorSeries N f n = 0 := by
  intro n hn
  simp [truncatedTensorSeries,show ¬ n ≤ N by omega]

private theorem truncatedTensorSeries_derivative (N : ℕ) (f : Tangent → ℝ)
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0) (n : ℕ) (hn : n ≤ N) :
    iteratedFDeriv ℝ n (truncatedTensorSeries N f).sum 0 = iteratedFDeriv ℝ n f 0 := by
  ext v
  have hs := ((truncatedTensorSeries N f).hasFiniteFPowerSeriesOnBall_of_finite
    (truncatedTensorSeries_finite N f)).toHasFPowerSeriesOnBall
  have hfn : ContDiffAt ℝ (n : WithTop ℕ∞) f 0 := hf.of_le (by exact_mod_cast hn)
  rw [hs.iteratedFDeriv_eq_sum_of_completeSpace]
  have he (σ : Equiv.Perm (Fin n)) :
      truncatedTensorSeries N f n (fun i => v (σ i)) =
        (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n f 0 v := by
    rw [truncatedTensorSeries,if_pos hn,ContinuousMultilinearMap.smul_apply,smul_eq_mul]
    exact congrArg (_ * ·) (iteratedFDeriv_finite_comp_perm f n 0 v σ hfn)
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have hpos : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc,mul_inv_cancel₀ hpos,one_mul]

private def tangentBasis (a : Fin 2) : Tangent := Pi.single a 1

private theorem tangent_basis_expansion (x : Tangent) :
    (∑ a : Fin 2, x a • tangentBasis a) = x := by
  ext i
  simp [tangentBasis,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]

private theorem tangent_tensor_diagonal_expansion (n : ℕ) (T : Tangent[×n]→L[ℝ] ℝ)
    (x : Tangent) :
    T (fun _ => x) = ∑ a : Fin n → Fin 2, T (tangentBasis ∘ a) * ∏ j, x (a j) := by
  classical
  calc
    _ = T (fun _ => ∑ a : Fin 2, x a • tangentBasis a) := by rw [tangent_basis_expansion]
    _ = ∑ a : Fin n → Fin 2, T (fun i => x (a i) • tangentBasis (a i)) :=
      T.toMultilinearMap.map_sum (fun _ a => x a • tangentBasis a)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show T (fun i => x (a i) • tangentBasis (a i)) =
          T.toMultilinearMap (fun i => x (a i) • tangentBasis (a i)) from rfl,
        MultilinearMap.map_smul_univ,smul_eq_mul,mul_comm]
      rfl

/-- A polynomial representative constructed from the actual derivative tensors
through the prescribed finite order. -/
def tangentTaylorPolynomial (N : ℕ) (f : Tangent → ℝ) : MvPolynomial (Fin 2) ℝ := by
  classical
  exact ∑ n ∈ Finset.range (N+1), ∑ a : Fin n → Fin 2,
    C ((truncatedTensorSeries N f n) (tangentBasis ∘ a)) * ∏ j, X (a j)

private theorem eval_tangentTaylorPolynomial (N : ℕ) (f : Tangent → ℝ) :
    (fun x => eval x (tangentTaylorPolynomial N f)) = (truncatedTensorSeries N f).sum := by
  classical
  funext x
  rw [FormalMultilinearSeries.sum_of_finite _ (truncatedTensorSeries_finite N f)]
  simp only [tangentTaylorPolynomial,FormalMultilinearSeries.partialSum,
    map_sum,map_mul,eval_C,map_prod,eval_X]
  apply Finset.sum_congr rfl
  intro n _
  exact (tangent_tensor_diagonal_expansion n _ x).symm

theorem tangentTaylorPolynomial_derivative (N : ℕ) (f : Tangent → ℝ)
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0) (n : ℕ) (hn : n ≤ N) :
    iteratedFDeriv ℝ n (fun x => eval x (tangentTaylorPolynomial N f)) 0 =
      iteratedFDeriv ℝ n f 0 := by
  rw [eval_tangentTaylorPolynomial]
  exact truncatedTensorSeries_derivative N f hf n hn

theorem tangentTaylorPolynomial_value (N : ℕ) (f : Tangent → ℝ)
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0) :
    eval 0 (tangentTaylorPolynomial N f) = f 0 := by
  have h := tangentTaylorPolynomial_derivative N f hf 0 (Nat.zero_le N)
  have h' := congrArg (fun T : Tangent[×0]→L[ℝ] ℝ => T Fin.elim0) h
  simpa only [iteratedFDeriv_zero_apply] using h'

end PaperI.StrongAtlas
