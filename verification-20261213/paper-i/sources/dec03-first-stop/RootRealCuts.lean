import PaperILean.CylindricalFiniteGraphCover

open Set BigOperators
open MvPolynomial

namespace PaperI.RegularRootCut

noncomputable section

private def powPair {σ : Type} (u v : MvPolynomial σ ℝ) :
    ℕ → MvPolynomial σ ℝ × MvPolynomial σ ℝ
  | 0 => (1, 0)
  | n+1 =>
    let w := powPair u v n
    (w.1 * u - w.2 * v, w.1 * v + w.2 * u)

private theorem eval_powPair {σ : Type} (x : σ → ℝ) (u v : MvPolynomial σ ℝ) (n : ℕ) :
    Complex.mk (eval x (powPair u v n).1) (eval x (powPair u v n).2) =
      (Complex.mk (eval x u) (eval x v))^n := by
  induction n with
  | zero => simp [powPair]; rfl
  | succ n ih =>
    rw [pow_succ, ← ih]
    apply Complex.ext <;> simp [powPair, Complex.mul_re, Complex.mul_im]

/-- A real-coefficient polynomial specialized at a coefficient parameter, evaluated over ℂ. -/
def specialized {ρ : Type} {d : ℕ} (c : Fin d → MvPolynomial ρ ℝ) (p : ρ → ℝ) :
    Polynomial ℂ := ∑ i, Polynomial.monomial i.val (((eval p) (c i) : ℝ) : ℂ)

private theorem coeff_specialized {ρ : Type} {d : ℕ} (c : Fin d → MvPolynomial ρ ℝ)
    (p : ρ → ℝ) (i : Fin d) : (specialized c p).coeff i.val = (eval p (c i) : ℝ) := by
  classical
  simp [specialized, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_eq_val]

/-- The real coordinates of precisely the roots of the nonzero specialization.
Lean's multiset of roots of the zero polynomial is empty. -/
def realPartCuts {ρ : Type} {d : ℕ} (c : Fin d → MvPolynomial ρ ℝ) :
    Set (ρ ⊕ Fin 1 → ℝ) :=
  {x | ∃ z ∈ (specialized c (x ∘ Sum.inl)).roots, z.re = x (.inr 0)}

theorem realPartCuts_finite {ρ : Type} {d : ℕ} (c : Fin d → MvPolynomial ρ ℝ)
    (p : ρ → ℝ) : (projectionFiber (realPartCuts c) p).Finite := by
  classical
  let Z := (specialized c p).roots.toFinset
  apply (Z.finite_toSet.image (fun z : ℂ => fun _ : Fin 1 => z.re)).subset
  rintro t ⟨z, hz, hzt⟩
  refine ⟨z, ?_, ?_⟩
  · simpa [Z, Function.comp_def] using hz
  · funext j
    have hj : j = 0 := Subsingleton.elim _ _
    simpa [hj] using hzt

theorem realPartCuts_sign {ρ : Type} [Fintype ρ] {d : ℕ}
    (hQE : PublishedRealSemialgebraicity) (c : Fin d → MvPolynomial ρ ℝ) :
    HasPolynomialSignDescription (realPartCuts c) := by
  classical
  let τ := (ρ ⊕ Fin 1) ⊕ Fin 1
  let u : MvPolynomial τ ℝ := X (Sum.inl (Sum.inr 0))
  let v : MvPolynomial τ ℝ := X (Sum.inr 0)
  let a (i : Fin d) : MvPolynomial τ ℝ := rename (Sum.inl ∘ Sum.inl) (c i)
  let Re : MvPolynomial τ ℝ := ∑ i, a i * (powPair u v i.val).1
  let Im : MvPolynomial τ ℝ := ∑ i, a i * (powPair u v i.val).2
  let N : MvPolynomial τ ℝ := ∑ i, (a i)^2
  let S : Set (τ → ℝ) := {x | eval x N ≠ 0} ∩ ({x | eval x Re = 0} ∩ {x | eval x Im = 0})
  have hS : HasPolynomialSignDescription S :=
    (show HasPolynomialSignDescription {x | eval x N ≠ 0} from
      ⟨_, polynomialSignDetermined_compl (polynomialSignDetermined_zero N)⟩).inter
      ((show HasPolynomialSignDescription {x | eval x Re = 0} from ⟨_, polynomialSignDetermined_zero Re⟩).inter
        ⟨_, polynomialSignDetermined_zero Im⟩)
  have calc_eval (x : τ → ℝ) :
      Complex.mk (eval x Re) (eval x Im) =
        (specialized c (x ∘ Sum.inl ∘ Sum.inl)).eval (Complex.mk (x (.inl (.inr 0))) (x (.inr 0))) := by
    let z := Complex.mk (x (.inl (.inr 0))) (x (.inr 0))
    have e (i : Fin d) := eval_powPair x u v i.val
    have e' (i : Fin d) : Complex.mk (eval x (powPair u v i.val).1) (eval x (powPair u v i.val).2) = z^i.val := by simpa [u,v,z] using e i
    apply Complex.ext <;>
      simp only [Re, Im, specialized, map_sum, map_mul, Polynomial.eval_finset_sum,
        Polynomial.eval_monomial, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, a, eval_rename] <;>
      apply Finset.sum_congr rfl <;> intro i hi
    · rw [show (Complex.mk (x (.inl (.inr 0))) (x (.inr 0)))^i.val = _ from (e' i).symm]
      rw [MvPolynomial.eval_rename]
    · rw [show (Complex.mk (x (.inl (.inr 0))) (x (.inr 0)))^i.val = _ from (e' i).symm]
      rw [MvPolynomial.eval_rename]
  have calc_nz (x : τ → ℝ) :
      eval x N ≠ 0 ↔ specialized c (x ∘ Sum.inl ∘ Sum.inl) ≠ 0 := by
    apply not_congr
    rw [show eval x N = ∑ i, (eval (x ∘ Sum.inl ∘ Sum.inl) (c i))^2 by
      simp only [N, a, map_pow, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [MvPolynomial.eval_rename]]
    constructor
    · intro h
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun (i : Fin d) _ => sq_nonneg ((eval (x ∘ Sum.inl ∘ Sum.inl)) (c i)))).mp h
      simp [specialized, fun i => (sq_eq_zero_iff.mp (he i (Finset.mem_univ i)))]
    · intro h
      apply Finset.sum_eq_zero
      intro i _
      have hh := coeff_specialized c (x ∘ Sum.inl ∘ Sum.inl) i
      rw [h] at hh
      apply sq_eq_zero_iff.mpr
      simpa using congrArg Complex.re hh.symm
  have eqS : realPartCuts c = {y | ∃ w, Sum.elim y w ∈ S} := by
    ext y
    constructor
    · rintro ⟨z, hz, hr⟩
      let x : τ → ℝ := Sum.elim y (fun _ => z.im)
      refine ⟨fun _ => z.im, (calc_nz x).mpr (Polynomial.ne_zero_of_mem_roots hz), ?_⟩
      have h := calc_eval x
      have he : (specialized c (y ∘ Sum.inl)).eval z = 0 := Polynomial.isRoot_of_mem_roots hz
      have hz' : Complex.mk (x (.inl (.inr 0))) (x (.inr 0)) = z := Complex.ext hr.symm rfl
      rw [hz'] at h
      have hh : Complex.mk (eval x Re) (eval x Im) = 0 := h.trans he
      exact ⟨congrArg Complex.re hh, congrArg Complex.im hh⟩
    · rintro ⟨w, hn, hRe, hIm⟩
      let x : τ → ℝ := Sum.elim y w
      let z := Complex.mk (y (.inr 0)) (w 0)
      refine ⟨z, (Polynomial.mem_roots ((calc_nz x).mp hn)).mpr ?_, rfl⟩
      have h := calc_eval x
      change (specialized c (x ∘ Sum.inl ∘ Sum.inl)).eval (Complex.mk (x (.inl (.inr 0))) (x (.inr 0))) = 0
      rw [← h]
      exact Complex.ext hRe hIm
  rw [eqS]
  exact published_real_projection_has_sign_description hQE (hasPolynomialSignDescription_definable hS)

#print axioms realPartCuts_sign
#print axioms realPartCuts_finite

end
end PaperI.RegularRootCut
