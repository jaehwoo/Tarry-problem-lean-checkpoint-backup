import PaperILean.StrongAtlasFiniteTaylor
import PaperILean.StrongAtlasActualJets
import Mathlib.Algebra.MvPolynomial.Monad

noncomputable section

namespace PaperI.StrongAtlas

open MvPolynomial
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open BinaryExternalJetTransport (jetCoeff jetCoeff_polynomial
  taylorComp_congr_to_order iteratedFDeriv_comp_of_contDiffAt)

private theorem rowExponent_apply (i j : ℕ) :
    rowExponent i j 0 = i ∧ rowExponent i j 1 = j := by
  simp [rowExponent,QuadraticGridRestriction.rowExponent]

private theorem spatialSlots_rev (i j : ℕ) (k : Fin (i+j)) :
    spatialSlots i j (Fin.rev k) =
      Pi.single (if (k : ℕ) < j then (1 : Fin 2) else 0) (1 : ℝ) := by
  have hk := k.isLt
  have hv : (k.rev : ℕ) = i+j-((k : ℕ)+1) := rfl
  have hiff : (k.rev : ℕ) < i ↔ ¬ (k : ℕ) < j := by
    rw [hv]
    omega
  by_cases h : (k : ℕ) < j
  · have hf : ¬ (k.rev : ℕ) < i := by
      intro h'
      exact (hiff.mp h') h
    simp only [spatialSlots,if_neg hf,if_pos h]
  · simp only [spatialSlots,if_pos (hiff.mpr h),if_neg h]

private theorem iteratedFDeriv_cast_slots (f : Tangent → ℝ) {m n : ℕ}
    (h : m = n) (v : Fin n → Tangent) :
    iteratedFDeriv ℝ m f 0 (v ∘ Fin.cast h) = iteratedFDeriv ℝ n f 0 v := by
  subst n
  rfl

theorem spatialTaylorCoeff_eval (i j : ℕ) (P : BiPoly) :
    spatialTaylorCoeff i j (fun x => eval x P) = coeff (rowExponent i j) P := by
  let e := rowExponent i j
  let f : Tangent → ℝ := fun x => eval x P
  have hq := jetCoeff_polynomial e P
  have hval : e 0 = i ∧ e 1 = j := rowExponent_apply i j
  have hlength : (BinaryExternalJetTransport.coordinateDerivativeOrder e).length = i+j := by
    simp [BinaryExternalJetTransport.coordinateDerivativeOrder,hval.1,hval.2,Nat.add_comm]
  have hdirs : (fun k : Fin (BinaryExternalJetTransport.coordinateDerivativeOrder e).length =>
        Pi.single ((BinaryExternalJetTransport.coordinateDerivativeOrder e).get k) (1 : ℝ)) =
      spatialSlots i j ∘ Fin.revPerm ∘ Fin.cast hlength := by
    funext k
    simp only [Function.comp_apply, Fin.revPerm_apply, spatialSlots_rev,Fin.coe_cast]
    apply congrArg (fun a : Fin 2 => Pi.single a (1 : ℝ))
    change (BinaryExternalJetTransport.coordinateDerivativeOrder e)[(k : ℕ)] =
      if (k : ℕ) < j then (1 : Fin 2) else 0
    by_cases hk : (k : ℕ) < j
    · have hk' : (k : ℕ) < (List.replicate (e 1) (1 : Fin 2)).length := by
        simpa [hval.2] using hk
      simp only [BinaryExternalJetTransport.coordinateDerivativeOrder, List.getElem_append_left hk', List.getElem_replicate,
        if_pos hk]
    · have hk' : (List.replicate (e 1) (1 : Fin 2)).length ≤ (k : ℕ) := by
        simpa [hval.2] using Nat.le_of_not_gt hk
      simp only [BinaryExternalJetTransport.coordinateDerivativeOrder, List.getElem_append_right hk', List.getElem_replicate,
        if_neg hk]
  have hfun : ContDiffAt ℝ ((i+j : ℕ) : WithTop ℕ∞) f 0 :=
    (BinaryExternalJetTransport.contDiff_evalPolynomial P _).contDiffAt
  have hswap := iteratedFDeriv_finite_comp_perm f (i+j) 0 (spatialSlots i j) Fin.revPerm hfun
  rw [jetCoeff,hdirs] at hq
  have hcast := iteratedFDeriv_cast_slots f hlength (spatialSlots i j ∘ Fin.revPerm)
  change iteratedFDeriv ℝ (BinaryExternalJetTransport.coordinateDerivativeOrder e).length f 0
      ((spatialSlots i j ∘ Fin.revPerm) ∘ Fin.cast hlength) /
      (((e 1).factorial : ℝ) * ((e 0).factorial : ℝ)) = coeff e P at hq
  rw [hcast,hswap,hval.1,hval.2] at hq
  simpa only [spatialTaylorCoeff,div_eq_mul_inv,mul_comm] using hq

theorem coeff_tangentTaylorPolynomial (N : ℕ) (f : Tangent → ℝ)
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0) (i j : ℕ) (hn : i+j ≤ N) :
    coeff (rowExponent i j) (tangentTaylorPolynomial N f) = spatialTaylorCoeff i j f := by
  rw [← spatialTaylorCoeff_eval,spatialTaylorCoeff,spatialTaylorCoeff,
    tangentTaylorPolynomial_derivative N f hf _ hn]

variable {σ : Type} [Fintype σ]

private theorem polynomial_eval_contDiff (P : MvPolynomial σ ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : σ → ℝ => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const : ContDiff ℝ n (fun _ : σ → ℝ => a))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P j hP => simpa only [map_mul,eval_X] using hP.mul (contDiff_apply ℝ ℝ j)

omit [Fintype σ] in
private theorem eval_substituted_polynomial (p : MvPolynomial σ ℝ) (Q : σ → BiPoly)
    (x : Tangent) :
    eval x (aeval Q p) = eval (fun i => eval x (Q i)) p := by
  rw [MvPolynomial.map_aeval]
  have h : (eval x).comp (algebraMap ℝ BiPoly) = RingHom.id ℝ := by
    ext a
    exact eval_C a
  rw [h]
  rfl

private theorem coordinate_tensor {N n : ℕ} (q : Tangent → σ → ℝ)
    (hq : ContDiffAt ℝ (N : WithTop ℕ∞) q 0) (hn : n ≤ N) (a : σ) (v : Fin n → Tangent) :
    iteratedFDeriv ℝ n (fun x => q x a) 0 v = iteratedFDeriv ℝ n q 0 v a := by
  let L : (σ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
  have h := L.iteratedFDeriv_comp_left hq (i := n) (by exact_mod_cast hn)
  exact congrArg (fun T : Tangent[×n]→L[ℝ] ℝ => T v) h

/-- Evaluation of finite coordinate polynomials has exactly the retained
Taylor coefficients of its actual smooth germ. -/
theorem jet_representative_pi (N : ℕ) (q : Tangent → σ → ℝ)
    (hq : ContDiffAt ℝ (N : WithTop ℕ∞) q 0) :
    let Q := fun a => tangentTaylorPolynomial N (fun x => q x a)
    let v := fun x a => eval x (Q a)
    v 0 = q 0 ∧ ContDiff ℝ (⊤ : WithTop ℕ∞) v ∧
      ∀ n ≤ N, iteratedFDeriv ℝ n v 0 = iteratedFDeriv ℝ n q 0 := by
  dsimp only
  let v : Tangent → σ → ℝ := fun x a => eval x (tangentTaylorPolynomial N (fun x => q x a))
  have hv : ContDiff ℝ (⊤ : WithTop ℕ∞) v :=
    contDiff_pi.mpr fun a => BinaryExternalJetTransport.contDiff_evalPolynomial _ _
  refine ⟨?_,hv,?_⟩
  · funext a
    exact tangentTaylorPolynomial_value N _ ((contDiffAt_pi.mp hq) a)
  · intro n hn
    ext u a
    change iteratedFDeriv ℝ n v 0 u a = _
    rw [← coordinate_tensor v (hv.of_le (show (N : WithTop ℕ∞) ≤ ⊤ from le_top)).contDiffAt hn,
      ← coordinate_tensor q hq hn]
    exact congrArg (fun T : Tangent[×n]→L[ℝ] ℝ => T u)
      (tangentTaylorPolynomial_derivative N _ ((contDiffAt_pi.mp hq) a) n hn)

theorem jet_comp_of_representatives {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q v : Tangent → X} {P : X → Y}
    {N n : ℕ} (hn : n ≤ N) (hq : ContDiffAt ℝ (N : WithTop ℕ∞) q 0)
    (hv : ContDiffAt ℝ (N : WithTop ℕ∞) v 0)
    (hP : ContDiffAt ℝ (N : WithTop ℕ∞) P (q 0))
    (h0 : v 0 = q 0)
    (htens : ∀ n ≤ N, iteratedFDeriv ℝ n v 0 = iteratedFDeriv ℝ n q 0) :
    iteratedFDeriv ℝ n (P ∘ v) 0 = iteratedFDeriv ℝ n (P ∘ q) 0 := by
  have hle : (n : WithTop ℕ∞) ≤ N := by exact_mod_cast hn
  have hP' : ContDiffAt ℝ (n : WithTop ℕ∞) P (v 0) := h0.symm ▸ hP.of_le hle
  rw [iteratedFDeriv_comp_of_contDiffAt 0 hP' (hv.of_le hle),
    iteratedFDeriv_comp_of_contDiffAt 0 (hP.of_le hle) (hq.of_le hle),h0]
  exact taylorComp_congr_to_order n _ _ _ _ (fun _ _ => rfl)
    (fun a ha => htens a (ha.trans hn))

theorem coeff_substituted_tangentTaylor (N i j : ℕ) (p : MvPolynomial σ ℝ)
    (q : Tangent → σ → ℝ) (hq : ContDiffAt ℝ (N : WithTop ℕ∞) q 0) (hn : i+j ≤ N) :
    coeff (rowExponent i j) (aeval (fun a => tangentTaylorPolynomial N (fun x => q x a)) p) =
      spatialTaylorCoeff i j (fun x => eval (q x) p) := by
  obtain ⟨h0,hv,htens⟩ := jet_representative_pi N q hq
  rw [← spatialTaylorCoeff_eval]
  have heq : (fun x : Tangent => eval x (aeval
      (fun a => tangentTaylorPolynomial N (fun x => q x a)) p)) =
      (fun y : σ → ℝ => eval y p) ∘ (fun x a => eval x
        (tangentTaylorPolynomial N (fun y => q y a))) := by
    funext x
    exact eval_substituted_polynomial p _ x
  rw [heq,spatialTaylorCoeff,
    jet_comp_of_representatives hn hq (hv.of_le le_top).contDiffAt
      (polynomial_eval_contDiff p _).contDiffAt h0 htens]
  rfl

end PaperI.StrongAtlas
