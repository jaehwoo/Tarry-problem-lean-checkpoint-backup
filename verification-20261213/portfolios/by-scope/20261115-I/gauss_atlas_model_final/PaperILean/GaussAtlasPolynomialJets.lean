import PaperILean.GaussAtlasUniformJets
import PaperILean.GaussAtlasModelMatrix

/-! Polynomial endpoint jet estimates for the literal normal equation, with
all coefficient slots present. Values are bounded uniformly on a box and
all requested orders are bounded in the full ambient space. -/

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial CollarNet StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open scoped BigOperators

private theorem coordinateJet {ι : Type} [Fintype ι] (N : ℕ) (i : ι)
    (H : ℝ) (hH : 1 ≤ H) (x : ι → ℝ) (hx : ‖x‖ ≤ H) :
    JetLE N (fun u : ι → ℝ => (x+u) i) 0 (2*H) := by
  let L : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa [L] using norm_le_pi_norm v i
  have hx' : ‖x i‖ ≤ H := (norm_le_pi_norm x i).trans hx
  have hconst : JetLE N (fun _ : ι → ℝ => x i) 0 H := JetLE.const hx'
  have h := hconst.add contDiffAt_const L.contDiff.contDiffAt (JetLE.linear hL)
  have h' : JetLE N (fun u : ι → ℝ => (x+u) i) 0 (H+1) := h
  exact h'.mono (by linarith)

theorem evaluation_contDiff {ι : Type} [Fintype ι] (N : WithTop ℕ∞) (P : MvPolynomial ι ℝ) :
    ContDiff ℝ N (fun u : ι → ℝ => eval u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ N (fun _ : ι → ℝ => a))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul,eval_X] using hP.mul (contDiff_apply ℝ ℝ i)

theorem evaluation_JetLE {ι : Type} [Fintype ι] (N : ℕ) (P : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ H : ℝ, 1 ≤ H → ∀ x : ι → ℝ, ‖x‖ ≤ H →
      JetLE N (fun u : ι → ℝ => eval u P) x (C*H^d) := by
  suffices aux : ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ H : ℝ, 1 ≤ H → ∀ x : ι → ℝ, ‖x‖ ≤ H →
      JetLE N (fun u : ι → ℝ => eval (x+u) P) 0 (C*H^d) by
    obtain ⟨C,hC,d,h⟩ := aux
    refine ⟨C,hC,d,fun H hH x hx i hi => ?_⟩
    have hbound := h H hH x hx i hi
    rw [iteratedFDeriv_comp_add_left (f := fun u : ι → ℝ => eval u P),add_zero] at hbound
    exact hbound
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨max 1 |a|,le_max_left _ _,0, fun H _ x _ => ?_⟩
    simp only [eval_C,pow_zero,mul_one]
    exact JetLE.const ((Real.norm_eq_abs a).symm ▸ le_max_right 1 |a|)
  | add P Q hP hQ =>
    obtain ⟨C,hC,d,hP⟩ := hP
    obtain ⟨D,hD,e,hQ⟩ := hQ
    refine ⟨C+D,by linarith,d+e,fun H hH x hx => ?_⟩
    have hin : ContDiff ℝ (N : ℕ) (fun u : ι → ℝ => x+u) := contDiff_const.add contDiff_id
    have h := (hP H hH x hx).add ((evaluation_contDiff N P).comp hin).contDiffAt
      ((evaluation_contDiff N Q).comp hin).contDiffAt (hQ H hH x hx)
    simp only [map_add]
    apply h.mono
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (Nat.le_add_right _ _)) (zero_le_one.trans hC))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (Nat.le_add_left _ _)) (zero_le_one.trans hD))
  | mul_X P i hP =>
    obtain ⟨C,hC,d,hP⟩ := hP
    refine ⟨(2:ℝ)^(N+1)*C,?_,d+1,fun H hH x hx => ?_⟩
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC
    have hin : ContDiff ℝ (N : ℕ) (fun u : ι → ℝ => x+u) := contDiff_const.add contDiff_id
    have h := (hP H hH x hx).mul ((evaluation_contDiff N P).comp hin).contDiffAt
      ((contDiff_apply ℝ ℝ i).comp hin).contDiffAt (coordinateJet N i H hH x hx)
    simp only [map_mul,eval_X]
    apply h.mono
    rw [pow_succ,pow_succ]
    ring_nf
    exact le_rfl

private abbrev NormalInput (k : ℕ) := (FullCoefficients k × Tangent) × ℝ
private abbrev NormalVariables (k : ℕ) := FullIndex k ⊕ Fin 3

private def normalInputCoordinates (k : ℕ) : NormalInput k →L[ℝ] (NormalVariables k → ℝ) :=
  let F := (ContinuousLinearMap.fst ℝ (FullCoefficients k) Tangent).comp
    (ContinuousLinearMap.fst ℝ (FullCoefficients k × Tangent) ℝ)
  let v := (ContinuousLinearMap.snd ℝ (FullCoefficients k) Tangent).comp
    (ContinuousLinearMap.fst ℝ (FullCoefficients k × Tangent) ℝ)
  let x := ContinuousLinearMap.snd ℝ (FullCoefficients k × Tangent) ℝ
  ContinuousLinearMap.pi (Sum.elim (fun e => (ContinuousLinearMap.proj e).comp F)
    ![x,(ContinuousLinearMap.proj 0).comp v,(ContinuousLinearMap.proj 1).comp v])

private theorem normalInputCoordinates_apply (k : ℕ) (q : NormalInput k) :
    normalInputCoordinates k q = Sum.elim q.1.1 ![q.2,q.1.2 0,q.1.2 1] := by
  funext i
  rcases i with e|i
  · rfl
  · fin_cases i <;> rfl

private theorem normalInputCoordinates_norm (k : ℕ) : ‖normalInputCoordinates k‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  rw [one_mul,normalInputCoordinates_apply]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr
  intro i
  rcases i with e|i
  · exact (norm_le_pi_norm q.1.1 e).trans ((norm_fst_le q.1).trans (norm_fst_le q))
  · fin_cases i
    · exact norm_snd_le q
    · exact (norm_le_pi_norm q.1.2 0).trans ((norm_snd_le q.1).trans (norm_fst_le q))
    · exact (norm_le_pi_norm q.1.2 1).trans ((norm_snd_le q.1).trans (norm_fst_le q))

private def normalJointPolynomial (k n : ℕ) : MvPolynomial (NormalVariables k) ℝ :=
  ∑ e : FullIndex k, X (.inl e) * MvPolynomial.rename Sum.inr
    (NormalFiltrationAction.normalDerivative n (QuadraticGridRestriction.sourceMonomial e.val))

private theorem normalJointPolynomial_eval (k n : ℕ) (q : NormalInput k) :
    eval (normalInputCoordinates k q) (normalJointPolynomial k n) = normalEquation k n q := by
  rw [normalInputCoordinates_apply,normalJointPolynomial,normalEquation,normalValue_expansion,map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_mul,eval_X,eval_rename]
  rfl

theorem normalEquation_JetLE (k n N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ H : ℝ, 1 ≤ H → ∀ q : NormalInput k, ‖q‖ ≤ H →
      JetLE N (normalEquation k n) q (C*H^d) := by
  obtain ⟨C,hC,d,hbound⟩ := evaluation_JetLE N (normalJointPolynomial k n)
  refine ⟨C,hC,d,fun H hH q hq => ?_⟩
  have hA : ‖normalInputCoordinates k q‖ ≤ H := ((normalInputCoordinates k).le_opNorm q).trans
    ((mul_le_of_le_one_left (norm_nonneg q) (normalInputCoordinates_norm k)).trans hq)
  have hZ := (hbound H hH _ hA).pre (normalInputCoordinates k)
    (evaluation_contDiff N (normalJointPolynomial k n)).contDiffAt (normalInputCoordinates_norm k)
  have he : (fun x => eval x (normalJointPolynomial k n)) ∘ normalInputCoordinates k = normalEquation k n :=
    funext (normalJointPolynomial_eval k n)
  rwa [he] at hZ

end PaperI.GaussAtlas
