import PaperILean.OriginalFullParentCore

/-! Uniformity of the number and degree of real polynomials across one
joint initial family and all numerical model defect and conditioning scales. -/

noncomputable section
namespace PaperI.FullParentCore
open Set FirstOrder
open scoped Matrix Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem innerModelCertificate_joint_definable {α : Type*} [Finite α] {k : ℕ} (n : ℕ)
    (F J D : MonomialIndex k → MvPolynomial α ℝ) (g : Fin 6 → MvPolynomial α ℝ)
    (r B γ lam mu H invH δ : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      let e := MvPolynomial.eval v
      let G : CoefficientSpace k := fun i => e (J i)
      let f : Fin 6 → ℝ := fun i => e (g i)
      let model : CoreModelDatum k := ⟨fun i => e (D i),e r,e B,e γ,e lam,e mu⟩
      1≤e H ∧ e H*e invH=1 ∧
      (∀ i, |f i|≤e H) ∧ originalNullFrameRows (fun i => e (F i)) n f ∧ model.conditioned n (e H) ∧
      coefficientEuclideanNorm (G-model.phase)≤e δ ∧ originalNormalPhase G (n+1) 0≠0 ∧
      normalSecondForm G n 0 ![0,0,1] ![0,1,0]≠0} := by
  let a := originalNormalValuePolynomial J 0 (n+1)
  let z : Fin 3 → MvPolynomial α ℝ := ![0,0,1]
  let y : Fin 3 → MvPolynomial α ℝ := ![0,1,0]
  let b := originalNormalSecondPolynomial J 0 z y n
  have hH := realPolynomial_le_definable 1 H
  have hI := realPolynomial_eq_definable (H*invH) 1
  have hN := realDefinable_finite_all (fun i => polynomialAbs_le_definable (g i) H)
  have hR := originalNullFrameRows_definable F g n
  have hD := modelDatumCondition_definable n D r B γ lam mu H invH
  have hδ := polynomial_coefficient_defect_definable J D δ
  have hK := (realPolynomial_zero_definable a).compl
  have hB := (realPolynomial_zero_definable b).compl
  convert hH.inter (hI.inter (hN.inter (hR.inter (hD.inter (hδ.inter (hK.inter hB)))))) using 1
  ext v
  have hO : (fun j : Fin 3 => MvPolynomial.eval v ((0 : Fin 3 → MvPolynomial α ℝ) j)) = 0 := by ext i; simp
  have hZ : (fun j : Fin 3 => MvPolynomial.eval v (z j)) = ![0,0,1] := by ext i; fin_cases i <;> simp [z]
  have hY : (fun j : Fin 3 => MvPolynomial.eval v (y j)) = ![0,1,0] := by ext i; fin_cases i <;> simp [y]
  simp only [Set.mem_setOf_eq,mem_inter_iff,mem_compl_iff,map_one,map_mul,a,b,
    originalNormalValuePolynomial_eval,originalNormalSecondPolynomial_eval,CoreModelDatum.conditioned,hO,hZ,hY]
  apply and_congr_right
  intro hh
  apply and_congr_right
  intro hInv
  have hnz : MvPolynomial.eval v H ≠ 0 := by linarith
  have he : (MvPolynomial.eval v invH) = 1/(MvPolynomial.eval v H) := (eq_div_iff hnz).mpr (by rwa [mul_comm])
  rw [he]

abbrev CoreFormatParameter (param : Type) (k : ℕ) := (param ⊕ Fin 3) ⊕ MonomialIndex k

def coreJointInputCoordinates {param : Type} {k : ℕ} (p : param → ℝ) (H δ : ℝ) (F : CoefficientSpace k) :
    CoreFormatParameter param k → ℝ := Sum.elim (Sum.elim p ![H,1/H,δ]) F

theorem original_core_uniform_anchored_format {param : Type} [Fintype param] {k : ℕ}
    (hQE : PublishedRealSemialgebraicity) (n : ℕ)
    (S : Set ((param ⊕ (MonomialIndex k ⊕ Fin 6)) → ℝ)) (hS : (univ : Set ℝ).Definable Language.ring S) :
    ∃ s d : ℕ, ∀ (p : param → ℝ) (H δ : ℝ), 1≤H → ∀ F : CoefficientSpace k,
      ∃ B : Finset (MvPolynomial (Fin 6) ℝ), B.card≤s ∧ (∀ P ∈ B, P.totalDegree≤d) ∧
      PolynomialSignDetermined B {g | Sum.elim p (Sum.elim F g) ∈ S ∧ ∃ D, CoreInnerModelAt D F n H δ g} := by
  let ξ := (CoreFormatParameter param k ⊕ Fin 6) ⊕ ModelDatumIndex k
  let f : MonomialIndex k → MvPolynomial ξ ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr i)))
  let g : Fin 6 → MvPolynomial ξ ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inr i))
  let D : MonomialIndex k → MvPolynomial ξ ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inl i))
  let d₀ : Fin 5 → MvPolynomial ξ ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inr i))
  let H : Fin 3 → MvPolynomial ξ ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
  let J := jointCoreFramePolynomial f g
  let e : param ⊕ (MonomialIndex k ⊕ Fin 6) → ξ :=
    Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
      (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inr i))) (fun i => Sum.inl (Sum.inr i)))
  have hi := innerModelCertificate_joint_definable n f J D g (d₀ 0) (d₀ 1) (d₀ 2) (d₀ 3) (d₀ 4) (H 0) (H 1) (H 2)
  let Q : Set (ξ → ℝ) := {x | x ∘ e ∈ S} ∩ {x |
    let E := MvPolynomial.eval x
    let F : CoefficientSpace k := fun i => E (f i)
    let U : Fin 6 → ℝ := fun i => E (g i)
    let G : CoefficientSpace k := fun i => E (J i)
    let model : CoreModelDatum k := ⟨fun i => E (D i),E (d₀ 0),E (d₀ 1),E (d₀ 2),E (d₀ 3),E (d₀ 4)⟩
    1≤E (H 0) ∧ E (H 0)*E (H 1)=1 ∧ (∀ i, |U i|≤E (H 0)) ∧ originalNullFrameRows F n U ∧
    model.conditioned n (E (H 0)) ∧ coefficientEuclideanNorm (G-model.phase)≤E (H 2) ∧
    originalNormalPhase G (n+1) 0≠0 ∧ normalSecondForm G n 0 ![0,0,1] ![0,1,0]≠0}
  have hQ : (univ : Set ℝ).Definable Language.ring Q := (hS.preimage_comp e).inter hi
  have hProj : (univ : Set ℝ).Definable Language.ring (projectionDomain Q) := realDefinable_exists hQ
  obtain ⟨s,d,hs⟩ := hasPolynomialSignDescription_uniform_fiber_sign_format
    (hQE.finite_sign_description (projectionDomain Q) hProj)
  refine ⟨s,d,?_⟩
  intro p h δ hh F
  let a := coreJointInputCoordinates p h δ F
  have hEq : projectionFiber (projectionDomain Q) a =
      {g | Sum.elim p (Sum.elim F g) ∈ S ∧ ∃ D, CoreInnerModelAt D F n h δ g} := by
    ext u
    have he (w : ModelDatumIndex k → ℝ) : Sum.elim (Sum.elim a u) w ∘ e = Sum.elim p (Sum.elim F u) := by
      funext i
      rcases i with i | i | i <;> rfl
    have hm (w : ModelDatumIndex k → ℝ) :
        Sum.elim (Sum.elim a u) w ∈ Q ↔
          Sum.elim p (Sum.elim F u) ∈ S ∧ CoreInnerModelAt (modelDatumOfCoordinates w) F n h δ u := by
      let x : ξ → ℝ := Sum.elim (Sum.elim a u) w
      have hJ : (fun i => MvPolynomial.eval x (J i)) = originalUpperCoefficientPullback F u := by
        simpa only [f,g,x,a,coreJointInputCoordinates,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr] using
          jointCoreFramePolynomial_eval f g x
      have hz : h*(1/h)=1 := by field_simp
      have hxe : x ∘ e = Sum.elim p (Sum.elim F u) := he w
      change x ∈ Q ↔ _
      unfold Q
      rw [Set.mem_inter_iff]
      change x ∘ e ∈ S ∧ (1≤MvPolynomial.eval x (H 0) ∧ _) ↔ _
      rw [hxe]
      simp only [CoreInnerModelAt,hJ,
        f,g,D,d₀,H,a,coreJointInputCoordinates,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,modelDatumOfCoordinates,Function.comp_def,
        x,hh,hz,true_and,pi_norm_le_iff_of_nonneg (by linarith : 0≤h),Real.norm_eq_abs]
      have hJ' := hJ
      dsimp only [x,a,coreJointInputCoordinates] at hJ'
      rw [hJ']
      rfl
    change (∃ w : ModelDatumIndex k → ℝ, Sum.elim (Sum.elim a u) w ∈ Q) ↔ _
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨(hm w).mp hw |>.1,modelDatumOfCoordinates w,(hm w).mp hw |>.2⟩
    · rintro ⟨hu,W,hW⟩
      refine ⟨modelDatumCoordinates W,(hm _).mpr ⟨hu,?_⟩⟩
      rwa [modelDatumOfCoordinates_modelDatumCoordinates]
  simpa only [hEq] using hs a

end PaperI.FullParentCore
