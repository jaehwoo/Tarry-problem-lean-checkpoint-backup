import PaperILean.OriginalFullParentCoreAbsoluteFrames

/-! Quantitative semialgebraic membership in the original null core. A physical
coordinate ceiling enters a separate bound, independent of model conditioning. -/

noncomputable section
namespace PaperI.FullParentCore
open Set FirstOrder
open scoped Matrix Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem innerModelCertificate_split_joint_definable {α : Type*} [Finite α] {k : ℕ} (n : ℕ)
    (F J D : MonomialIndex k → MvPolynomial α ℝ) (g : Fin 6 → MvPolynomial α ℝ)
    (r B γ lam mu H invH T δ : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      let e := MvPolynomial.eval v
      let G : CoefficientSpace k := fun i => e (J i)
      let f : Fin 6 → ℝ := fun i => e (g i)
      let model : CoreModelDatum k := ⟨fun i => e (D i),e r,e B,e γ,e lam,e mu⟩
      1≤e H ∧ e H*e invH=1 ∧
      (∀ i, |f i|≤e T) ∧ originalNullFrameRows (fun i => e (F i)) n f ∧ model.conditioned n (e H) ∧
      coefficientEuclideanNorm (G-model.phase)≤e δ ∧ originalNormalPhase G (n+1) 0≠0 ∧
      normalSecondForm G n 0 ![0,0,1] ![0,1,0]≠0} := by
  let a := originalNormalValuePolynomial J 0 (n+1)
  let z : Fin 3 → MvPolynomial α ℝ := ![0,0,1]
  let y : Fin 3 → MvPolynomial α ℝ := ![0,1,0]
  let b := originalNormalSecondPolynomial J 0 z y n
  have hH := realPolynomial_le_definable 1 H
  have hI := realPolynomial_eq_definable (H*invH) 1
  have hN := realDefinable_finite_all (fun i => polynomialAbs_le_definable (g i) T)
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

abbrev CoreSplitFormatParameter (param : Type) (k : ℕ) := (param ⊕ Fin 4) ⊕ MonomialIndex k

def coreSplitJointInputCoordinates {param : Type} {k : ℕ} (p : param → ℝ) (H T δ : ℝ) (F : CoefficientSpace k) :
    CoreSplitFormatParameter param k → ℝ := Sum.elim (Sum.elim p ![H,1/H,T,δ]) F

theorem original_core_uniform_split_format {param : Type} [Fintype param] {k : ℕ}
    (hQE : PublishedRealSemialgebraicity) (n : ℕ)
    (S : Set ((param ⊕ (MonomialIndex k ⊕ Fin 6)) → ℝ)) (hS : (univ : Set ℝ).Definable Language.ring S) :
    ∃ s d : ℕ, ∀ (p : param → ℝ) (H T δ : ℝ), 1≤H → 0≤T → ∀ F : CoefficientSpace k,
      ∃ B : Finset (MvPolynomial (Fin 6) ℝ), B.card≤s ∧ (∀ P ∈ B, P.totalDegree≤d) ∧
      PolynomialSignDetermined B {g | Sum.elim p (Sum.elim F g) ∈ S ∧ ∃ D, CoreInnerModelWithAbsoluteBound D F n H T δ g} := by
  let ξ := (CoreSplitFormatParameter param k ⊕ Fin 6) ⊕ ModelDatumIndex k
  let f : MonomialIndex k → MvPolynomial ξ ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr i)))
  let g : Fin 6 → MvPolynomial ξ ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inr i))
  let D : MonomialIndex k → MvPolynomial ξ ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inl i))
  let d₀ : Fin 5 → MvPolynomial ξ ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inr i))
  let H : Fin 4 → MvPolynomial ξ ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
  let J := jointCoreFramePolynomial f g
  let e : param ⊕ (MonomialIndex k ⊕ Fin 6) → ξ :=
    Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
      (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inr i))) (fun i => Sum.inl (Sum.inr i)))
  have hi := innerModelCertificate_split_joint_definable n f J D g (d₀ 0) (d₀ 1) (d₀ 2) (d₀ 3) (d₀ 4) (H 0) (H 1) (H 2) (H 3)
  let Q : Set (ξ → ℝ) := {x | x ∘ e ∈ S} ∩ {x |
    let E := MvPolynomial.eval x
    let F : CoefficientSpace k := fun i => E (f i)
    let U : Fin 6 → ℝ := fun i => E (g i)
    let G : CoefficientSpace k := fun i => E (J i)
    let model : CoreModelDatum k := ⟨fun i => E (D i),E (d₀ 0),E (d₀ 1),E (d₀ 2),E (d₀ 3),E (d₀ 4)⟩
    1≤E (H 0) ∧ E (H 0)*E (H 1)=1 ∧ (∀ i, |U i|≤E (H 2)) ∧ originalNullFrameRows F n U ∧
    model.conditioned n (E (H 0)) ∧ coefficientEuclideanNorm (G-model.phase)≤E (H 3) ∧
    originalNormalPhase G (n+1) 0≠0 ∧ normalSecondForm G n 0 ![0,0,1] ![0,1,0]≠0}
  have hQ : (univ : Set ℝ).Definable Language.ring Q := (hS.preimage_comp e).inter hi
  have hProj : (univ : Set ℝ).Definable Language.ring (projectionDomain Q) := realDefinable_exists hQ
  obtain ⟨s,d,hs⟩ := hasPolynomialSignDescription_uniform_fiber_sign_format
    (hQE.finite_sign_description (projectionDomain Q) hProj)
  refine ⟨s,d,?_⟩
  intro p h t δ hh ht F
  let a := coreSplitJointInputCoordinates p h t δ F
  have hEq : projectionFiber (projectionDomain Q) a =
      {g | Sum.elim p (Sum.elim F g) ∈ S ∧ ∃ D, CoreInnerModelWithAbsoluteBound D F n h t δ g} := by
    ext u
    have he (w : ModelDatumIndex k → ℝ) : Sum.elim (Sum.elim a u) w ∘ e = Sum.elim p (Sum.elim F u) := by
      funext i
      rcases i with i | i | i <;> rfl
    have hm (w : ModelDatumIndex k → ℝ) :
        Sum.elim (Sum.elim a u) w ∈ Q ↔
          Sum.elim p (Sum.elim F u) ∈ S ∧ CoreInnerModelWithAbsoluteBound (modelDatumOfCoordinates w) F n h t δ u := by
      let x : ξ → ℝ := Sum.elim (Sum.elim a u) w
      have hJ : (fun i => MvPolynomial.eval x (J i)) = originalUpperCoefficientPullback F u := by
        simpa only [f,g,x,a,coreSplitJointInputCoordinates,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr] using
          jointCoreFramePolynomial_eval f g x
      have hz : h*(1/h)=1 := by field_simp
      have hxe : x ∘ e = Sum.elim p (Sum.elim F u) := he w
      change x ∈ Q ↔ _
      unfold Q
      rw [Set.mem_inter_iff]
      change x ∘ e ∈ S ∧ (1≤MvPolynomial.eval x (H 0) ∧ _) ↔ _
      rw [hxe]
      simp only [CoreInnerModelWithAbsoluteBound,hJ,
        f,g,D,d₀,H,a,coreSplitJointInputCoordinates,MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,modelDatumOfCoordinates,Function.comp_def,
        x,hh,hz,true_and,pi_norm_le_iff_of_nonneg ht,Real.norm_eq_abs]
      have hJ' := hJ
      dsimp only [x,a,coreSplitJointInputCoordinates] at hJ'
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

def coreSplitInnerRelation (k n : ℕ) (H T δ : ℝ) :
    Set (((MonomialIndex k ⊕ Fin 6) ⊕ ModelDatumIndex k) → ℝ) :=
  {x | CoreInnerModelWithAbsoluteBound (modelDatumOfCoordinates (x ∘ Sum.inr))
    (fun i => x (Sum.inl (Sum.inl i))) n H T δ (fun j => x (Sum.inl (Sum.inr j)))}

theorem coreSplitInnerRelation_definable (k n : ℕ) (H T δ : ℝ)
    (hH : 1≤H) (hT : 0≤T) :
    (univ : Set ℝ).Definable Language.ring (coreSplitInnerRelation k n H T δ) := by
  let α := (MonomialIndex k ⊕ Fin 6) ⊕ ModelDatumIndex k
  let F : MonomialIndex k → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inl i))
  let g : Fin 6 → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inl (Sum.inr i))
  let D : MonomialIndex k → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inl i))
  let x : Fin 5 → MvPolynomial α ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inr i))
  let J := jointCoreFramePolynomial F g
  convert innerModelCertificate_split_joint_definable n F J D g (x 0) (x 1) (x 2)
    (x 3) (x 4) (MvPolynomial.C H) (MvPolynomial.C (1/H)) (MvPolynomial.C T)
    (MvPolynomial.C δ) using 1
  ext v
  have hJ : (fun i => MvPolynomial.eval v (J i)) =
      originalUpperCoefficientPullback (fun i => v (Sum.inl (Sum.inl i)))
        (fun j => v (Sum.inl (Sum.inr j))) := by
    simpa only [F,g,MvPolynomial.eval_X] using jointCoreFramePolynomial_eval F g v
  have hInv : H * (1/H) = 1 := by field_simp
  simp only [coreSplitInnerRelation,Set.mem_setOf_eq,CoreInnerModelWithAbsoluteBound,
    modelDatumOfCoordinates,Function.comp_def,hJ,F,g,D,x,MvPolynomial.eval_X,
    MvPolynomial.eval_C,hH,hInv,true_and,pi_norm_le_iff_of_nonneg hT,Real.norm_eq_abs]
  change _ ↔ (∀ i : Fin 6, |v (Sum.inl (Sum.inr i))|≤T) ∧
    originalNullFrameRows (fun i => v (Sum.inl (Sum.inl i))) n (fun i => v (Sum.inl (Sum.inr i))) ∧
    (modelDatumOfCoordinates (v ∘ Sum.inr)).conditioned n H ∧
    coefficientEuclideanNorm ((fun i => MvPolynomial.eval v (J i))-
      (modelDatumOfCoordinates (v ∘ Sum.inr)).phase)≤δ ∧
    originalNormalPhase (fun i => MvPolynomial.eval v (J i)) (n+1) 0≠0 ∧
    normalSecondForm (fun i => MvPolynomial.eval v (J i)) n 0 ![0,0,1] ![0,1,0]≠0
  rw [hJ]
  rfl

def quantifiedSplitCoreRelation {k : ℕ} (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H T M δ : ℝ) (S : Set ((MonomialIndex k ⊕ Fin 6) → ℝ)) :
    Set (((MonomialIndex k ⊕ Fin 6) ⊕ ModelDatumIndex k) → ℝ) :=
  (coreSplitInnerRelation k n H T δ ∩ {x | x ∘ Sum.inl ∈ S}) ∩
  {v | anchoredOuterBoxCertificate (modelDatumOfCoordinates (v ∘ Sum.inr))
    (fun i => v (Sum.inl (Sum.inl i))) n q C W H M (fun j => v (Sum.inl (Sum.inr j)))}

theorem quantifiedSplitCore_selection {k : ℕ} (hQE : PublishedRealSemialgebraicity)
    (hHardt : PublishedSemialgebraicHardtTriviality) (n : ℕ) (q : PhysicalSpace)
    (C : PositiveFrame) (W : CoreOuterThresholds) (H T M δ : ℝ) (hH : 1≤H) (hT : 0≤T)
    (hP : 2≤W.stop) (hPivot : 0≤W.pivot) (S : Set ((MonomialIndex k ⊕ Fin 6) → ℝ))
    (hS : (univ : Set ℝ).Definable Language.ring S) :
    let R := quantifiedSplitCoreRelation n q C W H T M δ S
    let A := projectionDomain R
    (univ : Set ℝ).Definable Language.ring A ∧
      ∃ select : A → (ModelDatumIndex k → ℝ), Measurable select ∧
        ∀ p : A, Sum.elim p.val (select p) ∈ R := by
  dsimp only
  let R := quantifiedSplitCoreRelation n q C W H T M δ S
  have hR : (univ : Set ℝ).Definable Language.ring R :=
    ((coreSplitInnerRelation_definable k n H T δ hH hT).inter
      (hS.preimage_comp Sum.inl)).inter
      (anchoredOuterBoxCertificate_definable n q C W H M hP hPivot)
  exact ⟨realDefinable_exists hR,
    published_semialgebraic_borel_selection hQE hHardt R (hQE.finite_sign_description R hR)⟩

theorem quantifiedSplitCore_fiber_eq {k : ℕ} (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H T M δ : ℝ) (S : Set ((MonomialIndex k ⊕ Fin 6) → ℝ))
    (F : CoefficientSpace k)
    (h : ∀ g, Sum.elim F g ∈ S → ∀ D : CoreModelDatum k,
      CoreInnerModelWithAbsoluteBound D F n H T δ g →
      anchoredOuterBoxCertificate D F n q C W H M g) :
    projectionFiber (projectionDomain (quantifiedSplitCoreRelation n q C W H T M δ S)) F =
      {g | Sum.elim F g ∈ S ∧ ∃ D, CoreInnerModelWithAbsoluteBound D F n H T δ g} := by
  ext g
  change (∃ w : ModelDatumIndex k → ℝ,
    Sum.elim (Sum.elim F g) w ∈ quantifiedSplitCoreRelation n q C W H T M δ S) ↔ _
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨hw.1.2,modelDatumOfCoordinates w,hw.1.1⟩
  · rintro ⟨hg,D,hD⟩
    refine ⟨modelDatumCoordinates D,⟨?_,hg⟩,?_⟩
    · change CoreInnerModelWithAbsoluteBound (modelDatumOfCoordinates (modelDatumCoordinates D)) F n H T δ g
      rwa [modelDatumOfCoordinates_modelDatumCoordinates]
    · change anchoredOuterBoxCertificate (modelDatumOfCoordinates (modelDatumCoordinates D)) F n q C W H M g
      rw [modelDatumOfCoordinates_modelDatumCoordinates]
      exact h g hg D hD

theorem coreSplit_parameter_definable {p α : Type*} [Finite p] [Finite α]
    {S : Set ((p ⊕ α) → ℝ)} (hS : (univ : Set ℝ).Definable Language.ring S)
    (a : p → ℝ) :
    (univ : Set ℝ).Definable Language.ring {x : α → ℝ | Sum.elim a x ∈ S} := by
  let poly : p ⊕ α → MvPolynomial α ℝ := Sum.elim (fun i => MvPolynomial.C (a i)) MvPolynomial.X
  convert polynomialMap_preimage_definable poly hS using 1
  ext x
  have he : (fun i => MvPolynomial.eval x (poly i)) = Sum.elim a x := by
    funext i
    cases i <;> simp [poly]
  simp [he]

end PaperI.FullParentCore
