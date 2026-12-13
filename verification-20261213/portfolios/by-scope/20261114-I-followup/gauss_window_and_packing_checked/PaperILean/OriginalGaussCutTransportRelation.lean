import PaperILean.OriginalGaussAnchoredContinuation
import PaperILean.OriginalGaussCutCatalogueFormat
import PaperILean.OriginalGaussCommonRootCover

/-! The actual transported selected root has a fixed semialgebraic
description on the quantitative local region. No globally single-valued
projection is used. The original inner frame and its anchored root disc
are parameters in the relation. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev OriginalGaussTransportParameters (k : ℕ) := (OriginalGaussParameters k ⊕ Unit) ⊕ Unit

def originalGaussTransportedRootRelation (k n : ℕ) :
    Set ((OriginalGaussTransportParameters k ⊕ Fin 2) → ℝ) :=
  {x | let v : ((OriginalGaussParameters k) ⊕ Fin 2) → ℝ :=
      Sum.elim (fun i => x (Sum.inl (Sum.inl (Sum.inl i)))) (x ∘ Sum.inr)
    (MvPolynomial.eval v (originalGaussJointFirstPolynomial k n) = 0) ∧
      (MvPolynomial.eval v (originalGaussJointSecondPolynomial k n) = 0) ∧
      (∀ i : Fin 2, |x (Sum.inr i)| ≤ x (Sum.inl (Sum.inr ()))) ∧
      ∀ i : Fin 2, |x (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))| <
        x (Sum.inl (Sum.inl (Sum.inr ())))}

theorem originalGaussTransportedRootRelation_definable (k n : ℕ) :
    (univ : Set ℝ).Definable Language.ring (originalGaussTransportedRootRelation k n) := by
  let T := OriginalGaussTransportParameters k ⊕ Fin 2
  let e : (OriginalGaussParameters k ⊕ Fin 2) → T :=
    Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i))) Sum.inr
  let Q (P : MvPolynomial (OriginalGaussParameters k ⊕ Fin 2) ℝ) := MvPolynomial.rename e P
  have hclosed : (univ : Set ℝ).Definable Language.ring
      {x : T → ℝ | ∀ i : Fin 2, |x (Sum.inr i)| ≤ x (Sum.inl (Sum.inr ()))} := by
    apply realDefinable_finite_all
    intro i
    let q : MvPolynomial T ℝ := MvPolynomial.X (Sum.inr i)
    let r : MvPolynomial T ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
    convert (realPolynomial_le_definable (-q) r).inter (realPolynomial_le_definable q r) using 1
    ext x
    change |x (Sum.inr i)| ≤ x (Sum.inl (Sum.inr ())) ↔
      (MvPolynomial.eval x (-q) ≤ MvPolynomial.eval x r ∧
        MvPolynomial.eval x q ≤ MvPolynomial.eval x r)
    simp only [q,r,MvPolynomial.eval_X,map_neg,abs_le]
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,h2⟩
  have hopen : (univ : Set ℝ).Definable Language.ring
      {x : T → ℝ | ∀ i : Fin 2, |x (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))| <
        x (Sum.inl (Sum.inl (Sum.inr ())))} := by
    apply realDefinable_finite_all
    intro i
    let q : MvPolynomial T ℝ := MvPolynomial.X (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
    let r : MvPolynomial T ℝ := MvPolynomial.X (Sum.inl (Sum.inl (Sum.inr ())))
    convert (realPolynomial_le_definable r (-q)).compl.inter
      (realPolynomial_le_definable r q).compl using 1
    ext x
    change |x (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))| <
      x (Sum.inl (Sum.inl (Sum.inr ()))) ↔
      (¬ MvPolynomial.eval x r ≤ MvPolynomial.eval x (-q)) ∧
      (¬ MvPolynomial.eval x r ≤ MvPolynomial.eval x q)
    simp only [not_le,q,r,MvPolynomial.eval_X,map_neg,abs_lt]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨by linarith,h2⟩
    · rintro ⟨h1,h2⟩
      exact ⟨by linarith,h2⟩
  let P₁ := originalGaussJointFirstPolynomial k n
  let P₂ := originalGaussJointSecondPolynomial k n
  convert (realPolynomial_zero_definable (Q P₁)).inter
    ((realPolynomial_zero_definable (Q P₂)).inter (hclosed.inter hopen)) using 1
  ext x
  have hE : x ∘ e = Sum.elim (fun i => x (Sum.inl (Sum.inl (Sum.inl i)))) (x ∘ Sum.inr) := by
    ext i
    cases i <;> rfl
  simp only [originalGaussTransportedRootRelation, mem_setOf_eq,mem_inter_iff,Q,
    MvPolynomial.eval_rename,hE,P₁,P₂]
  change _ ↔ MvPolynomial.eval (x ∘ e) P₁ = 0 ∧ MvPolynomial.eval (x ∘ e) P₂ = 0 ∧ _
  simp only [hE,P₁,P₂]
  rfl

def originalGaussTransportParameters {k : ℕ} (F : CoefficientSpace k) (q : OriginalGaussPlane)
    (η ρ : ℝ) : OriginalGaussTransportParameters k → ℝ :=
  Sum.elim (Sum.elim (Sum.elim F q) (fun _ => η)) (fun _ => ρ)

theorem originalGaussTransportedRootRelation_fiber {k n : ℕ} (F : CoefficientSpace k)
    (q w : OriginalGaussPlane) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 ≤ ρ) :
    w ∈ projectionFiber (originalGaussTransportedRootRelation k n)
      (originalGaussTransportParameters F q η ρ) ↔
      originalGaussParameterEquations F n (q,w) = 0 ∧ w ∈ closedBall 0 ρ ∧ q ∈ ball 0 η := by
  have hq : (![q 0,q 1] : OriginalGaussPlane) = q := by
    ext i
    fin_cases i <;> rfl
  have hP₁ := (originalGaussJointFirstPolynomial_eval F n (q 0) (q 1) w)
  have hP₂ := (originalGaussJointSecondPolynomial_eval F n (q 0) (q 1) w).trans
    ((originalGaussPolynomialSlice_eval _ _ _).symm.trans
      (originalGauss_polynomial_pair_eval F n (q 0) (q 1) w).2)
  rw [hq] at hP₁ hP₂
  change ((MvPolynomial.eval (Sum.elim (Sum.elim F q) w) (originalGaussJointFirstPolynomial k n) = 0) ∧
    (MvPolynomial.eval (Sum.elim (Sum.elim F q) w) (originalGaussJointSecondPolynomial k n) = 0) ∧
    (∀ i, |w i| ≤ ρ) ∧ (∀ i, |q i| < η)) ↔ _
  rw [hP₁,hP₂,originalGaussParameterEquations_apply]
  have ha (u v : ℝ) : (![u,v] : OriginalGaussPlane) = 0 ↔ u = 0 ∧ v = 0 := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1⟩
    · rintro ⟨rfl,rfl⟩
      ext i
      fin_cases i <;> rfl
  rw [ha,mem_closedBall,mem_ball,dist_pi_le_iff hρ,dist_pi_lt_iff hη]
  simp only [Real.dist_eq,Pi.zero_apply,sub_zero,and_assoc]

theorem published_originalGauss_transported_root_graph_format
    (hQE : PublishedRealSemialgebraicity) (k n : ℕ) :
    HasPolynomialSignDescription (originalGaussTransportedRootRelation k n) :=
  hQE.finite_sign_description _ (originalGaussTransportedRootRelation_definable k n)

theorem originalGaussTransportedRootRelation_eq_singleton {k n : ℕ} (F : CoefficientSpace k)
    (q b : OriginalGaussPlane) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (hq : q ∈ ball 0 η) (hb : b ∈ closedBall 0 ρ)
    (hroot : originalGaussParameterEquations F n (q,b) = 0)
    (huniq : ∀ w ∈ closedBall (0 : OriginalGaussPlane) ρ,
      originalGaussParameterEquations F n (q,w) = 0 → w = b) :
    projectionFiber (originalGaussTransportedRootRelation k n)
      (originalGaussTransportParameters F q η ρ) = {b} := by
  ext w
  rw [originalGaussTransportedRootRelation_fiber F q w η ρ hη hρ,mem_singleton_iff]
  constructor
  · exact fun h => huniq w h.2.1 h.1
  · rintro rfl
    exact ⟨hroot,hb,hq⟩

end PaperI
