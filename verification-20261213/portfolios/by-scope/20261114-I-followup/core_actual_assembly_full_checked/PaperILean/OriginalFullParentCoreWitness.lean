import PaperILean.OriginalFullParentCoreModelFormula
import PaperILean.OriginalFullParentCorePhysicalWindowFormula

/-! A fixed first-order test for the shared actual reference model and both
regular roots throughout the entire box. The test uses six coordinates of
one frame at each point, keeping its original complete phase and RQ data. -/

noncomputable section
namespace PaperI.FullParentCore
open Set FirstOrder
open scoped Matrix BigOperators Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def algebraicBoxRoot {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (r B γ ρ σ : ℝ) (p : ℝ × ℝ) (g : Fin 6 → ℝ) : Prop :=
  g 4 = (originalNullModelParameters γ p).1 ∧ g 5 = p.2 ∧
  originalNullFrameRows F n g ∧
  |g 2-originalNullModelCenter r B γ p.1 p.2| ≤ ρ ∧ |g 3-γ*p.2| ≤ σ

theorem polynomialAbs_le_definable {α : Type*} [Finite α] (p q : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ | |MvPolynomial.eval v p| ≤ MvPolynomial.eval v q} := by
  convert (realPolynomial_le_definable p q).inter (realPolynomial_le_definable (-p) q) using 1
  ext v
  simp only [mem_inter_iff,mem_setOf_eq,abs_eq_max_neg,max_le_iff,map_neg]

theorem polynomial_le_abs_definable {α : Type*} [Finite α] (p q : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ | MvPolynomial.eval v p ≤ |MvPolynomial.eval v q|} := by
  convert (realPolynomial_le_definable p q).union (realPolynomial_le_definable p (-q)) using 1
  ext v
  simp only [mem_union,mem_setOf_eq,abs_eq_max_neg,le_max_iff,map_neg]

theorem polynomial_coefficient_defect_definable {α : Type*} [Finite α] {k : ℕ}
    (F G : MonomialIndex k → MvPolynomial α ℝ) (R : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      coefficientEuclideanNorm ((fun i => MvPolynomial.eval v (F i))-(fun i => MvPolynomial.eval v (G i))) ≤
        MvPolynomial.eval v R} := by
  let Q := ∑ i, ((F i-G i)^2)
  convert (realPolynomial_nonneg_definable R).inter (realPolynomial_le_definable Q (R^2)) using 1
  ext v
  let J : CoefficientSpace k := (fun i => MvPolynomial.eval v (F i))-(fun i => MvPolynomial.eval v (G i))
  change coefficientEuclideanNorm J ≤ MvPolynomial.eval v R ↔ 0 ≤ MvPolynomial.eval v R ∧
    MvPolynomial.eval v Q ≤ MvPolynomial.eval v (R^2)
  have hQ : MvPolynomial.eval v Q = coefficientEuclideanNorm J^2 := by
    change MvPolynomial.eval v Q = coordinateL2Norm J^2
    rw [coordinateL2Norm_sq]
    simp [Q,J,MvPolynomial.eval_sum,Pi.sub_apply]
  rw [hQ,map_pow]
  constructor
  · intro h
    have hR := (coefficientEuclideanNorm_nonneg J).trans h
    exact ⟨hR,(sq_le_sq₀ (coefficientEuclideanNorm_nonneg J) hR).mpr h⟩
  · rintro ⟨hR,h⟩
    exact (sq_le_sq₀ (coefficientEuclideanNorm_nonneg J) hR).mp h

theorem algebraicBoxRoot_definable {α : Type*} [Finite α] {k : ℕ}
    (F : MonomialIndex k → MvPolynomial α ℝ) (n : ℕ)
    (r B γ ρ σ s t : MvPolynomial α ℝ) (g : Fin 6 → MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      algebraicBoxRoot (fun i => MvPolynomial.eval v (F i)) n (MvPolynomial.eval v r) (MvPolynomial.eval v B)
        (MvPolynomial.eval v γ) (MvPolynomial.eval v ρ) (MvPolynomial.eval v σ)
        (MvPolynomial.eval v s,MvPolynomial.eval v t) (fun i => MvPolynomial.eval v (g i))} := by
  let half : MvPolynomial α ℝ := MvPolynomial.C (2⁻¹ : ℝ)
  let sixth : MvPolynomial α ℝ := MvPolynomial.C (6⁻¹ : ℝ)
  let yc := s+half*γ*t^2
  let xc := half*r*s^2 + B*s*t + sixth*B*γ*t^3
  have hy := realPolynomial_eq_definable (g 4) yc
  have hz := realPolynomial_eq_definable (g 5) t
  have hr := originalNullFrameRows_definable F g n
  have hx := polynomialAbs_le_definable (g 2-xc) ρ
  have hd := polynomialAbs_le_definable (g 3-γ*t) σ
  convert hy.inter (hz.inter (hr.inter (hx.inter hd))) using 1
  ext v
  simp only [algebraicBoxRoot,originalNullModelParameters,originalNullModelCenter,Set.mem_setOf_eq,mem_inter_iff,
    yc,xc,half,sixth,map_add,map_mul,map_sub,map_pow,MvPolynomial.eval_C]
  rw [show (2:ℝ)⁻¹*MvPolynomial.eval v γ*(MvPolynomial.eval v t)^2 =
    MvPolynomial.eval v γ*(MvPolynomial.eval v t)^2/2 by ring]
  rw [show (2:ℝ)⁻¹*MvPolynomial.eval v r*(MvPolynomial.eval v s)^2 =
    MvPolynomial.eval v r*(MvPolynomial.eval v s)^2/2 by ring]
  rw [show (6:ℝ)⁻¹*MvPolynomial.eval v B*MvPolynomial.eval v γ*(MvPolynomial.eval v t)^3 =
    MvPolynomial.eval v B*MvPolynomial.eval v γ*(MvPolynomial.eval v t)^3/6 by ring]

def fullBoxCertificate {param point witness : Type*}
    (K : Set (((param ⊕ point) ⊕ witness) → ℝ))
    (Q : Set ((((param ⊕ point) ⊕ witness) ⊕ Fin 2) → ℝ))
    (L : Set (((((param ⊕ point) ⊕ witness) ⊕ Fin 2) ⊕ Fin 6) → ℝ)) :
    Set (((param ⊕ point) ⊕ witness) → ℝ) :=
  boxCertificateRelation K Q (projectionDomain L)

theorem fullBoxCertificate_fixed_format {param point witness : Type} [Fintype param] [Fintype point] [Fintype witness]
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    {K : Set (((param ⊕ point) ⊕ witness) → ℝ)}
    {Q : Set ((((param ⊕ point) ⊕ witness) ⊕ Fin 2) → ℝ)}
    {L : Set (((((param ⊕ point) ⊕ witness) ⊕ Fin 2) ⊕ Fin 6) → ℝ)}
    (hK : (univ : Set ℝ).Definable Language.ring K)
    (hQ : (univ : Set ℝ).Definable Language.ring Q)
    (hL : (univ : Set ℝ).Definable Language.ring L) :
    let R := fullBoxCertificate K Q L
    let A := projectionDomain R
    (∃ S D : ℕ, ∀ p : param → ℝ, ∃ B : Finset (MvPolynomial point ℝ), B.card ≤ S ∧
      (∀ q ∈ B, q.totalDegree ≤ D) ∧ PolynomialSignDetermined B (projectionFiber A p)) ∧
    (∃ choice : A → (witness → ℝ), Measurable choice ∧ ∀ p : A, Sum.elim p.val (choice p) ∈ R) := by
  have hF : (univ : Set ℝ).Definable Language.ring (projectionDomain L) := realDefinable_exists hL
  exact certified_box_fixed_format_and_choice hQE hHardt hK hQ hF

end PaperI.FullParentCore
