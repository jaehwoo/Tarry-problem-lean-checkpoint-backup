import PaperILean.SemialgebraicRelationComposition
import PaperILean.PublishedSemialgebraicSelection

/-! First-order form of the common full-parent box certificate. Parameters
and witness coordinates are kept until after the universal box test. -/

noncomputable section
namespace PaperI.FullParentCore
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def boxCertificateRelation {param point witness loc : Type*}
    (K : Set (((param ⊕ point) ⊕ witness) → ℝ))
    (Box Full : Set ((((param ⊕ point) ⊕ witness) ⊕ loc) → ℝ)) :
    Set (((param ⊕ point) ⊕ witness) → ℝ) :=
  K ∩ {w | ∀ q : loc → ℝ, Sum.elim w q ∈ Box → Sum.elim w q ∈ Full}

theorem boxCertificateRelation_definable {param point witness loc : Type*}
    [Finite param] [Finite point] [Finite witness] [Finite loc]
    {K : Set (((param ⊕ point) ⊕ witness) → ℝ)}
    {Box Full : Set ((((param ⊕ point) ⊕ witness) ⊕ loc) → ℝ)}
    (hK : (univ : Set ℝ).Definable Language.ring K)
    (hBox : (univ : Set ℝ).Definable Language.ring Box)
    (hFull : (univ : Set ℝ).Definable Language.ring Full) :
    (univ : Set ℝ).Definable Language.ring (boxCertificateRelation K Box Full) := by
  unfold boxCertificateRelation
  apply hK.inter
  let Q := Boxᶜ ∪ Full
  have hQ : (univ : Set ℝ).Definable Language.ring Q := hBox.compl.union hFull
  have h := realDefinable_forall hQ
  simpa only [Q,mem_union,mem_compl_iff,or_iff_not_imp_left,not_not] using h

theorem certified_box_fixed_format_and_choice (hQE : PublishedRealSemialgebraicity)
    (hHardt : PublishedSemialgebraicHardtTriviality)
    {param point witness loc : Type} [Fintype param] [Fintype point] [Fintype witness] [Finite loc]
    {K : Set (((param ⊕ point) ⊕ witness) → ℝ)}
    {Box Full : Set ((((param ⊕ point) ⊕ witness) ⊕ loc) → ℝ)}
    (hK : (univ : Set ℝ).Definable Language.ring K)
    (hBox : (univ : Set ℝ).Definable Language.ring Box)
    (hFull : (univ : Set ℝ).Definable Language.ring Full) :
    let R := boxCertificateRelation K Box Full
    let A := projectionDomain R
    (∃ S D : ℕ, ∀ p : param → ℝ, ∃ B : Finset (MvPolynomial point ℝ), B.card ≤ S ∧
      (∀ q ∈ B, q.totalDegree ≤ D) ∧ PolynomialSignDetermined B (projectionFiber A p)) ∧
    (∃ choice : A → (witness → ℝ), Measurable choice ∧ ∀ p : A, Sum.elim p.val (choice p) ∈ R) := by
  dsimp only
  have hR := boxCertificateRelation_definable hK hBox hFull
  have hS := hQE.finite_sign_description (boxCertificateRelation K Box Full) hR
  have hA0 : (univ : Set ℝ).Definable Language.ring (projectionDomain (boxCertificateRelation K Box Full)) :=
    realDefinable_exists (α := param ⊕ point) (β := witness) hR
  have hA : HasPolynomialSignDescription (projectionDomain (boxCertificateRelation K Box Full)) :=
    hQE.finite_sign_description _ hA0
  exact ⟨hasPolynomialSignDescription_uniform_fiber_sign_format hA,
    published_semialgebraic_borel_selection hQE hHardt _ hS⟩

def originalCertificateRootData (H : ℝ) (r B γ : ℝ) : Prop :=
  r*γ=0 ∧ |r|≤H ∧ |B|≤H ∧ |γ|≤H ∧ 1≤H^2*B^2

def originalCertificateBoxIndex {α : Type*} (s t radius : α) : Set (α → ℝ) :=
  {v | |v s|≤v radius ∧ |v t|≤v radius}

theorem originalCertificateBoxIndex_definable {α : Type*} [Finite α] (s t radius : α) :
    (univ : Set ℝ).Definable Language.ring (originalCertificateBoxIndex s t radius) := by
  have h₁ := realPolynomial_le_definable (MvPolynomial.X s) (MvPolynomial.X radius : MvPolynomial α ℝ)
  have h₂ := realPolynomial_le_definable (-MvPolynomial.X s) (MvPolynomial.X radius : MvPolynomial α ℝ)
  have h₃ := realPolynomial_le_definable (MvPolynomial.X t) (MvPolynomial.X radius : MvPolynomial α ℝ)
  have h₄ := realPolynomial_le_definable (-MvPolynomial.X t) (MvPolynomial.X radius : MvPolynomial α ℝ)
  convert (h₁.inter h₂).inter (h₃.inter h₄) using 1
  ext v
  simp only [originalCertificateBoxIndex, mem_setOf_eq, mem_inter_iff, MvPolynomial.eval_X, map_neg]
  simp only [abs_eq_max_neg, max_le_iff]

end PaperI.FullParentCore
