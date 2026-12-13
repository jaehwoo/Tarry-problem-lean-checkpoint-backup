import PaperILean.OriginalHaarOrbitPolynomial
import PaperILean.OriginalFullParentCoreFormula

/-! The full coefficient vector of one fixed original phase is pulled back
by the same varying affine frame as the root and physical data. Its entire
joint family is polynomial in both the coefficients and the frame. -/

noncomputable section
namespace PaperI.FullParentCore
open Set FirstOrder
open scoped BigOperators Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def jointOrbitPolynomial {k : ℕ} (α : MonomialIndex k) : MvPolynomial (MonomialIndex k ⊕ Fin 6) ℝ :=
  ∑ β : MonomialIndex k, MvPolynomial.X (Sum.inl β) * MvPolynomial.rename Sum.inr
      (OriginalHaarOrbitPolynomial.orbitPolynomial (Pi.single β 1) α)

theorem jointOrbitPolynomial_eval {k : ℕ} (F : CoefficientSpace k) (g : Fin 6 → ℝ)
    (α : MonomialIndex k) : MvPolynomial.eval (Sum.elim F g) (jointOrbitPolynomial α) =
      originalUpperCoefficientPullback F g α := by
  classical
  let L := affineCoefficientMap k ![g 2,g 4,g 5] (originalUpperLinearMatrix g)
  have hF : (∑ β : MonomialIndex k, F β • (Pi.single β (1 : ℝ) : CoefficientSpace k)) = F := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,eq_comm]
  change _ = L F α
  conv_rhs => rw [← hF]
  simp [jointOrbitPolynomial,MvPolynomial.eval_sum,MvPolynomial.eval_rename,Function.comp_def,
    OriginalHaarOrbitPolynomial.orbitPolynomial_eval,originalUpperCoefficientPullback,L,Finset.sum_apply]

theorem realPolynomial_eq_definable {α : Type*} (p q : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {x : α → ℝ | MvPolynomial.eval x p = MvPolynomial.eval x q} := by
  simpa only [map_sub,sub_eq_zero] using realPolynomial_zero_definable (p-q)

theorem realPolynomial_lt_definable {α : Type*} [Finite α] (p q : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {x : α → ℝ | MvPolynomial.eval x p < MvPolynomial.eval x q} := by
  simpa only [Set.compl_setOf,not_le] using (realPolynomial_le_definable q p).compl

theorem polynomialMap_preimage_definable {α β : Type*} [Finite α] [Finite β]
    (P : β → MvPolynomial α ℝ) {S : Set (β → ℝ)} (hS : (univ : Set ℝ).Definable Language.ring S) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ | (fun i => MvPolynomial.eval v (P i)) ∈ S} := by
  let e : β → α ⊕ β := Sum.inr
  let R := {v : (α ⊕ β) → ℝ | ∀ i : β, v (Sum.inr i) = MvPolynomial.eval (v ∘ Sum.inl) (P i)}
  have hR : (univ : Set ℝ).Definable Language.ring R := by
    letI : Fintype β := Fintype.ofFinite β
    apply realDefinable_finite_all
    intro i
    simpa only [MvPolynomial.eval_X,MvPolynomial.eval_rename] using
      realPolynomial_eq_definable (MvPolynomial.X (Sum.inr i)) (MvPolynomial.rename Sum.inl (P i))
  have h := realDefinable_exists ((hS.preimage_comp e).inter hR)
  convert h using 1
  ext v
  constructor
  · intro hv
    exact ⟨fun i => MvPolynomial.eval v (P i),hv,fun _ => rfl⟩
  · rintro ⟨w,hw,hvw⟩
    have he : w = fun i => MvPolynomial.eval v (P i) := funext hvw
    simpa only [he] using hw

end PaperI.FullParentCore
