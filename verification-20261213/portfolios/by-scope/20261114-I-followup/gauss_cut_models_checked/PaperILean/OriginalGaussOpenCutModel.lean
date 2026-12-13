import PaperILean.OriginalGaussMonotoneTaggedGraph

/-! The interval endpoints of a bounded thin CAD cell can be included as real
parameters by testing its exact longitudinal projection. Point fibers keep
separate tags. Both alternatives use the actual planar support. -/
noncomputable section
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

def originalGaussLongitudinalProjection {α : Type} (S : Set ((α ⊕ Fin 2) → ℝ)) (d : Fin 2) :
    Set ((α ⊕ Unit) → ℝ) :=
  {x | ∃ a : OriginalGaussPlane, Sum.elim (x ∘ Sum.inl) a ∈ S ∧ a d = x (.inr ())}

theorem originalGaussLongitudinalProjection_definable {α : Type} [Finite α]
    {S : Set ((α ⊕ Fin 2) → ℝ)} (d : Fin 2)
    (hS : (univ : Set ℝ).Definable Language.ring S) :
    (univ : Set ℝ).Definable Language.ring (originalGaussLongitudinalProjection S d) := by
  let U := (α ⊕ Unit) ⊕ Fin 2
  let i : α ⊕ Fin 2 → U := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hr := realPolynomial_zero_definable
    (MvPolynomial.X (.inr d : U) - MvPolynomial.X (.inl (.inr ())))
  convert realDefinable_exists ((hS.preimage_comp i).inter hr) using 1
  ext x
  have hi (a : OriginalGaussPlane) : Sum.elim x a ∘ i = Sum.elim (x ∘ Sum.inl) a := by
    funext j
    cases j <;> rfl
  change (∃ a : OriginalGaussPlane, Sum.elim (x ∘ Sum.inl) a ∈ S ∧ a d=x (.inr ())) ↔
    ∃ a : OriginalGaussPlane, (Sum.elim x a ∘ i) ∈ S ∧ _
  simp only [hi,map_sub,MvPolynomial.eval_X,Set.mem_setOf_eq,Sum.elim_inr,Sum.elim_inl,sub_eq_zero]
  rfl

def originalGaussOpenCutModel {α : Type} (D : Set ((α ⊕ Unit) → ℝ)) :
    Set ((α ⊕ Fin 2) → ℝ) :=
  {p | p (.inr 0) < p (.inr 1) ∧
    scalarProjectionFiber D (p ∘ Sum.inl) = Ioo (p (.inr 0)) (p (.inr 1))}

theorem originalGaussOpenCutModel_definable {α : Type} [Finite α]
    {D : Set ((α ⊕ Unit) → ℝ)} (hD : (univ : Set ℝ).Definable Language.ring D) :
    (univ : Set ℝ).Definable Language.ring (originalGaussOpenCutModel D) := by
  let V := α ⊕ Fin 2
  let U := V ⊕ Unit
  let i : α ⊕ Unit → U := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let A := hD.preimage_comp i
  have hI := (realPolynomial_lt_definable (MvPolynomial.X (.inl (.inr 0) : U))
    (MvPolynomial.X (.inr ()))).inter (realPolynomial_lt_definable (MvPolynomial.X (.inr () : U))
      (MvPolynomial.X (.inl (.inr 1))))
  have hEq := (A.compl.union hI).inter (hI.compl.union A)
  have hab := realPolynomial_lt_definable (MvPolynomial.X (.inr 0 : V)) (MvPolynomial.X (.inr 1))
  convert hab.inter (realDefinable_forall hEq) using 1
  ext p
  have hi (x : Unit → ℝ) : Sum.elim p x ∘ i = Sum.elim (p ∘ Sum.inl) (fun _ => x ()) := by
    funext j
    rcases j with j | ⟨⟩ <;> rfl
  change (_ < _ ∧ _) ↔ _ ∧ ∀ x : Unit → ℝ, _
  simp only [mem_inter_iff,mem_setOf_eq,mem_union,mem_preimage, mem_compl_iff,hi,
    MvPolynomial.eval_X,Sum.elim_inl,Sum.elim_inr]
  apply and_congr_right
  intro _
  rw [Set.ext_iff]
  change (∀ t : ℝ, t ∈ scalarProjectionFiber D (p ∘ Sum.inl) ↔ t ∈ Ioo (p (.inr 0)) (p (.inr 1))) ↔ _
  constructor
  · intro h x
    have hx := h (x ())
    change (Sum.elim (p ∘ Sum.inl) (fun _ => x ()) ∈ D) ↔ _ ∧ _ at hx
    exact ⟨by tauto,by tauto⟩
  · intro h t
    have ht := h (fun _ => t)
    change (Sum.elim (p ∘ Sum.inl) (fun _ => t) ∈ D) ↔ _ ∧ _
    tauto

theorem originalGauss_cut_model_actual_projection {α : Type}
    (S : Set ((α ⊕ Fin 2) → ℝ)) (d : Fin 2) (p : α → ℝ) :
    scalarProjectionFiber (originalGaussLongitudinalProjection S d) p =
      (fun x : OriginalGaussPlane => x d) '' projectionFiber S p := by
  ext t
  rfl

theorem originalGauss_bounded_scalar_cell {I : Set ℝ}
    (hI : IsScalarCylindricalCell I) (hB : ∀ x ∈ I, |x| ≤ T) :
    (∃ t, I = {t}) ∨ ∃ a b, a < b ∧ I = Ioo a b := by
  rcases hI with ⟨t,rfl⟩ | ⟨a,b,hab,rfl⟩ | ⟨a,rfl⟩ | ⟨b,rfl⟩ | rfl
  · exact Or.inl ⟨t,rfl⟩
  · exact Or.inr ⟨a,b,hab,rfl⟩
  · have hm : max a T+1 ∈ Ioi a := by
      change a < max a T+1
      linarith only [le_max_left a T]
    have h := hB (max a T+1) hm
    have h' := le_abs_self (max a T+1)
    linarith only [h,h',le_max_right a T]
  · have hm : min b (-T)-1 ∈ Iio b := by
      change min b (-T)-1 < b
      linarith only [min_le_left b (-T)]
    have h := hB (min b (-T)-1) hm
    have h' := neg_le_abs (min b (-T)-1)
    linarith only [h,h',min_le_right b (-T)]
  · have h := hB (T+1) (mem_univ _)
    have h' := le_abs_self (T+1)
    linarith only [h,h']

end PaperI
