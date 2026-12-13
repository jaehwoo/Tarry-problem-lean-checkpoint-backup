import PaperILean.CorridorBandUniformPartition

/-! A synthetic height/width parameter for bounded slices. No condition at
inadmissible parameter values is imposed on the original family. -/

namespace PaperI.CorridorBands

open Set FirstOrder MeasureTheory
open PaperI.BoundedCharacteristic
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

def scaleBoxFamily {α : Type*} (A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)) :
    Set ((((α ⊕ Unit) ⊕ Unit) ⊕ Unit) → ℝ) :=
  {v | Sum.elim (Sum.elim (fun i => v (Sum.inl (Sum.inl (Sum.inl i))))
      (fun _ : Unit => v (Sum.inl (Sum.inr ())))) (fun _ => v (Sum.inr ())) ∈ A ∧
    |v (Sum.inr ())| ≤ v (Sum.inl (Sum.inl (Sum.inr ()))) ∧
    |v (Sum.inl (Sum.inr ()))| ≤ v (Sum.inl (Sum.inl (Sum.inr ())))}

theorem scaleBoxFamily_definable {α : Type*} [Finite α]
    {A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)} (hA : RD A) : RD (scaleBoxFamily A) := by
  let β := (((α ⊕ Unit) ⊕ Unit) ⊕ Unit)
  let e : (α ⊕ Unit) ⊕ Unit → β :=
    Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)) Sum.inr
  let y : β := Sum.inr ()
  let z : β := Sum.inl (Sum.inr ())
  let B : β := Sum.inl (Sum.inl (Sum.inr ()))
  have hd (i : β) : RD {v : β → ℝ | |v i| ≤ v B} := by
    let I := MvPolynomial.X i (R := ℝ)
    let V := MvPolynomial.X B (R := ℝ)
    convert (realPolynomial_le_definable I V).inter (realPolynomial_le_definable (-I) V) using 1
    ext v
    simp only [mem_setOf_eq,mem_inter_iff,I,V,map_neg,MvPolynomial.eval_X,abs_le]
    constructor <;> rintro ⟨hx,hy⟩ <;> constructor <;> linarith
  have h := (hA.preimage_comp e).inter ((hd y).inter (hd z))
  convert h using 1
  ext v
  have he : v ∘ e = Sum.elim (Sum.elim (fun i => v (Sum.inl (Sum.inl (Sum.inl i))))
      (fun _ : Unit => v (Sum.inl (Sum.inr ())))) (fun _ => v (Sum.inr ())) := by
    funext x
    rcases x with (a | u) | u
    · rfl
    · cases u
      rfl
    · cases u
      rfl
  simp only [scaleBoxFamily,mem_setOf_eq,mem_preimage,mem_inter_iff,y,z,B,he]
  rfl

def enlargeField {α : Type*} (d : (α → ℝ) → Plane → ℝ) : ((α ⊕ Unit) → ℝ) → Plane → ℝ :=
  fun p => d (p ∘ Sum.inl)

theorem enlargeFieldGraph_definable {α : Type*} {d : (α → ℝ) → Plane → ℝ}
    (hd : RD (fieldGraph d)) : RD (fieldGraph (enlargeField d)) := by
  let e : α ⊕ Fin 3 → (α ⊕ Unit) ⊕ Fin 3 := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  exact hd.preimage_comp e

theorem scaleBoxFamily_bounded {α : Type*} (A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ))
    (p : (α ⊕ Unit) → ℝ) : ∃ T : ℝ, ∀ q ∈ planeFiber (scaleBoxFamily A) p,
      |q.1| ≤ T ∧ |q.2| ≤ T := by
  exact ⟨p (Sum.inr ()), fun _ h => h.2⟩

theorem scaleBoxFamily_realize {α : Type*} (A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ))
    (p : α → ℝ) (T : ℝ) (hb : ∀ q ∈ planeFiber A p, |q.1| ≤ T ∧ |q.2| ≤ T) :
    planeFiber (scaleBoxFamily A) (Sum.elim p (fun _ : Unit => T)) = planeFiber A p := by
  ext q
  change (q ∈ planeFiber A p ∧ |q.1| ≤ T ∧ |q.2| ≤ T) ↔ q ∈ planeFiber A p
  exact ⟨fun h => h.1,fun h => ⟨h,hb q h⟩⟩

/-- Joint Borel partition of the original bounded core, with no global
boundedness premise on off-domain sections of the coefficient family. -/
theorem scale_box_uniform_band_partition (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedPiecewiseNashExtensions) {α : Type} [Fintype α]
    (A : Set (((α ⊕ Unit) ⊕ Unit) → ℝ)) (hA : HasPolynomialSignDescription A)
    (d : (α → ℝ) → Plane → ℝ) (hD : HasPolynomialSignDescription (fieldGraph d))
    (C₀ k : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P τ c CP T : ℝ),
      1 ≤ P → 1 ≤ τ → 0 < c → c ≤ 1/4 → 2 ≤ CP → 2 ≤ T → c⁻¹+CP ≤ P^k →
      ∃ B : JointBandTemplate (α ⊕ Unit), (B.count : ℝ) ≤ K * (P*(1+Real.log T))^2 ∧
        ∀ (p : α → ℝ) (U : ℝ) (E : Set Plane), 0 ≤ U →
          (∀ q ∈ planeFiber A p, |q.1| ≤ T ∧ |q.2| ≤ T) →
          closure (planeFiber A p) ⊆ E → ContinuousOn (d p) E →
          (∀ q ∈ closure (planeFiber A p), |d p q| ≤ T) →
          (∀ q ∈ planeFiber A p, ∃ u : ℝ, HasDerivAt (fun t => d p (t,q.2)) u q.1 ∧ |u| ≤ U) →
          JointBandCertification B (Sum.elim p (fun _ => T))
            (planeFiber A p) E (d p) (widthCutoff P τ C₀) c CP τ T U := by
  obtain ⟨K,hK,h⟩ := published_uniform_band_partition hCell hHardt hQE hNash (scaleBoxFamily A)
    (hQE.finite_sign_description _ (scaleBoxFamily_definable (hasPolynomialSignDescription_definable hA)))
    (enlargeField d) (enlargeFieldGraph_definable (hasPolynomialSignDescription_definable hD))
    (scaleBoxFamily_bounded A) C₀ k hC₀
  refine ⟨K,hK,?_⟩
  intro P τ c CP T hP hτ hc hc' hCP hT hk
  obtain ⟨B,hB,hP⟩ := h P τ c CP T hP hτ hc hc' hCP hT hk
  refine ⟨B,hB,?_⟩
  intro p U E hU hxy hClosure hCont hD0 hDeriv
  have he := scaleBoxFamily_realize A p T hxy
  have hfield : enlargeField d (Sum.elim p (fun _ : Unit => T)) = d p := rfl
  have hp := hP (Sum.elim p (fun _ : Unit => T)) U E hU
  rw [he,hfield] at hp
  exact hp hxy hClosure hCont hD0 hDeriv

end

end PaperI.CorridorBands
