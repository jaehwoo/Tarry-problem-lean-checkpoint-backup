import BoxLogic
import BoxTest
import BoxUnique

/-! A joint ring formula for the entire model box, with the radius,
center, shear and polynomial coefficients left free. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set FirstOrder BoundedCharacteristic ThinSource
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
variable {k n : ℕ} (S : Palette k n) (c : Fin S.u → Option (Fin S.v))

namespace Formula
variable {α : Type} [Finite α] (f : MonomialIndex k → α) (a : Fin 6 → α)
    (γ R : α)

omit [Finite α] in
theorem tagged (g : Fin 6 → α) :
    Formula fun x => Tagged (S.data (x ∘ f)) c (x ∘ g) :=
  (tagged_definable S c).preimage_comp (Sum.elim f g)

omit [Finite α] in
theorem band (j : Fin S.u) (z : α) : Formula fun x => x z ∈ (S.data (x ∘ f)).band j := by
  obtain ⟨U,hU,hu⟩ := S.bands j
  have h := (hasPolynomialSignDescription_definable hU).preimage_comp (Sum.elim f (fun _ => z))
  unfold Formula
  convert h using 1
  ext x
  have he : x ∘ Sum.elim f (fun _ : Unit => z) = atHeight (x ∘ f) (x z) := by
    funext i
    cases i <;> rfl
  simp only [mem_setOf_eq,mem_preimage,he,hu]

theorem passes (g : Fin 6 → α) :
    Formula fun x => Passes (S.data (x ∘ f)) c (x ∘ a) (x γ) (x R) (x ∘ g) :=
  (tagged S c f g).conj (inside a γ R (g 4) (g 5))

theorem compareNear (g : Fin 6 → α) (ε δ : α) :
    Formula fun x => ∀ h : Frame, Passes (S.data (x ∘ f)) c (x ∘ a) (x γ) (x R) h →
      dist (tangentPoint h) (tangentPoint (x ∘ g)) < x δ → dist h (x ∘ g) < x ε := by
  apply Formula.all
  exact (passes S c (Sum.inl ∘ f) (Sum.inl ∘ a) (.inl γ) (.inl R) Sum.inr).imp
    ((planeNear (α:=α ⊕ Fin 6) (.inr 4) (.inr 5) (.inl (g 4)) (.inl (g 5)) (.inl δ)).imp
    (frameNear Sum.inr (Sum.inl ∘ g) (.inl ε)))

theorem across :
    Formula fun x => Across (S.data (x ∘ f)) c (x ∘ a) (x γ) (x R) := by
  unfold Across
  apply Formula.all
  apply (passes S c (Sum.inl ∘ f) (Sum.inl ∘ a) (.inl γ) (.inl R) Sum.inr).imp
  apply Formula.every
  apply (pos (α:=(α ⊕ Fin 6) ⊕ Unit) (.inr ())).imp
  apply Formula.scalar
  apply (pos (α:=((α ⊕ Fin 6) ⊕ Unit) ⊕ Unit) (.inr ())).conj
  let lift : α → ((α ⊕ Fin 6) ⊕ Unit) ⊕ Unit := fun i => .inl (.inl (.inl i))
  exact compareNear S c (lift ∘ f) (lift ∘ a) (lift γ) (lift R)
    (fun i => .inl (.inl (.inr i))) (.inl (.inr ())) (.inr ())

theorem projects (y z : α) :
    Formula fun x => ∃ g : Frame, Tagged (S.data (x ∘ f)) c g ∧ g 4 = x y ∧ g 5 = x z := by
  classical
  -- The finite ambient coordinate set is used for existential projection.
  apply Formula.ex
  exact (tagged S c (Sum.inl ∘ f) Sum.inr).conj
    ((equal (α:=α ⊕ Fin 6) (.inr 4) (.inl y)).conj (equal (α:=α ⊕ Fin 6) (.inr 5) (.inl z)))

theorem test :
    Formula fun x => BoxTest (S.data (x ∘ f)) c (x ∘ a) (x γ) (x R) := by
  unfold BoxTest
  refine (pos R).conj ((tagged S c f a).conj (Formula.conj ?_
    (Formula.conj ?_ (across S c f a γ R))))
  · apply Formula.every
    apply Formula.every
    let lift : α → (α ⊕ Unit) ⊕ Unit := fun i => .inl (.inl i)
    exact (inside (lift ∘ a) (lift γ) (lift R) (.inl (.inr ())) (.inr ())).imp
      (projects S c (lift ∘ f) (.inl (.inr ())) (.inr ()))
  · apply Formula.each
    intro j
    apply Formula.scalar
    apply Formula.scalar
    let lift : α → (α ⊕ Unit) ⊕ Unit := fun i => .inl (.inl i)
    exact (inside (lift ∘ a) (lift γ) (lift R) (.inl (.inr ())) (.inr ())).conj
      (band S (lift ∘ f) j.val (.inr ()))

#print axioms test
end Formula

theorem Box.recognized {F : CoefficientSpace k} {R : ℝ} (B : Box (S.data F) R)
    (hn : 1 ≤ n) (hR : 0 < R) :
    BoxTest (S.data F) c B.anchor B.gamma R ↔ B.color = c := by
  constructor
  · intro ht
    obtain ⟨C,ha,hg,hc⟩ := ht.realize
    exact ((Box.same_model S B C hn hR ha.symm hg.symm).2.trans hc)
  · rintro rfl
    exact B.test hR

#print axioms Box.recognized
end PaperI.FullParentCore.Planar
