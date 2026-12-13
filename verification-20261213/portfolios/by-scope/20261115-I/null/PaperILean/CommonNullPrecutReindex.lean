import PaperILean.CommonNullReferenceSlot
import PaperILean.CommonNullPrecutFormats

/-! Write the original scale-box parameter in its fixed slot without
changing any of the complete parent coefficients. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder
open PaperI.BoundedCharacteristic PaperI.GoodStrips PaperI.ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

private def precutAssociation {k : ℕ} {σ : Type} :
    NullScalarParameters k σ ⊕ Unit → NullScalarParameters k (σ ⊕ Unit)
  | .inl (.inl i) => .inl i
  | .inl (.inr i) => .inr (.inl i)
  | .inr i => .inr (.inr i)

def precutFieldReindex {k : ℕ} {σ β : Type} (F : Set (((NullScalarParameters k σ ⊕ Unit) ⊕ β) → ℝ)) :
    Set ((NullScalarParameters k (σ ⊕ Unit) ⊕ β) → ℝ) :=
  {u | u ∘ Sum.map precutAssociation id ∈ F}

def precutSideReindex {k : ℕ} {σ : Type} (F : SideGraph (NullScalarParameters k σ ⊕ Unit)) :
    SideGraph (NullScalarParameters k (σ ⊕ Unit)) :=
  {u | u ∘ Sum.map (Sum.map precutAssociation id) id ∈ F}

theorem precutFieldReindex_definable {k : ℕ} {σ β : Type}
    {F : Set (((NullScalarParameters k σ ⊕ Unit) ⊕ β) → ℝ)} (hF : RD F) :
    RD (precutFieldReindex F) := hF.preimage_comp _

theorem precutSideReindex_definable {k : ℕ} {σ : Type}
    {F : SideGraph (NullScalarParameters k σ ⊕ Unit)} (hF : RD F) :
    RD (precutSideReindex F) := hF.preimage_comp _

theorem precutFieldReindex_read {k : ℕ} {σ β : Type}
    (p : NullScalarParameters k σ → ℝ) (T : ℝ) (q : β → ℝ)
    (F : Set (((NullScalarParameters k σ ⊕ Unit) ⊕ β) → ℝ)) :
    Sum.elim (nullReferenceParameters p T) q ∈ precutFieldReindex F ↔
      Sum.elim (Sum.elim p (fun _ : Unit => T)) q ∈ F := by
  have he : Sum.elim (nullReferenceParameters p T) q ∘ Sum.map precutAssociation id =
      Sum.elim (Sum.elim p (fun _ : Unit => T)) q := by
    funext i
    rcases i with ((i | i) | i) | i <;> rfl
  change (_ ∘ Sum.map precutAssociation id)∈F ↔ _
  rw [he]

theorem precutSideReindex_read {k : ℕ} {σ : Type}
    {F : SideGraph (NullScalarParameters k σ ⊕ Unit)}
    {p : NullScalarParameters k σ → ℝ} {T a b : ℝ} {f : ℝ → ℝ}
    (hF : SideReadout F (Sum.elim p (fun _ : Unit => T)) f a b) :
    SideReadout (precutSideReindex F) (nullReferenceParameters p T) f a b := by
  intro x hx y
  have he : Sum.elim (Sum.elim (nullReferenceParameters p T) (fun _ : Unit => x)) (fun _ : Unit => y) ∘
      Sum.map (Sum.map precutAssociation id) id =
      Sum.elim (Sum.elim (Sum.elim p (fun _ : Unit => T)) (fun _ : Unit => x)) (fun _ : Unit => y) := by
    funext i
    rcases i with (((i | i) | i) | i) | i <;> rfl
  change (_ ∘ Sum.map (Sum.map precutAssociation id) id)∈F ↔ _
  rw [he]
  exact hF x hx y

end

end PaperI.CommonNullAssignment
