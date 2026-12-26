import TagFrame
import ThinNullFiber

/-! Fixed scalar fields for the original null family. The ordinary graph,
the corridor graph and the cap graph use distinct coordinate orders.
The coefficient projection is unchanged when scalar parameters vary. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set FirstOrder BoundedCharacteristic ThinSource CommonNullAssignment ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {k n : ℕ}

def tagField {σ : Type} (S : Palette k n) (c : Fin S.u → Option (Fin S.v))
    (i : Fin 6) (v : NullScalarParameters k σ → ℝ) (p : Plane) : ℝ :=
  tagFrame (S.data (v ∘ Sum.inl)) c p i

def tagGraph (σ : Type) (S : Palette k n) (c : Fin S.u → Option (Fin S.v))
    (i : Fin 6) : Set ((NullScalarParameters k σ ⊕ Fin 3) → ℝ) :=
  {v | v (.inr 2) = tagField S c i (v ∘ Sum.inl) (v (.inr 0),v (.inr 1))}

theorem tagGraph_definable (σ : Type) [Finite σ] (S : Palette k n)
    (c : Fin S.u → Option (Fin S.v)) (i : Fin 6) :
    NullDefinable (tagGraph σ S c i) :=
  tagFrame_definable S c i (α:=NullScalarParameters k σ ⊕ Fin 3)
    (Sum.inl ∘ Sum.inl) (.inr 0) (.inr 1) (.inr 2)

theorem tagGraph_exact {σ : Type} (S : Palette k n) (c : Fin S.u → Option (Fin S.v))
    (i : Fin 6) (p : NullScalarParameters k σ → ℝ) (E : Set Plane) :
    GoodStrips.RealizesOn (tagGraph σ S c i) p (tagField S c i p) E := by
  intro q _ t
  exact Iff.rfl

theorem tagField_format (σ : Type) [Finite σ] (S : Palette k n)
    (c : Fin S.u → Option (Fin S.v)) (i : Fin 6) (hQE : PublishedRealSemialgebraicity) :
    HasPolynomialSignDescription (CorridorBands.fieldGraph (tagField (σ:=σ) S c i)) :=
  hQE.finite_sign_description _ (tagFrame_definable S c i
    (α:=NullScalarParameters k σ ⊕ Fin 3) (Sum.inl ∘ Sum.inl) (.inr 1) (.inr 0) (.inr 2))

theorem tagField_cap {σ : Type} [Finite σ] (S : Palette k n) (c : Fin S.u → Option (Fin S.v))
    (i : Fin 6) {E : SideGraph (NullScalarParameters k σ)} (hE : NullDefinable E) :
    NullDefinable (selectedFunctionGraph (capOrderedCell E) (fun x => fun _ : Unit =>
      tagField S c i (x ∘ Sum.inl) (ShortProjectionCaps.planarPoint (x ∘ Sum.inr)))) := by
  let α := NullScalarParameters k σ ⊕ Fin 2
  have h₁ := (capOrderedCell_definable hE).preimage_comp (Sum.inl : α → α ⊕ Unit)
  have h₂ := tagFrame_definable S c i (α:=α ⊕ Unit) (Sum.inl ∘ Sum.inl ∘ Sum.inl)
    (.inl (.inr 0)) (.inl (.inr 1)) (.inr ())
  unfold NullDefinable
  convert h₁.inter h₂ using 1
  ext x
  exact ⟨fun h => ⟨h.1,(congrFun h.2 ()).symm⟩,
    fun h => ⟨h.1,funext fun _ => h.2.symm⟩⟩

#print axioms tagField_cap
end PaperI.FullParentCore.Planar
