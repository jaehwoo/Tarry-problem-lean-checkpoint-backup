import Tagged

/-! The height and label determine a single frame over every point of a
colored box. Zero extension across empty fibers gives a total function.
No smoothness is inferred on the extra points of its domain. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set FirstOrder BoundedCharacteristic ThinSource MvPolynomial
open scoped Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing
variable {J K ι : Type} [TopologicalSpace K] [DiscreteTopology K]

def tagFrame (H : Horizontal J K) (c : J → Option K) (p : Plane) : Frame :=
  if h : ∃ g, Tagged H c g ∧ tangentPoint g = p then h.choose else 0

variable {H : Horizontal J K} {c : J → Option K} {p : Plane} {g : Frame} {R : ℝ}

theorem tagFrame_eq (hg : Tagged H c g) (hp : tangentPoint g = p) :
    tagFrame H c p = g := by
  have h : ∃ f, Tagged H c f ∧ tangentPoint f = p := ⟨g,hg,hp⟩
  rw [tagFrame,dif_pos h]
  exact tagged_inj h.choose_spec.1 hg (h.choose_spec.2.trans hp.symm)

theorem tagFrame_on_box (B : Box H R) {p : Plane} (hp : p ∈ B.domain) :
    tagFrame H B.color p = B.sectionAt p :=
  tagFrame_eq (B.tagged hp) (B.projects p hp)

theorem tagFrame_on_outer (B : ι → Box H R) (c : J → Option K) :
    EqOn (tagFrame H c) (glued B c) (outer B c) := by
  rintro q ⟨i,hi,hq⟩
  rw [on_box B c hi hq,← hi]
  exact tagFrame_on_box (B i) hq

theorem tagFrame_iff (H : Horizontal J K) (c : J → Option K) (p : Plane)
    (i : Fin 6) (t : ℝ) :
    t = tagFrame H c p i ↔
      (∃ f, Tagged H c f ∧ tangentPoint f = p ∧ t = f i) ∨
      (¬∃ f, Tagged H c f ∧ tangentPoint f = p) ∧ t = 0 := by
  constructor
  · intro ht
    by_cases h : ∃ f, Tagged H c f ∧ tangentPoint f = p
    · obtain ⟨f,hf,hp⟩ := h
      rw [tagFrame_eq hf hp] at ht
      exact Or.inl ⟨f,hf,hp,ht⟩
    · rw [tagFrame,dif_neg h] at ht
      exact Or.inr ⟨h,ht⟩
  · rintro (⟨f,hf,hp,ht⟩|⟨h,ht⟩)
    · rw [tagFrame_eq hf hp]
      exact ht
    · rw [tagFrame,dif_neg h]
      exact ht

theorem tagFrame_definable {k n : ℕ} (S : Palette k n) (c : Fin S.u → Option (Fin S.v))
    (i : Fin 6) {α : Type} [Finite α] (F : MonomialIndex k → α) (y z t : α) :
    (univ : Set ℝ).Definable Language.ring
      {v : α → ℝ | v t = tagFrame (S.data (v ∘ F)) c (v y,v z) i} := by
  let f : MonomialIndex k ⊕ Fin 6 → α ⊕ Fin 6 := Sum.elim (Sum.inl ∘ F) Sum.inr
  let A := {w : (α ⊕ Fin 6) → ℝ |
    Tagged (S.data (w ∘ Sum.inl ∘ F)) c (w ∘ Sum.inr) ∧
    tangentPoint (w ∘ Sum.inr) = (w (.inl y),w (.inl z))}
  have eq (a b : α ⊕ Fin 6) :
      (univ : Set ℝ).Definable Language.ring {w : (α ⊕ Fin 6) → ℝ | w a = w b} := by
    simpa only [eval_X] using
      (realPolynomial_eq_definable (X a) (X b))
  have hA : (univ : Set ℝ).Definable Language.ring A := by
    have hu := (tagged_definable S c).preimage_comp f
    convert hu.inter ((eq (.inr 4) (.inl y)).inter (eq (.inr 5) (.inl z))) using 1
    ext w
    exact ⟨fun h => ⟨h.1,congrArg Prod.fst h.2,congrArg Prod.snd h.2⟩,
      fun h => ⟨h.1,Prod.ext h.2.1 h.2.2⟩⟩
  have ht : (univ : Set ℝ).Definable Language.ring {v : α → ℝ | v t = 0} := by
    simpa only [eval_X] using (realPolynomial_zero_definable (X t))
  have h₁ := realDefinable_exists (hA.inter (eq (.inl t) (.inr i)))
  have h₂ := (realDefinable_exists hA).compl.inter ht
  convert h₁.union h₂ using 1
  ext v
  rw [mem_setOf_eq,tagFrame_iff]
  exact ⟨fun h => h.imp (fun ⟨g,hg,hp,hv⟩ => ⟨g,⟨hg,hp⟩,hv⟩) id,
    fun h => h.imp (fun ⟨g,⟨hg,hp⟩,hv⟩ => ⟨g,hg,hp,hv⟩) id⟩

#print axioms tagFrame
#print axioms tagFrame_eq
#print axioms tagFrame_on_box
#print axioms tagFrame_on_outer
#print axioms tagFrame_iff
#print axioms tagFrame_definable
end PaperI.FullParentCore.Planar
