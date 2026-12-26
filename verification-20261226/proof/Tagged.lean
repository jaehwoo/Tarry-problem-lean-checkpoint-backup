import RegularPlanar
import ThinGaussGlue

/-! I909 and I922–927. Membership in a fixed color is imposed at every
band containing a frame's actual height, singleton bands included.
A missed band carries no restriction at that point. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set FirstOrder BoundedCharacteristic ThinSource
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {J K : Type} [TopologicalSpace K] [DiscreteTopology K]

def Tagged (H : Horizontal J K) (c : J → Option K) (g : Frame) : Prop :=
  g ∈ H.regular ∧ ∀ j, g 5 ∈ H.band j → c j = some (H.idx j g)

variable {H : Horizontal J K} {c : J → Option K} {g h : Frame} {R : ℝ}

theorem tagged_inj (hg : Tagged H c g) (hh : Tagged H c h)
    (hp : tangentPoint g = tangentPoint h) : g = h := by
  obtain ⟨j,hj⟩ := H.cover _ hg.1
  have h5 : g 5 = h 5 := congrArg Prod.snd hp
  exact H.injective j g h hg.1 hh.1 hj hp
    (Option.some.inj ((hg.2 j hj).symm.trans (hh.2 j (h5 ▸ hj))))

theorem Box.tagged (B : Box H R) {p : Plane} (hp : p ∈ B.domain) :
    Tagged H B.color (B.sectionAt p) := by
  refine ⟨B.regular hp,fun j hj => B.color_spec j ⟨hp,?_⟩⟩
  have hp5 : B.sectionAt p 5 = p.2 := congrArg Prod.snd (B.projects p hp)
  exact hp5 ▸ hj

variable {k n : ℕ}

theorem tagged_definable (S : Palette k n) (c : Fin S.u → Option (Fin S.v)) :
    (univ : Set ℝ).Definable Language.ring
      {v : (MonomialIndex k ⊕ Fin 6) → ℝ | Tagged (S.data (v ∘ Sum.inl)) c (v ∘ Sum.inr)} := by
  let α := MonomialIndex k ⊕ Fin 6
  let z : MonomialIndex k ⊕ Unit → α := Sum.elim Sum.inl (fun _ => Sum.inr 5)
  let f : Coords k → α := Sum.elim z Sum.inr
  let A := {v : α → ℝ | v ∘ Sum.inr ∈ (S.data (v ∘ Sum.inl)).regular}
  have hz (v : α → ℝ) : v ∘ z = atHeight (v ∘ Sum.inl) (v (Sum.inr 5)) := by
    funext i
    cases i <;> rfl
  have hf (v : α → ℝ) :
      v ∘ f = Sum.elim (atHeight (v ∘ Sum.inl) (v (Sum.inr 5))) (v ∘ Sum.inr) := by
    funext i
    cases i with
    | inl j => exact congrFun (hz v) j
    | inr _ => rfl
  have hA : (univ : Set ℝ).Definable Language.ring A := by
    convert (frameLevels_definable k n).preimage_comp f using 1
    ext v
    change _ ∈ (S.data _).regular ↔ v ∘ f ∈ frameLevels k n
    rw [S.regular]
    exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  have each (j : Fin S.u) :
      ∃ T : Set (α → ℝ), (univ : Set ℝ).Definable Language.ring T ∧
        ∀ v ∈ A, v ∈ T ↔ (v (Sum.inr 5) ∈ (S.data (v ∘ Sum.inl)).band j →
          c j = some ((S.data (v ∘ Sum.inl)).idx j (v ∘ Sum.inr))) := by
    obtain ⟨U,hU,hb⟩ := S.bands j
    have hu := (hasPolynomialSignDescription_definable hU).preimage_comp z
    have hb' (v : α → ℝ) :
        v (Sum.inr 5) ∈ (S.data (v ∘ Sum.inl)).band j ↔ v ∘ z ∈ U := by
      rw [hz,hb]
    cases c j with
    | none =>
      refine ⟨_,hu.compl,fun v _ => ?_⟩
      change v ∘ z ∉ U ↔ _
      rw [← hb']
      exact ⟨fun h h' => (h h').elim,fun h h' => Option.noConfusion (h h')⟩
    | some i =>
      obtain ⟨T,hT,ht⟩ := S.labels j i
      refine ⟨_,hu.compl.union ((hasPolynomialSignDescription_definable hT).preimage_comp f),?_⟩
      intro v hv
      change v ∘ z ∉ U ∨ v ∘ f ∈ T ↔ _
      rw [← hb',hf]
      constructor
      · rintro (h|h) hj
        · exact (h hj).elim
        · exact congrArg some ((ht _ _ hv hj).mpr h).symm
      · intro h
        by_cases hj : v (Sum.inr 5) ∈ (S.data (v ∘ Sum.inl)).band j
        · exact Or.inr ((ht _ _ hv hj).mp (Option.some.inj (h hj)).symm)
        · exact Or.inl hj
  choose T hT hm using each
  convert hA.inter (definable_finset_biInter hT Finset.univ) using 1
  ext v
  simp only [mem_inter_iff,mem_iInter,Finset.mem_univ,forall_true_left,mem_setOf_eq,Tagged]
  exact ⟨fun h => ⟨h.1,fun j => (hm j v h.1).mpr (h.2 j)⟩,
    fun h => ⟨h.1,fun j => (hm j v h.1).mp (h.2 j)⟩⟩

#print axioms Tagged
#print axioms tagged_inj
#print axioms Box.tagged
#print axioms tagged_definable
end PaperI.FullParentCore.Planar
