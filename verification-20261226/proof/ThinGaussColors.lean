import ThinGaussBands

/-! A whole model box has one color. Each entry records its horizontal
component on a level interval or singleton, with none on missed levels. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set Metric Filter BoundedCharacteristic
open scoped Topology Classical
variable {J K : Type} [TopologicalSpace K] [DiscreteTopology K]

structure Box (H : Horizontal J K) (R : ℝ) where
  anchor : Frame
  gamma : ℝ
  sectionAt : Plane → Frame
  continuous : ContinuousOn sectionAt (carrier anchor gamma R)
  regular : MapsTo sectionAt (carrier anchor gamma R) H.regular
  projects : ∀ q ∈ carrier anchor gamma R, tangentPoint (sectionAt q) = q
  centered : sectionAt (tangentPoint anchor) = anchor

namespace Box
variable {H : Horizontal J K} {R : ℝ} (B : Box H R)

abbrev domain := carrier B.anchor B.gamma R

def levels (j : J) := {q ∈ B.domain | q.2 ∈ H.band j}

theorem constant_idx (j : J) {q q' : Plane} (hq : q ∈ B.levels j) (hq' : q' ∈ B.levels j) :
    H.idx j (B.sectionAt q) = H.idx j (B.sectionAt q') := by
  have hmap : MapsTo B.sectionAt (B.levels j) {g | g ∈ H.regular ∧ g 5 ∈ H.band j} := by
    intro p hp
    have he : B.sectionAt p 5 = p.2 := congrArg Prod.snd (B.projects p hp.1)
    exact ⟨B.regular hp.1,he.symm ▸ hp.2⟩
  have hc : ContinuousOn B.sectionAt (B.levels j) := B.continuous.mono (fun _ h => h.1)
  have h := (carrier_slice B.anchor B.gamma R _ (H.convex j)).image _
    ((H.continuous j).comp hc hmap)
  exact h.subsingleton ⟨q,hq,rfl⟩ ⟨q',hq',rfl⟩

def color (j : J) : Option K :=
  if h : (B.levels j).Nonempty then some (H.idx j (B.sectionAt h.choose)) else none

theorem color_spec (j : J) {q : Plane} (hq : q ∈ B.levels j) :
    B.color j = some (H.idx j (B.sectionAt q)) := by
  have h : (B.levels j).Nonempty := ⟨q,hq⟩
  rw [color,dif_pos h,B.constant_idx j h.choose_spec hq]

theorem color_missed (j : J) : B.color j = none ↔ ¬(B.levels j).Nonempty := by
  by_cases h : (B.levels j).Nonempty <;> simp [color,h]

theorem overlap (C : Box H R) (he : B.color = C.color) :
    EqOn B.sectionAt C.sectionAt (B.domain ∩ C.domain) := by
  intro q hq
  obtain ⟨j,hj⟩ := H.cover _ (B.regular hq.1)
  have hqj : q.2 ∈ H.band j := by rw [← B.projects q hq.1]; exact hj
  have hidx := congrFun he j
  rw [B.color_spec j (q:=q) ⟨hq.1,hqj⟩,C.color_spec j (q:=q) ⟨hq.2,hqj⟩] at hidx
  exact H.injective j _ _ (B.regular hq.1) (C.regular hq.2) hj
    ((B.projects q hq.1).trans (C.projects q hq.2).symm) (Option.some.inj hidx)

omit [TopologicalSpace K] [DiscreteTopology K] in
theorem color_count [Fintype J] [Fintype K] :
    Fintype.card (J → Option K) = (Fintype.card K + 1)^Fintype.card J := by
  rw [Fintype.card_fun,Fintype.card_option]

#print axioms Box
#print axioms domain
#print axioms levels
#print axioms constant_idx
#print axioms color
#print axioms color_spec
#print axioms color_missed
#print axioms overlap
#print axioms color_count
end Box
end PaperI.FullParentCore.Planar
