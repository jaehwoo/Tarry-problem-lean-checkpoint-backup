import ThinGaussColors

/-! Gluing within a color uses every full model box. The index set
can include repeated anchors and distinct models with the same anchor. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set Metric Filter BoundedCharacteristic
open scoped Topology Classical
variable {J K : Type} [TopologicalSpace K] [DiscreteTopology K]
variable {H : Horizontal J K} {R : ℝ} {ι : Type}
variable (B : ι → Box H R) (c : J → Option K)

def core : Set Plane := {p | ∃ i, (B i).color = c ∧ tangentPoint (B i).anchor = p}

def outer : Set Plane := {p | ∃ i, (B i).color = c ∧ p ∈ (B i).domain}

theorem outer_open : IsOpen (outer B c) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨i,hi,hp⟩
  exact Filter.mem_of_superset ((carrier_open _ _ _).mem_nhds hp) (fun _ hq => ⟨i,hi,hq⟩)

def glued (p : Plane) : Frame :=
  if h : ∃ i, (B i).color = c ∧ p ∈ (B i).domain then (B h.choose).sectionAt p else 0

theorem on_box {i : ι} (hi : (B i).color = c) : EqOn (glued B c) (B i).sectionAt (B i).domain := by
  intro p hp
  have h : ∃ i, (B i).color = c ∧ p ∈ (B i).domain := ⟨i,hi,hp⟩
  rw [glued,dif_pos h]
  exact (B h.choose).overlap (B i) (h.choose_spec.1.trans hi.symm) ⟨h.choose_spec.2,hp⟩

theorem on_nhds {i : ι} (hi : (B i).color = c) {p : Plane} (hp : p ∈ (B i).domain) :
    glued B c =ᶠ[𝓝 p] (B i).sectionAt := by
  filter_upwards [(carrier_open _ _ _).mem_nhds hp] with q hq
  exact on_box B c hi hq

theorem glued_continuous : ContinuousOn (glued B c) (outer B c) := by
  apply continuousOn_of_locally_continuousOn
  rintro p ⟨i,hi,hp⟩
  exact ⟨(B i).domain,carrier_open _ _ _,hp,
    ((B i).continuous.congr (on_box B c hi)).mono inter_subset_right⟩

theorem glued_regular : MapsTo (glued B c) (outer B c) H.regular := by
  rintro p ⟨i,hi,hp⟩
  rw [on_box B c hi hp]
  exact (B i).regular hp

theorem glued_projection : ∀ p ∈ outer B c, tangentPoint (glued B c p) = p := by
  rintro p ⟨i,hi,hp⟩
  rw [on_box B c hi hp]
  exact (B i).projects p hp

theorem glued_center (hR : 0<R) {i : ι} (hi : (B i).color = c) :
    glued B c (tangentPoint (B i).anchor) = (B i).anchor := by
  exact (on_box B c hi (center_mem _ _ hR)).trans (B i).centered

theorem every_anchor (hR : 0<R) (i : ι) :
    ∃ d : J → Option K, tangentPoint (B i).anchor ∈ core B d ∧
      (B i).domain ⊆ outer B d ∧ glued B d (tangentPoint (B i).anchor) = (B i).anchor := by
  exact ⟨(B i).color,⟨i,rfl,rfl⟩,fun _ hp => ⟨i,rfl,hp⟩,glued_center B _ hR (i:=i) rfl⟩

#print axioms core
#print axioms outer
#print axioms outer_open
#print axioms glued
#print axioms on_box
#print axioms on_nhds
#print axioms glued_continuous
#print axioms glued_regular
#print axioms glued_projection
#print axioms glued_center
#print axioms every_anchor
end PaperI.FullParentCore.Planar
