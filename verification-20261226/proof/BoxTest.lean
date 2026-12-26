import Tagged

/-! I922–927. A first-order test for a whole continuous labeled section.
The quantified variables are real numbers and six-coordinate frames.
In particular the continuity test compares points on different bands. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set BoundedCharacteristic
open scoped Classical

variable {J K : Type} [TopologicalSpace K] [DiscreteTopology K]
  {H : Horizontal J K} {c : J → Option K} {a : Frame} {γ R : ℝ}

def Passes (H : Horizontal J K) (c : J → Option K) (a : Frame) (γ R : ℝ) (g : Frame) : Prop :=
  Tagged H c g ∧ tangentPoint g ∈ carrier a γ R

def Across (H : Horizontal J K) (c : J → Option K) (a : Frame) (γ R : ℝ) : Prop :=
  ∀ g : Frame, Passes H c a γ R g → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ h : Frame, Passes H c a γ R h → dist (tangentPoint h) (tangentPoint g) < δ → dist h g < ε

def BoxTest (H : Horizontal J K) (c : J → Option K) (a : Frame) (γ R : ℝ) : Prop :=
  0 < R ∧ Tagged H c a ∧
  (∀ y z : ℝ, (y,z) ∈ carrier a γ R → ∃ g : Frame, Tagged H c g ∧ g 4 = y ∧ g 5 = z) ∧
  (∀ j : {j // c j ≠ none}, ∃ y z : ℝ, (y,z) ∈ carrier a γ R ∧ z ∈ H.band j.val) ∧
  Across H c a γ R

theorem Box.read_tagged (B : Box H R) {g : Frame} (ht : Tagged H B.color g)
    (hp : tangentPoint g ∈ B.domain) : B.sectionAt (tangentPoint g) = g :=
  tagged_inj (B.tagged hp) ht (B.projects _ hp)

theorem Box.test (B : Box H R) (hR : 0 < R) : BoxTest H B.color B.anchor B.gamma R := by
  refine ⟨hR,?_,?_,?_,?_⟩
  · have ht := B.tagged (center_mem B.anchor B.gamma hR)
    rwa [B.centered] at ht
  · intro y z hp
    exact ⟨B.sectionAt (y,z),B.tagged hp,congrArg Prod.fst (B.projects _ hp),
      congrArg Prod.snd (B.projects _ hp)⟩
  · intro j
    obtain ⟨p,hp,hj⟩ := not_not.mp (mt (B.color_missed j.val).mpr j.property)
    exact ⟨p.1,p.2,hp,hj⟩
  · intro g hg ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousOn_iff.mp B.continuous _ hg.2 ε hε
    refine ⟨δ,hδ,fun h hh hnear => ?_⟩
    have hv := hd _ hh.2 hnear
    rwa [B.read_tagged hh.1 hh.2,B.read_tagged hg.1 hg.2] at hv

theorem BoxTest.realize (t : BoxTest H c a γ R) :
    ∃ B : Box H R, B.anchor = a ∧ B.gamma = γ ∧ B.color = c := by
  obtain ⟨hR,ha,fill,used,cross⟩ := t
  have hf (p : Plane) : ∃ g : Frame, p ∈ carrier a γ R → Tagged H c g ∧ tangentPoint g = p := by
    by_cases hp : p ∈ carrier a γ R
    · obtain ⟨g,hg,hy,hz⟩ := fill p.1 p.2 hp
      exact ⟨g,fun _ => ⟨hg,Prod.ext hy hz⟩⟩
    exact ⟨a,fun h => (hp h).elim⟩
  choose f hf using hf
  have hv (p : Plane) (hp : p ∈ carrier a γ R) : Passes H c a γ R (f p) :=
    ⟨(hf p hp).1,by rw [(hf p hp).2]; exact hp⟩
  have hc : ContinuousOn f (carrier a γ R) := by
    apply Metric.continuousOn_iff.mpr
    intro p hp ε hε
    obtain ⟨δ,hδ,hd⟩ := cross _ (hv p hp) ε hε
    refine ⟨δ,hδ,fun q hq hnear => hd _ (hv q hq) ?_⟩
    rwa [(hf q hq).2,(hf p hp).2]
  have h0 := hf _ (center_mem a γ hR)
  let B : Box H R := ⟨a,γ,f,hc,fun p hp => (hf p hp).1.1,
    fun p hp => (hf p hp).2,tagged_inj h0.1 ha h0.2⟩
  refine ⟨B,rfl,rfl,?_⟩
  funext j
  by_cases h : (B.levels j).Nonempty
  · obtain ⟨p,hp,hj⟩ := h
    have h5 : f p 5 = p.2 := congrArg Prod.snd (hf p hp).2
    exact (B.color_spec j ⟨hp,hj⟩).trans ((hf p hp).1.2 j (h5.symm ▸ hj)).symm
  · rw [(B.color_missed j).mpr h]
    symm
    by_contra hu
    obtain ⟨y,z,hy,hz⟩ := used ⟨j,hu⟩
    exact h ⟨(y,z),hy,hz⟩

theorem test_iff (hR : 0 < R) : BoxTest H c a γ R ↔
    ∃ B : Box H R, B.anchor = a ∧ B.gamma = γ ∧ B.color = c := by
  refine ⟨BoxTest.realize,?_⟩
  rintro ⟨B,rfl,rfl,rfl⟩
  exact B.test hR

#print axioms Passes
#print axioms Across
#print axioms BoxTest
#print axioms Box.read_tagged
#print axioms Box.test
#print axioms BoxTest.realize
#print axioms test_iff
end PaperI.FullParentCore.Planar
