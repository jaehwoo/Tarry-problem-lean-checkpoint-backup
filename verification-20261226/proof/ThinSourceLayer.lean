import PaperILean.JointSemialgebraicComponents

/-! Transport of real fiber components through a fixed compatible
Hardt chart. The tag is continuous on the chart, including on a
zero-dimensional base cell. -/
noncomputable section
namespace PaperI.ThinSource
open Set
open scoped Classical

namespace Layers
variable {ρ κ : Type} {A : Set ((ρ ⊕ κ) → ℝ)}
    (D : ProjectionHardtData A) (i : Fin D.n)

abbrev Base := projectionFiber A (D.basePoint i).val
abbrev Domain := {a : (ρ → ℝ) × (κ → ℝ) | a.1 ∈ D.piece i ∧ Sum.elim a.1 a.2 ∈ A}

def refTag (x : Domain D i) : ConnectedComponents (Base D i) :=
  ConnectedComponents.mk (((D.chart i).symm x).2)

theorem refTag_continuous : Continuous (refTag D i) :=
  ConnectedComponents.continuous_coe.comp (continuous_snd.comp (D.chart i).symm.continuous)

theorem refTag_fiber (u : ρ → ℝ) (hu : u ∈ D.piece i)
    (g : κ → ℝ) (hg : g ∈ projectionFiber A u) :
    connectedComponentsEquivOfHomeomorph (D.fiberHomeomorph i ⟨u,hu⟩)
      (refTag D i ⟨(u,g),hu,hg⟩) =
    ConnectedComponents.mk (⟨g,hg⟩ : projectionFiber A u) := by
  let e := D.fiberHomeomorph i ⟨u,hu⟩
  let x : projectionFiber A u := ⟨g,hg⟩
  change ConnectedComponents.mk (e (e.symm x)) = ConnectedComponents.mk x
  rw [e.apply_symm_apply]

def tag {n : ℕ} (code : ConnectedComponents (Base D i) → Fin (n+1))
    (a : (ρ → ℝ) × (κ → ℝ)) : Fin (n+1) :=
  if h : a ∈ Domain D i then code (refTag D i ⟨a,h⟩) else 0

variable {n : ℕ} (code : ConnectedComponents (Base D i) → Fin (n+1))

theorem tag_on {a} (ha : a ∈ Domain D i) :
    tag D i code a = code (refTag D i ⟨a,ha⟩) := dif_pos ha

theorem tag_continuous [Finite (ConnectedComponents (Base D i))] :
    ContinuousOn (tag D i code) (Domain D i) := by
  rw [continuousOn_iff_continuous_restrict]
  letI : T1Space (ConnectedComponents (Base D i)) := by
    constructor
    intro c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    rw [← ConnectedComponents.isQuotientMap_coe.isClosed_preimage,connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  have hc : Continuous code := continuous_of_discreteTopology
  exact (hc.comp (refTag_continuous D i)).congr (fun x => (tag_on D i code x.property).symm)

theorem tag_same (hinj : Function.Injective code)
    (u : ρ → ℝ) (hu : u ∈ D.piece i) (g h : κ → ℝ)
    (hg : g ∈ projectionFiber A u) (hh : h ∈ projectionFiber A u)
    (he : tag D i code (u,g) = tag D i code (u,h)) :
    ConnectedComponents.mk (⟨g,hg⟩ : projectionFiber A u) =
      ConnectedComponents.mk (⟨h,hh⟩ : projectionFiber A u) := by
  rw [tag_on D i code (a:=(u,g)) ⟨hu,hg⟩,tag_on D i code (a:=(u,h)) ⟨hu,hh⟩] at he
  rw [← refTag_fiber D i u hu g hg, ← refTag_fiber D i u hu h hh,hinj he]

theorem tag_iff (hinj : Function.Injective code)
    (u : ρ → ℝ) (hu : u ∈ D.piece i) (g : κ → ℝ)
    (hg : g ∈ projectionFiber A u) (c : ConnectedComponents (Base D i)) :
    tag D i code (u,g) = code c ↔
      Sum.elim u g ∈ hardtTransportSet D i (componentSet (Base D i) c) := by
  rw [tag_on D i code (a:=(u,g)) ⟨hu,hg⟩,hinj.eq_iff]
  change _ ↔ g ∈ projectionFiber (hardtTransportSet D i (componentSet (Base D i) c)) u
  rw [hardtTransportSet_component_fiber D i (⟨u,hu⟩ : D.piece i)]
  let E := connectedComponentsEquivOfHomeomorph (D.fiberHomeomorph i ⟨u,hu⟩)
  constructor
  · intro h
    exact ⟨hg,(refTag_fiber D i u hu g hg).symm.trans (congrArg E h)⟩
  · rintro ⟨_,h⟩
    exact E.injective ((refTag_fiber D i u hu g hg).trans h)

#print axioms refTag
#print axioms refTag_continuous
#print axioms refTag_fiber
#print axioms tag
#print axioms tag_on
#print axioms tag_continuous
#print axioms tag_same
#print axioms tag_iff
end Layers
end PaperI.ThinSource
