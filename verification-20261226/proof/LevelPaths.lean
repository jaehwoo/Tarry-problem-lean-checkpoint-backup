import ThinSourceLevelDefs
import PaperILean.PublishedSemialgebraicPaths
import Horizontal

/-! Use a path only inside the specified connected component of a single
horizontal fiber. Its endpoints retain their given frame values. -/
noncomputable section
namespace PaperI.ThinSource
open Set
variable {ρ : Type} {A : Set (((ρ ⊕ Unit) ⊕ Fin 6) → ℝ)}

def atHeight (p : ρ → ℝ) (z : ℝ) : (ρ ⊕ Unit) → ℝ := Sum.elim p (fun _ => z)

theorem fiber_joined {S : Set (Fin 6 → ℝ)} (hp : PublishedSemialgebraicPathConnectedness)
    (hs : ∀ g, HasPolynomialSignDescription (connectedComponentIn S g)) {x y : S}
    (he : ConnectedComponents.mk x = ConnectedComponents.mk y) : Joined x y := by
  have hy : y.val ∈ connectedComponentIn S x.val := by
    rw [connectedComponentIn_eq_image x.property]
    exact ⟨y,ConnectedComponents.coe_eq_coe'.mp he.symm,rfl⟩
  obtain ⟨c⟩ := hp.path _ (hs x.val) isPreconnected_connectedComponentIn
    x.val (mem_connectedComponentIn x.property) y.val hy
  let f : unitInterval → S :=
    fun t => ⟨c.toFun t.val,connectedComponentIn_subset S _ (c.mapsTo t.property)⟩
  have hc : Continuous f := c.continuousOn.restrict.subtype_mk _
  exact ⟨⟨⟨f,hc⟩,Subtype.ext c.source,Subtype.ext c.target⟩⟩

def FiberUnique (S : Set (Fin 6 → ℝ)) : Prop :=
  ∀ x y : S, ConnectedComponents.mk x = ConnectedComponents.mk y → x.val 4 = y.val 4 → x = y

theorem unique_of_local [Finite ρ] (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hp : PublishedSemialgebraicPathConnectedness)
    (hA : HasPolynomialSignDescription A) (u : (ρ ⊕ Unit) → ℝ)
    (h : IsLocallyInjective (fun g : projectionFiber A u => g.val 4)) :
    FiberUnique (projectionFiber A u) := by
  obtain ⟨_,_,ht⟩ := published_family_uniform_component_sign_format hCell hHardt hQE A hA
  obtain ⟨B,_,_,hb⟩ := ht u
  intro x y he hx
  exact PaperI.Horizontal.eq_of_joined ((continuous_apply 4).comp continuous_subtype_val)
    h (fiber_joined hp (fun g => ⟨B,hb g⟩) he) hx

#print axioms atHeight
#print axioms fiber_joined
#print axioms FiberUnique
#print axioms unique_of_local
end PaperI.ThinSource
