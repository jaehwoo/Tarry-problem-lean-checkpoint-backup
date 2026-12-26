import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Instances.Real.Lemmas

/-! S517. On a fixed finite degree space, small nonzero perturbations
avoid the finite exceptional spectrum. Zero itself may be exceptional. -/
open Module Filter Topology
namespace PaperI.PlanarPacket.Projected.RootCount

theorem surj_plus {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, Function.Surjective (fun v : V => T v + t • v) := by
  classical
  have hf : (spectrum ℝ (-T) \ {0}).Finite := (Module.End.finite_spectrum (-T)).diff
  have h : (spectrum ℝ (-T) \ {0})ᶜ ∈ 𝓝 (0:ℝ) :=
    hf.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h,self_mem_nhdsWithin] with t ht hne
  let L : V →ₗ[ℝ] V := T + t • LinearMap.id
  change Function.Surjective L
  apply LinearMap.surjective_of_injective
  intro x y he
  by_contra hxy
  have he' : T (x-y) + t • (x-y) = 0 := by
    change L (x-y) = 0
    rw [map_sub,he,sub_self]
  apply ht
  refine ⟨Module.End.hasEigenvalue_iff_mem_spectrum.mp
    (Module.End.hasEigenvalue_of_hasEigenvector (x := x-y) ?_),hne⟩
  exact Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr
    (show -T (x-y) = t • (x-y) from neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left he')),
    sub_ne_zero.mpr hxy⟩

#print axioms surj_plus
end PaperI.PlanarPacket.Projected.RootCount
