import WindowCatalogue
import PhysicalTypes

/-! S118–145 and S711–720. Express the parent-first packet sum as the
literal type-first sum with no multiplicity or enlargement substitution. -/
noncomputable section
open PaperI.PlanarReconstruction Finset
open scoped Classical
namespace PaperI.PlanarPacket.Projected
open Retained

theorem regroup (κ η R ζ D : ℝ) (T : Finset Label) (M h : ℝ)
    (F : Catalogue (κ/(2*R)) η ζ → Label → ℂ) :
    let l := κ/(2*R)
    let p := fun j : Catalogue l η ζ => catalogueAxes l (η/240) j.val
    (∑ j ∈ univ.filter (fun j => shortRange D R (p j).1),
      ∑ k ∈ keep T M (1/4) h (p j).2, F j k) =
    ∑ t ∈ types κ η R ζ D T M h, ∑ j ∈ parentsAt l η ζ t.1.1 t.1.2, F j t.2 := by
  intro l p
  simp only [parentsAt,sum_filter]
  rw [Finset.sum_comm (s := types κ η R ζ D T M h)]
  apply Finset.sum_congr rfl
  intro j _
  have hm : p j ∈ sourceCatalogueAxisPairs κ η R ζ :=
    Finset.mem_image.mpr ⟨j.val,j.property,rfl⟩
  rw [types,Finset.sum_filter,Finset.sum_product]
  rw [Finset.sum_eq_single_of_mem (p j) hm]
  · by_cases hj : shortRange D R (p j).1
    · rw [if_pos hj]
      have hsub : keep T M (1/4) h (p j).2 ⊆ T :=
        fun _ hk => (keep_iff.mp hk).1
      have heq : T.filter (fun k => k ∈ keep T M (1/4) h (p j).2) =
          keep T M (1/4) h (p j).2 := by
        ext k
        exact Finset.mem_filter.trans (and_iff_right_of_imp fun hk => hsub hk)
      calc
        _ = ∑ k ∈ T.filter (fun k => k ∈ keep T M (1/4) h (p j).2), F j k :=
          by rw [heq]
        _ = _ := by rw [Finset.sum_filter]; simp [hj,p,l]
    · simp [hj,p,l]
  · intro q _ hne
    apply Finset.sum_eq_zero
    intro k _
    simp
    intro _ _ he
    exact (hne he.symm).elim

#print axioms regroup
end PaperI.PlanarPacket.Projected
