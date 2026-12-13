import PaperILean.OriginalGaussRQWhole

/-! Exact projected endpoint set at the unchanged original anchor. -/
noncomputable section
namespace PaperI
open Set

theorem gauss_projection_surjective : Function.Surjective originalGaussProjection := by
  intro z
  let v := (WithLp.equiv 2 (Fin 2 → ℝ)) z
  refine ⟨![v 0,0,0,0,0,v 1],?_⟩
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  rw [originalGaussProjection,Equiv.apply_symm_apply]
  ext i
  fin_cases i <;> rfl

theorem gauss_candidate_preimage_projection_translate (fixed : Fin 6 → ℝ)
    (E : Set OriginalGaussEuclideanPlane) :
    originalGaussCandidateProjection (fun _ : Unit => fixed)
      (fun _ => {g | originalGaussProjection g ∈ E}) =
      (fun z => z - originalGaussProjection fixed) '' E := by
  ext z
  constructor
  · rintro hz
    obtain ⟨_,hz⟩ := mem_iUnion.mp hz
    obtain ⟨g,hg,rfl⟩ := hz
    exact ⟨_,hg,(originalGaussProjection_relative fixed g).symm⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨g,rfl⟩ := gauss_projection_surjective v
    exact mem_iUnion.mpr ⟨(),g,hv,originalGaussProjection_relative fixed g⟩

end PaperI
