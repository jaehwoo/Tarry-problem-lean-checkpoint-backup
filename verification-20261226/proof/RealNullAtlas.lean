import WindowRQ
import JointAtlas
import SelectedCore
import CapCertified

/-! I906–927, I1200–1217 and I3018–3025. The parameter functions
preserve coefficients. The precision floor, bins, coefficient vector
and keys are all quantified after the finite chart formats. -/
noncomputable section
namespace PaperI.Incidence
open FullParentCore FullParentCore.Planar OriginalNets ThinSource SurfaceAssembly
open scoped Classical

theorem null_families (k : ℕ)
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction)
    (hCauchy : PublishedPolydiscCauchyEstimates)
    (hQE : PublishedRealSemialgebraicity) (hPlain : PublishedSemialgebraicHardtTriviality)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPath : PublishedSemialgebraicPathConnectedness) :
    NullFamilies k hQE := by
  intro B e b D C hB _
  obtain ⟨T,keys,signs,run⟩ := null_signed_families (k:=k) (e:=e) (b:=b) (D:=D)
    hB hIFT hCauchy hQE hPlain hCell hHardt hPath
  have all (j : Orders k) (t : ℕ) : ∃ N, (T j).Full e b D B t N := by
    obtain ⟨N,_,h⟩ := run t 0
    exact ⟨N,h N le_rfl j⟩
  choose a rq using fun j => (T j).rq_power (all j) hQE
  refine ⟨Channels T,inferInstance,jointFormat T hQE a C,?_⟩
  intro defect M
  let g := fun j => (T j).L + 8
  let t := max defect (Finset.univ.sup g)
  have ht (j : Orders k) : (T j).L+8 ≤ t :=
    le_trans (Finset.le_sup (f:=g) (Finset.mem_univ j)) (le_max_right _ _)
  obtain ⟨N,hN,h⟩ := run t M
  have hf := h N le_rfl
  refine ⟨N,hN,joint_atlas T hQE a hf ?_⟩
  intro d ℓ labels P Λ fixed X j c
  obtain ⟨Y⟩ := keys j fixed
  exact (T j).charted c hQE (Finset.mem_Icc.mp j.property) (hf j) (ht j)
    (le_max_left _ _) X (rq j c t X) Y
    ((T j).selected_core (hf j) c hQE X Y (signs j c).2.2.2.2
      ((T j).certified (hf j) c hQE X))

#print axioms null_families
end PaperI.Incidence
