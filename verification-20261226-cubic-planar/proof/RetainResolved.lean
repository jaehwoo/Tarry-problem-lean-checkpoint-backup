import RetainNorms
import RetainCells
import PaperILean.PlanarReconstructionFinal

/-! S391–395 to S708. The matrix of contractions in the physical
reconstruction and the one in the binary rank estimate have different row
indices. Compare their action norms, preserving the least singular value. -/
noncomputable section
open PaperI Matrix PaperI.PlanarRegularized PaperI.PlanarReconstruction
namespace PaperI.PlanarPacket.Retained

theorem matrix_eq (Q : PlanarTensor 2) : quadraticMatrix Q = binaryQuadOfTensor Q := by
  apply Matrix.ext
  intro i j
  unfold quadraticMatrix binaryQuadOfTensor planarTensorCoordinates
  apply congrArg Q
  funext l
  fin_cases l <;> rfl

theorem full_transfer (Q : BinaryQuad) (C : PlanarTensor 3) (r : ℝ)
    (hf : r ≤ descendingSingularValues (jointContractionMatrix Q C) (Fin.last 1)) :
    r ≤ descendingSingularValues (binaryContractionMatrix Q (binaryCubeOfTensor C)) 1 := by
  apply (le_least_descendingSingularValue_iff (binaryContractionMatrix Q (binaryCubeOfTensor C)) r).mpr
  intro x
  have h := (le_least_descendingSingularValue_iff (jointContractionMatrix Q C) r).mp hf x
  refine h.trans ?_
  let u := WithLp.linearEquiv 2 ℝ Plane x
  have hu := combined_norm Q C u
  have hj := jointContractionNorm Q C x
  have hb : ‖Matrix.toEuclideanLin (binaryContractionMatrix Q (binaryCubeOfTensor C)) x‖ ^ 2 =
      coordinateL2Norm (Q *ᵥ u) ^ 2 + planarTensorHSNorm (C.curryLeft u) ^ 2 := by
    rw [← hu]
    exact congrArg (fun t : ℝ => t^2) (coordinateL2Norm_eq_norm
      (binaryContractionMatrix Q (binaryCubeOfTensor C) *ᵥ u)).symm
  exact le_of_sq_le_sq (hj.trans hb.symm).le (norm_nonneg _)

def Owned (T : Finset Label) (M h d : ℝ) (j : Jet) :=
  ∃! k, k ∈ keep T M (1/4) h d ∧
    planarHigherJetEncode j.2.1 j.2.2 ∈ planarHigherJetCell h k

theorem active_owner {T : Finset Label} {M ε h : ℝ}
    (ht : PlanarStoppedJetCellProperties M (1/4) ε h T)
    (ξ : Fin 9 → ℝ) (x : Plane) (B : BinaryQuad) (a b : ℝ)
    (hr : SourceActiveClauses (lowerRawToOrdinary ξ) x B a b M)
    (ha : a ≤ 1/4) : Owned T M h b (planarRawBinaryJetCoordinates ξ x B) := by
  rw [← planarBinaryJetCoordinates_raw]
  let F := lowerRawToOrdinary ξ
  let Q := planarAffineJetTensor F x B 2
  let C := planarAffineJetTensor F x B 3
  obtain ⟨hq,hc⟩ := binary_planarJet_symmetries F x B
  have hs : (binaryQuadOfTensor Q).IsSymm := Matrix.ext (fun i j => hq j i)
  obtain ⟨hm,_,hf,hh⟩ := hr
  rw [matrix_eq] at hf hh
  refine unique_owner ht b (planarHigherJetEncode (binaryQuadOfTensor Q) (binaryCubeOfTensor C)) ?_ ?_
  · apply planarHigherJetEncode_mem_box_of_HS_bound
    change binaryMatrixHSNorm (binaryQuadOfTensor Q) + binaryCubicHSNorm (binaryCubeOfTensor C) ≤ M
    rw [matrix_norm, cubic_norm, binaryQuadNorm_ofTensor, binaryCubeNorm_ofTensor]
    rw [quadraticMatrix_HSNorm] at hm
    exact hm
  · by_cases hb : b ≤ 1/4
    · rw [stop,if_pos hb,planarHigherJetFullStopValue_encode _ _ hs hc]
      exact full_transfer (binaryQuadOfTensor Q) C (1/4) (hf hb)
    · rw [stop,if_neg hb,planarHigherJetShortStopValue_encode _ _ hs hc,
        binaryShortContractionNorm,contracted_norm]
      exact hh ha

#print axioms matrix_eq
#print axioms full_transfer
#print axioms active_owner
end PaperI.PlanarPacket.Retained


/-! S370–396 and S708. A single choice of the cell widths and labels works
for every scale. On every active cutoff whose short axis is at most 1/4
(the retained scale conclusion of S706), its actual raw tensors own a unique
retained cell. All retained enlargements use the corresponding full or short
margin 1/8 and the same ordered-norm bound A. -/
noncomputable section
open PaperI PaperI.PlanarRegularized PaperI.PlanarReconstruction
namespace PaperI.PlanarPacket.Retained

theorem retained_cutoffs (CX ε : ℝ) (hCX : 2 ≤ CX) (hε : 0 < ε) :
    ∃ eps η c₁ c₂ κ Ccount M : ℝ,
      ∃ (hη : 0 < η) (hκ : 0 < κ),
      0 < eps ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < Ccount ∧ 0 < M ∧
      ∃ derivativeBound : ℕ → ℝ, (∀ m, 0 < derivativeBound m) ∧
      ∃ (h : ℝ) (T : Finset Label) (A : ℝ),
        0 < h ∧ 0 < A ∧ PlanarStoppedJetCellProperties M (1/4) ε h T ∧
        Enlarged T M (1/4) h A ∧
        ∀ (R : ℝ) (hR : 2 ≤ R),
        let lam := eps/(Real.log (CX*R))^2
        let ρ := c₁*lam
        let ζ := c₂*ρ
        let L := κ/(2*R)
        let center : Catalogue L η ζ → Plane :=
          fun i => catalogueCenter L (η/240) (η/240) ζ i.val
        let frame : Catalogue L η ζ → Frame :=
          fun i => cataloguePositiveFrame L η (div_pos hκ (by linarith)) hη i.val
        SourceCatalogueGeometry κ η R ζ ∧
        ((sourceCatalogueAxisPairs κ η R ζ).card : ℝ) ≤ Ccount*(sourceLogScale CX R)^2 ∧
        ∃ ψ : Catalogue L η ζ → (Fin 9 → ℝ) → Plane → ℝ,
          (∀ j, Measurable (fun p : Plane × (Fin 9 → ℝ) => ψ j p.2 p.1)) ∧
          ∀ ξ : Fin 9 → ℝ, coordinateL2Norm ξ ≤ 2*R →
            SourceCutoffClauses center frame ρ (fun j => ψ j ξ) derivativeBound ∧
            ∀ j ∈ activeCutoffs (fun j => ψ j ξ),
              let axes := catalogueAxes L (η/240) j.val
              SourceActiveClauses (lowerRawToOrdinary ξ) (center j) (frame j).val
                axes.1 axes.2 M ∧
                (axes.1 ≤ 1/4 → Owned T M h axes.2
                  (planarRawBinaryJetCoordinates ξ (center j) (frame j).val)) := by
  obtain ⟨eps,η,c₁,c₂,κ,Ccount,M,hη,hκ,he,h₁,h₂,hC,hM,D,hD,hr⟩ :=
    physical_reconstruction_source CX hCX
  obtain ⟨h,hh,T,ht,_⟩ := planar_stopped_higher_jet_cells_stage M (1/4) ε hM.le (by norm_num) hε
  obtain ⟨A,hA,hg⟩ := enlarged hh ht
  refine ⟨eps,η,c₁,c₂,κ,Ccount,M,hη,hκ,he,h₁,h₂,hC,hM,D,hD,h,T,A,hh,hA,ht,hg,?_⟩
  intro R hR
  obtain ⟨hgeo,hcount,ψ,hm,hphase⟩ := hr R hR
  refine ⟨hgeo,hcount,ψ,hm,?_⟩
  intro ξ hξ
  obtain ⟨hψ,hact⟩ := hphase ξ hξ
  refine ⟨hψ,?_⟩
  intro j hj
  have hc := hact j hj
  exact ⟨hc,active_owner ht ξ _ _ _ _ hc⟩

#print axioms retained_cutoffs
end PaperI.PlanarPacket.Retained
