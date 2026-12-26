import PacketOrbit

/-! S391 and S708 use two different index types for exactly the same family
of ordered entries. Reindex before invoking the fixed cell estimates. -/
noncomputable section
open PaperI Matrix
namespace PaperI.PlanarPacket.Retained

theorem matrix_norm (Q : BinaryQuad) : binaryMatrixHSNorm Q = binaryQuadNorm Q := by
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    ⟨fun a => ![a.1,a.2],fun a => (a 0,a 1),fun _ => rfl,
      fun a => by funext i; fin_cases i <;> rfl⟩
  unfold binaryMatrixHSNorm binaryQuadNorm coordinateL2Norm
  exact congrArg Real.sqrt (Fintype.sum_equiv e _ _ (fun _ => rfl))

theorem cubic_norm (C : BinaryCubic) : binaryCubicHSNorm C = binaryCubeNorm C := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    ⟨fun a => ![a.1,a.2.1,a.2.2],fun a => (a 0,a 1,a 2),fun _ => rfl,
      fun a => by funext i; fin_cases i <;> rfl⟩
  unfold binaryCubicHSNorm binaryCubeNorm coordinateL2Norm
  exact congrArg Real.sqrt (Fintype.sum_equiv e _ _ (fun _ => rfl))

theorem contracted_norm (C : PlanarTensor 3) (v : BinaryVec) :
    binaryMatrixHSNorm (binaryContract (binaryCubeOfTensor C) v) =
      planarTensorHSNorm (C.curryLeft v) := by
  rw [matrix_norm]
  exact binaryCubeContraction_norm_ofTensor C v

theorem combined_norm (Q : BinaryQuad) (C : PlanarTensor 3) (v : BinaryVec) :
    coordinateL2Norm (binaryContractionMatrix Q (binaryCubeOfTensor C) *ᵥ v) ^ 2 =
    coordinateL2Norm (Q *ᵥ v) ^ 2 + planarTensorHSNorm (C.curryLeft v) ^ 2 := by
  rw [← contracted_norm C v,binaryContractionMatrix_mulVec]
  unfold binaryMatrixHSNorm
  simp only [coordinateL2Norm_sq,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

#print axioms matrix_norm
#print axioms cubic_norm
#print axioms contracted_norm
#print axioms combined_norm
end PaperI.PlanarPacket.Retained
