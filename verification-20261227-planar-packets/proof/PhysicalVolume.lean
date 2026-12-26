import PhysicalRawMeasure
import RetainResolved

/-! S124–132 and S720. Bound the volume of the actual containing windows
in the nine raw coordinates. An arbitrary additional annular restriction
can only reduce this upper bound. The coefficient normalization has
pushforward multiplier 576. -/
open MeasureTheory Matrix Set
open scoped ENNReal
noncomputable section
namespace PaperI.PlanarPacket.Projected

theorem raw_linear_size (ξ : Fin 9 → ℝ) (x : BinaryVec) (B : BinaryQuad) :
    coordinateL2Norm (planarRawBinaryJetCoordinates ξ x B).1 =
      planarTensorHSNorm (planarAffineJetTensor (lowerRawToOrdinary ξ) x B 1) := by
  rw [← planarBinaryJetCoordinates_raw]
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    ⟨fun i => ![i],fun v => v 0,fun _ => rfl,fun v => by funext j; fin_cases j; rfl⟩
  unfold planarTensorHSNorm coordinateL2Norm
  apply congrArg Real.sqrt
  apply Fintype.sum_equiv e
  intro i
  let T := planarAffineJetTensor (lowerRawToOrdinary ξ) x B 1
  change T ![Pi.single i 1] ^ 2 = T (fun j => Pi.single (e i j) 1) ^ 2
  have he : (![Pi.single i 1] : Fin 1 → BinaryVec) = fun j => Pi.single (e i j) 1 := by
    funext j
    fin_cases j
    rfl
  rw [he]

theorem raw_window_volume {T : Finset Retained.Label} {M h A L K b : ℝ} {k : Retained.Label}
    (hen : Retained.Enlarged T M (1/4) h A) (hk : k ∈ Retained.keep T M (1/4) h b)
    (ha : 0 ≤ A) (hl : 0 ≤ L) (hK : 0 ≤ K)
    (x : BinaryVec) (B : BinaryQuad) (hB : 0 < B.det)
    (Ω : Set (Fin 9 → ℝ))
    (hw : ∀ ξ ∈ Ω, let J := planarRawBinaryJetCoordinates ξ x B
      coordinateL2Norm J.1 ≤ L*K ∧ planarHigherJetEncode J.2.1 J.2.2 ∈ planarHigherJetCell3 h k) :
    volume Ω ≤ ENNReal.ofReal ((576*2^9*L^2*A^7) * K^2 * B.det^(-10 : ℤ)) := by
  let Γ := fun r => {U : PlanarTensor r | planarTensorHSNorm U ≤ A}
  let a := fun (r : ℕ) (_ : Fin r → Fin 2) => (0:ℝ)
  have hΓ : planarHigherCellsBounded Γ a A := by
    intro r _ _ U hu v
    rw [show a r v = 0 from rfl,sub_zero]
    exact (abs_le_sqrt_sum_sq (planarTensorCoordinates U) v).trans hu
  let W := planarFrequencyWindow Set.univ x B L K Γ
  have hsub : Ω ⊆ lowerRawToOrdinary ⁻¹' W := by
    intro ξ hξ
    obtain ⟨hlin,hcell⟩ := hw ξ hξ
    rw [raw_linear_size] at hlin
    rw [← planarBinaryJetCoordinates_raw] at hcell
    let F := lowerRawToOrdinary ξ
    let Q := planarAffineJetTensor F x B 2
    let C := planarAffineJetTensor F x B 3
    obtain ⟨hq,hc⟩ := binary_planarJet_symmetries F x B
    have hs : (binaryQuadOfTensor Q).IsSymm := Matrix.ext (fun i j => hq j i)
    have hhigh := (hen b k hk _ _ hs hc (Or.inl hcell)).1
    rw [Retained.matrix_norm, Retained.cubic_norm, binaryQuadNorm_ofTensor,
      binaryCubeNorm_ofTensor] at hhigh
    refine ⟨Set.mem_univ _,hlin,?_⟩
    intro r hr hr'
    rcases (show r = 2 ∨ r = 3 by omega) with rfl | rfl
    · exact (le_add_of_nonneg_right (planarTensorHSNorm_nonneg C)).trans hhigh
    · exact (le_add_of_nonneg_left (planarTensorHSNorm_nonneg Q)).trans hhigh
  have hm : volume Ω ≤ (Measure.map lowerRawToOrdinary volume) W :=
    (measure_mono hsub).trans (Measure.le_map_apply lowerRawToOrdinary_measurable.aemeasurable W)
  rw [map_lowerRawToOrdinary_volume,Measure.smul_apply,smul_eq_mul] at hm
  have hvol := planar_frequency_window_volume Set.univ x B hB L K A hl hK ha Γ a hΓ
  refine hm.trans ((mul_le_mul_left' hvol 576).trans_eq ?_)
  rw [show (576:ℝ≥0∞) = ENNReal.ofReal (576:ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 576)]
  congr 1
  ring

#print axioms raw_linear_size
#print axioms raw_window_volume
end PaperI.PlanarPacket.Projected
