import RetainScale
import PacketReconstruction
import PaperILean.PlanarExactGrouping

/-! S125, S711–718. The masks use the original product cells. Size
and stopping determine which parent and label pairs are retained.
No uniqueness assertion about the enlarged windows is needed. -/
noncomputable section
open PaperI PaperI.PlanarRegularized PaperI.PlanarReconstruction
open scoped Classical Matrix Matrix.L2OpNorm
namespace PaperI.PlanarPacket.Retained

def packetWindow (R L K h : ℝ) (k : Label) (x : Plane) (B : BinaryQuad)
    (ξ : Fin 9 → ℝ) : Prop :=
  let J := planarRawBinaryJetCoordinates ξ x B
  (R ≤ 1 + coordinateL2Norm ξ ∧ 1 + coordinateL2Norm ξ < 2*R) ∧
  coordinateL2Norm J.1 ≤ L*K ∧
  planarHigherJetEncode J.2.1 J.2.2 ∈ planarHigherJetCell3 h k

def packetValue (h : ℝ) (k : Label) (x : Plane) (B : BinaryQuad)
    (ξ : Fin 9 → ℝ) (w : ℂ) : ℂ :=
  let J := planarRawBinaryJetCoordinates ξ x B
  masked (planarHigherJetEncode J.2.1 J.2.2 ∈ planarHigherJetCell h k) w

def shortRange (D R a : ℝ) : Prop :=
  a ≤ (1+2*D)*R^(-1/3:ℝ) ∧ a ≤ 1/4

theorem packetValue_sum {I : Type} [Fintype I] (h : ℝ) (k : Label) (x : Plane)
    (B : BinaryQuad) (ξ : Fin 9 → ℝ) (w : I → ℂ) :
    packetValue h k x B ξ (∑ i, w i) = ∑ i, packetValue h k x B ξ (w i) := by
  simp only [packetValue,masked]
  split <;> simp_all

theorem norm_packetValue_le (h : ℝ) (k : Label) (x : Plane)
    (B : BinaryQuad) (ξ : Fin 9 → ℝ) (w : ℂ) :
    ‖packetValue h k x B ξ w‖ ≤ ‖w‖ := by
  simp only [packetValue,masked]
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg w

theorem packet_partition {J : Type} [Fintype J] {T : Finset Label} {M h D R L K : ℝ}
    (hh : 0 < h) (ξ : Fin 9 → ℝ)
    (hann : R ≤ 1 + coordinateL2Norm ξ ∧ 1 + coordinateL2Norm ξ < 2*R)
    (x : J → Plane) (B : J → Frame) (a b : J → ℝ) (F : J → ℂ)
    (hown : ∀ j, F j ≠ 0 →
      coordinateL2Norm (planarRawBinaryJetCoordinates ξ (x j) (B j).val).1 ≤ L*K →
        shortRange D R (a j) ∧ Owned T M h (b j)
          (planarRawBinaryJetCoordinates ξ (x j) (B j).val)) :
    (∑ j ∈ Finset.univ.filter (fun j => shortRange D R (a j)),
       ∑ k ∈ keep T M (1/4) h (b j),
         masked (packetWindow R L K h k (x j) (B j).val ξ)
           (packetValue h k (x j) (B j).val ξ (F j))) +
    (∑ j, masked (L*K < coordinateL2Norm
      (planarRawBinaryJetCoordinates ξ (x j) (B j).val).1) (F j)) = ∑ j, F j := by
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hlo : coordinateL2Norm (planarRawBinaryJetCoordinates ξ (x j) (B j).val).1 ≤ L*K
  · by_cases hz : F j = 0
    · simp [packetValue,masked,hz]
    obtain ⟨hr,k,⟨hk,hb⟩,hu⟩ := hown j hz hlo
    rw [if_pos hr,Finset.sum_eq_single_of_mem k hk]
    · have h₃ := planarHigherJetCell_subset_cell3 h hh k hb
      simp [packetWindow,packetValue,masked,hann,hlo,hb,h₃,not_lt_of_ge hlo]
    · intro l hl hne
      have hn : planarHigherJetEncode
          (planarRawBinaryJetCoordinates ξ (x j) (B j).val).2.1
          (planarRawBinaryJetCoordinates ξ (x j) (B j).val).2.2 ∉ planarHigherJetCell h l :=
        fun hm => hne (hu l ⟨hl,hm⟩)
      simp [packetValue,masked,hn]
  · simp [packetWindow,masked,hlo,lt_of_not_ge hlo]

#print axioms packetValue_sum
#print axioms norm_packetValue_le
#print axioms packet_partition
end PaperI.PlanarPacket.Retained
