import PaperILean.CorridorBandLocalCoframe
import PaperILean.CorridorBandPackingBounds
import PaperILean.CorridorIntrinsicModelBoxes

/-! Applying measurable local model boxes to the actual corridor boundary. -/

namespace PaperI.CorridorBands

open Set MeasureTheory
open scoped ENNReal
open PaperI.BoundedCharacteristic
open Classical

noncomputable section

private def model_perimeterPath (a b : ℝ) (l r : ℝ → ℝ) (j : Fin 4) : ℝ → Plane :=
  ![corridorSide a l,corridorSide a r,corridorEnd a (l a),corridorEnd b (l b)] j

private def model_perimeterTime (a b : ℝ) (l r : ℝ → ℝ) (j : Fin 4) : ℝ :=
  ![b-a,b-a,r a-l a,r b-l b] j

private theorem frontier_model_perimeterPaths {a b : ℝ} {l r : ℝ → ℝ} (hab : a < b)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hlt : ∀ z ∈ Ioo a b, l z < r z) (hle : ∀ z ∈ Icc a b, l z ≤ r z) :
    frontier (graphCorridor a b l r) =
      ⋃ j : Fin 4, model_perimeterPath a b l r j '' Icc 0 (model_perimeterTime a b l r j) := by
  rw [frontier_graphCorridor hab hl hr hlt hle]
  ext p
  simp only [mem_union,mem_iUnion,Fin.exists_fin_succ,or_false,
    model_perimeterPath,model_perimeterTime,Fin.succ_zero_eq_one,Matrix.cons_val,Fin.zero_eta]
  constructor
  · tauto
  · rintro (h | h | h | h | ⟨j,_⟩) <;> try tauto
    exact Fin.elim0 j

private theorem model_end_coframeLength {d : Plane → ℝ} {z l T : ℝ} :
    coframeLength d (corridorEnd z l) T = T := by
  simp only [coframeLength,corridorEnd_coframeSpeed,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_one]

theorem graphCorridor_model_box_packing {ι : Type} [DecidableEq ι] {a b : ℝ} {l r : ℝ → ℝ}
    {E : Set Plane} {d : Plane → ℝ} {w₀ U T ρ area K : ℝ} (h : LocalCorridorBounds a b l r E d w₀ U T)
    {center : ι → Plane} {L : Finset ι} (hρ : 0 < ρ) (ha : 0 < area) (hK : 0 ≤ K)
    (hcenter : ∀ i ∈ L, center i ∈ graphCorridor a b l r)
    (boxes : ι → Set Plane) (hbox : ∀ i ∈ L, boxes i ⊆ intrinsicNeighborhood E d (center i) ρ)
    (hball : ∀ i ∈ L, MeasurableSet (boxes i))
    (harea : ∀ i ∈ L, ENNReal.ofReal area ≤ volume (boxes i))
    (hlocal : ∀ i ∈ L, ((L.filter fun j => IntrinsicReach E d (center i) (center j) (4*ρ)).card : ℝ) ≤ K) :
    (L.card : ℝ) ≤ K * (volume.real (graphCorridor a b l r) / area + 4 +
      actualCorridorPerimeter d a b l r / ρ) := by
  have hO := graphCorridor_isOpen (h.left_cont.mono Ioo_subset_Icc_self)
    (h.right_cont.mono Ioo_subset_Icc_self)
  have hCE : graphCorridor a b l r ⊆ E :=
    fun _ hp => h.in_outer ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have hvol := graphCorridor_volume_bound h.hw₀ (h.left_cont.mono Ioo_subset_Icc_self)
    (h.right_cont.mono Ioo_subset_Icc_self) (fun z hz => by linarith [h.width_bound z (Ioo_subset_Icc_self hz)])
  have hfin : volume (graphCorridor a b l r) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  have hboundary := frontier_model_perimeterPaths h.hab h.left_cont h.right_cont h.sides_lt h.sides_le
  have hleft := acPath_corridorSide h.hab.le h.left_cont h.left_deriv
    (intervalIntegrable_deriv_of_one_sign h.hab.le h.left_cont h.left_deriv h.left_sign)
  have hright := acPath_corridorSide h.hab.le h.right_cont h.right_deriv
    (intervalIntegrable_deriv_of_one_sign h.hab.le h.right_cont h.right_deriv h.right_sign)
  have hγ : ∀ j, ACPath (model_perimeterPath a b l r j) (model_perimeterTime a b l r j) := by
    intro j
    fin_cases j
    · exact hleft
    · exact hright
    · exact corridorEnd_acPath _ _ _
    · exact corridorEnd_acPath _ _ _
  have hE : ∀ j, MapsTo (model_perimeterPath a b l r j) (Icc 0 (model_perimeterTime a b l r j)) E := by
    intro j t ht
    apply h.in_outer
    rw [← closure_graphCorridor h.hab h.left_cont h.right_cont h.sides_lt h.sides_le]
    apply frontier_subset_closure
    rw [hboundary]
    exact mem_iUnion.mpr ⟨j,mem_image_of_mem _ ht⟩
  have hbounds := local_corridor_coframe_bounds h
  have hI : ∀ j, IntervalIntegrable (coframeSpeed d (model_perimeterPath a b l r j)) volume 0
      (model_perimeterTime a b l r j) := by
    intro j
    fin_cases j
    · exact hbounds.1
    · exact hbounds.2.1
    · change IntervalIntegrable (coframeSpeed d (corridorEnd a (l a))) volume 0 _
      have he : coframeSpeed d (corridorEnd a (l a)) = fun _ => 1 := funext (corridorEnd_coframeSpeed d a (l a))
      rw [he]
      exact continuous_const.intervalIntegrable _ _
    · change IntervalIntegrable (coframeSpeed d (corridorEnd b (l b))) volume 0 _
      have he : coframeSpeed d (corridorEnd b (l b)) = fun _ => 1 := funext (corridorEnd_coframeSpeed d b (l b))
      rw [he]
      exact continuous_const.intervalIntegrable _ _
  have htime : ∀ j, 0 ≤ model_perimeterTime a b l r j := by
    intro j
    fin_cases j
    · exact sub_nonneg.mpr h.hab.le
    · exact sub_nonneg.mpr h.hab.le
    · exact sub_nonneg.mpr (h.sides_le a ⟨le_rfl,h.hab.le⟩)
    · exact sub_nonneg.mpr (h.sides_le b ⟨h.hab.le,le_rfl⟩)
  have hsum : (∑ j : Fin 4, coframeLength d (model_perimeterPath a b l r j) (model_perimeterTime a b l r j)) =
      actualCorridorPerimeter d a b l r := by
    rw [Fin.sum_univ_four]
    change coframeLength d (corridorSide a l) (b-a) + coframeLength d (corridorSide a r) (b-a) +
      coframeLength d (corridorEnd a (l a)) (r a-l a) + coframeLength d (corridorEnd b (l b)) (r b-l b) = _
    rw [model_end_coframeLength,model_end_coframeLength]
    rfl
  have hpack := corridor_model_box_count hO hCE hfin hρ ha hK hcenter hboundary hγ hE hI htime boxes hbox hball harea hlocal
  simpa only [hsum,Fintype.card_fin,Nat.cast_ofNat] using hpack

end

end PaperI.CorridorBands
