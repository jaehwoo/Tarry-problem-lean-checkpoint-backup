import PaperILean.CorridorBandCoframe

/-! Original indexed packing for the actual graph corridor and its arcs. -/

namespace PaperI.CorridorBands

open Set MeasureTheory
open scoped ENNReal
open PaperI.BoundedCharacteristic
open Classical

noncomputable section

private def perimeterPath (a b : ℝ) (l r : ℝ → ℝ) (j : Fin 4) : ℝ → Plane :=
  ![corridorSide a l,corridorSide a r,corridorEnd a (l a),corridorEnd b (l b)] j

private def perimeterTime (a b : ℝ) (l r : ℝ → ℝ) (j : Fin 4) : ℝ :=
  ![b-a,b-a,r a-l a,r b-l b] j

private theorem frontier_perimeterPaths {a b : ℝ} {l r : ℝ → ℝ} (hab : a < b)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hlt : ∀ z ∈ Ioo a b, l z < r z) (hle : ∀ z ∈ Icc a b, l z ≤ r z) :
    frontier (graphCorridor a b l r) =
      ⋃ j : Fin 4, perimeterPath a b l r j '' Icc 0 (perimeterTime a b l r j) := by
  rw [frontier_graphCorridor hab hl hr hlt hle]
  ext p
  simp only [mem_union,mem_iUnion,Fin.exists_fin_succ,or_false,
    perimeterPath,perimeterTime,Fin.succ_zero_eq_one,Matrix.cons_val,Fin.zero_eta]
  constructor
  · tauto
  · rintro (h | h | h | h | ⟨j,_⟩) <;> try tauto
    exact Fin.elim0 j

private theorem end_coframeLength {d : Plane → ℝ} {z l T : ℝ} :
    coframeLength d (corridorEnd z l) T = T := by
  simp only [coframeLength,corridorEnd_coframeSpeed,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul,mul_one]

theorem graphCorridor_original_packing {ι : Type} [DecidableEq ι] {a b : ℝ} {l r : ℝ → ℝ}
    {E : Set Plane} {d : Plane → ℝ} {w₀ U T ρ area K : ℝ} (h : ActualCorridorBounds a b l r E d w₀ U T)
    {center : ι → Plane} {L : Finset ι} (hρ : 0 < ρ) (ha : 0 < area) (hK : 0 ≤ K)
    (hcenter : ∀ i ∈ L, center i ∈ graphCorridor a b l r)
    (hball : ∀ i ∈ L, MeasurableSet (intrinsicNeighborhood E d (center i) ρ))
    (harea : ∀ i ∈ L, ENNReal.ofReal area ≤ volume (intrinsicNeighborhood E d (center i) ρ))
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
  have hboundary := frontier_perimeterPaths h.hab h.left_cont h.right_cont h.sides_lt h.sides_le
  have hleft := acPath_corridorSide h.hab.le h.left_cont h.left_deriv
    (intervalIntegrable_deriv_of_one_sign h.hab.le h.left_cont h.left_deriv h.left_sign)
  have hright := acPath_corridorSide h.hab.le h.right_cont h.right_deriv
    (intervalIntegrable_deriv_of_one_sign h.hab.le h.right_cont h.right_deriv h.right_sign)
  have hγ : ∀ j, ACPath (perimeterPath a b l r j) (perimeterTime a b l r j) := by
    intro j
    fin_cases j
    · exact hleft
    · exact hright
    · exact corridorEnd_acPath _ _ _
    · exact corridorEnd_acPath _ _ _
  have hE : ∀ j, MapsTo (perimeterPath a b l r j) (Icc 0 (perimeterTime a b l r j)) E := by
    intro j t ht
    apply h.in_outer
    rw [← closure_graphCorridor h.hab h.left_cont h.right_cont h.sides_lt h.sides_le]
    apply frontier_subset_closure
    rw [hboundary]
    exact mem_iUnion.mpr ⟨j,mem_image_of_mem _ ht⟩
  have hbounds := actual_corridor_coframe_bounds h
  have hI : ∀ j, IntervalIntegrable (coframeSpeed d (perimeterPath a b l r j)) volume 0
      (perimeterTime a b l r j) := by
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
  have htime : ∀ j, 0 ≤ perimeterTime a b l r j := by
    intro j
    fin_cases j
    · exact sub_nonneg.mpr h.hab.le
    · exact sub_nonneg.mpr h.hab.le
    · exact sub_nonneg.mpr (h.sides_le a ⟨le_rfl,h.hab.le⟩)
    · exact sub_nonneg.mpr (h.sides_le b ⟨h.hab.le,le_rfl⟩)
  have hsum : (∑ j : Fin 4, coframeLength d (perimeterPath a b l r j) (perimeterTime a b l r j)) =
      actualCorridorPerimeter d a b l r := by
    rw [Fin.sum_univ_four]
    change coframeLength d (corridorSide a l) (b-a) + coframeLength d (corridorSide a r) (b-a) +
      coframeLength d (corridorEnd a (l a)) (r a-l a) + coframeLength d (corridorEnd b (l b)) (r b-l b) = _
    rw [end_coframeLength,end_coframeLength]
    rfl
  have hpack := corridor_label_count hO hCE hfin hρ ha hK hcenter hboundary hγ hE hI htime hball harea hlocal
  simpa only [hsum,Fintype.card_fin,Nat.cast_ofNat] using hpack

theorem closure_subset_outer_of_ACBuffer {A E : Set Plane} {d : Plane → ℝ} {M : ℝ}
    (hM : 0 < M) (hBuffer : ∀ p ∈ closure A, HasACBuffer E d p M) : closure A ⊆ E := by
  intro p hp
  by_contra he
  have hγ : ACPath (fun _ => p) 0 := by
    refine lipschitz_acPath ⟨0,?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    simp
  have hh := hBuffer p hp 0 (fun _ => p) ⟨le_rfl,rfl,hγ,by simp,he⟩
  have hzero : acLength d (fun _ => p) 0 = 0 := by simp [acLength]
  rw [hzero,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at hh
  linarith

end

end PaperI.CorridorBands
