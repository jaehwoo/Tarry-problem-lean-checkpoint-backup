import AdaptiveCarrier

/-! II576 and II595–599. Disjoint-core packing for supporting matrices
of variable radii. The comparison factor in Paper I was twelve. Here it
may be arbitrary and includes comparison of the radii. -/
open PaperI PaperII.DifferentialWeight MeasureTheory
open scoped Matrix.L2OpNorm Classical
noncomputable section
namespace PaperII.Adaptive

variable {ι : Type*}

def overlapBound (r L K : ℝ) := ((1 + 2*K)*L)^3 / r^3

theorem overlapBound_pos {r L K : ℝ} (hr : 0 < r) (hL : 0 < L) (hK : 0 < K) :
    0 < overlapBound r L K := by
  unfold overlapBound
  positivity

/-- The determinant sum is valid without a common scale for the original
labels. Each supporting frame already contains its own radius. -/
theorem frame_mass (s : Finset ι) (c : ι → PhysicalSpace) (B : ι → PositiveFrame)
    (r : ℝ) (hr : 0 < r) (U : Set PhysicalSpace) (hU : volume U ≠ ⊤)
    (hsub : ∀ i ∈ s, frameBall (c i) r (B i).val ⊆ U)
    (hd : (s : Set ι).PairwiseDisjoint fun i => frameBall (c i) r (B i).val) :
    ∑ i ∈ s, (B i).val.det ≤ volume.real U / (r^3 * volume.real physicalUnitBall) := by
  simpa only [one_pow, one_mul] using
    disjoint_frameBall_det_sum_le s c B r 1 hr one_pos U hU
      (by simpa only [mul_one] using hsub) (by simpa only [mul_one] using hd)

/-- Every larger ellipsoid in the overlap contains x. Use the one with
least determinant as reference, so there is no determinant loss. -/
theorem frame_overlap (s : Finset ι) (c : ι → PhysicalSpace) (B : ι → PositiveFrame)
    (r L K : ℝ) (hr : 0 < r) (hrL : r ≤ L) (hK : 0 < K)
    (hd : (s : Set ι).PairwiseDisjoint fun i => frameBall (c i) r (B i).val)
    (x : PhysicalSpace) (hx : ∀ i ∈ s, x ∈ frameBall (c i) L (B i).val)
    (hcmp : ∀ i ∈ s, ∀ j ∈ s, ‖(B i).val⁻¹ * (B j).val‖ ≤ K) :
    (s.card : ℝ) ≤ overlapBound r L K := by
  have hL := hr.trans_le hrL
  rcases s.eq_empty_or_nonempty with hem|hs
  · rw [hem, Finset.card_empty, Nat.cast_zero]
    exact (overlapBound_pos hr hL hK).le
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image s (fun i => (B i).val.det) hs
  let R := (1 + 2*K)*L
  have hR : 0 < R := by unfold R; positivity
  have sub (i : ι) (hi : i ∈ s) :
      frameBall (c i) r (B i).val ⊆ frameBall (c k) R (B k).val := by
    refine Set.Subset.trans ?_ (frameBall_intersection_capture (c k) (c i) (B k) (B i) L K
      hL hK (hcmp k hk i hi) ⟨x, hx k hk, hx i hi⟩)
    exact frameBall_mono_radius (c i) (B i) r L hr hrL
  refine le_of_mul_le_mul_right ?_ (B k).property
  calc
    _ = ∑ _i ∈ s, (B k).val.det := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, (B i).val.det := Finset.sum_le_sum hmin
    _ ≤ _ := frame_mass s c B r hr _ (by
        exact (frameBalls_volume_positive_finite (c k) R hR.ne' (B k)).2.1.ne) sub hd
    _ = overlapBound r L K * (B k).val.det := by
      rw [frameBall_volumeReal (c k) R hR.le (B k)]
      have hp := physicalUnitBall_volumeReal_pos
      change R^3 * (B k).val.det * _ / _ = R^3 / r^3 * _
      field_simp
      ring

/-- Overlap at every point, including the boundaries of the actual supports. -/
theorem adaptive_overlap (s : Finset ι) (j : ι → Label) (r L K : ℝ)
    (hr : 0 < r) (hrL : r ≤ L) (hK : 0 < K)
    (hb : ∀ i ∈ s, Bump L (j i))
    (hd : (s : Set ι).PairwiseDisjoint fun i => frameBall (j i).c r (carrier (j i)).val)
    (hcmp : ∀ i ∈ s, ∀ k ∈ s,
      (frameBall (j i).c L (carrier (j i)).val ∩
        frameBall (j k).c L (carrier (j k)).val).Nonempty →
      ‖(carrier (j i)).val⁻¹ * (carrier (j k)).val‖ ≤ K)
    (x : PhysicalSpace) :
    ((s.filter fun i => x ∈ tsupport (affineBump (j i).φ (j i).c (j i).ρ (j i).B)).card : ℝ)
      ≤ overlapBound r L K := by
  let S := s.filter fun i => x ∈ tsupport (affineBump (j i).φ (j i).c (j i).ρ (j i).B)
  have hs : S ⊆ s := Finset.filter_subset _ _
  have hx (i : ι) (hi : i ∈ S) : x ∈ frameBall (j i).c L (carrier (j i)).val := by
    have h := hb i (hs hi)
    rw [carrier_ball _ _ h.pos]
    exact affineBump_tsupport_subset _ L (hr.trans_le hrL) h.support _ _ h.pos _
      (Finset.mem_filter.mp hi).2
  refine frame_overlap S (fun i => (j i).c) (fun i => carrier (j i)) r L K hr hrL hK ?_ x hx ?_
  · exact Set.Pairwise.mono (show (S : Set ι) ⊆ (s : Set ι) from hs) hd
  · exact fun i hi k hk => hcmp i (hs hi) k (hs hk) ⟨x, hx i hi, hx k hk⟩

def massBound (X : Set PhysicalSpace) (r : ℝ) :=
  volume.real (Metric.cthickening r X) / (r^3 * volume.real physicalUnitBall)

/-- The enlargement depends only on the core factor and fixed bounded center
set. This companion estimate uses no intersection comparison. -/
theorem adaptive_mass (s : Finset ι) (j : ι → Label) (X : Set PhysicalSpace)
    (hX : Bornology.IsBounded X) (r : ℝ) (hr : 0 < r)
    (hc : ∀ i ∈ s, (j i).c ∈ X) (hp : ∀ i ∈ s, 0 < (j i).ρ)
    (hn : ∀ i ∈ s, (j i).ρ * ‖(j i).B.val‖ ≤ 1)
    (hd : (s : Set ι).PairwiseDisjoint fun i => frameBall (j i).c r (carrier (j i)).val) :
    ∑ i ∈ s, (j i).ρ^3 * (j i).B.val.det ≤ massBound X r := by
  have hu : Bornology.IsBounded (Metric.cthickening r X) :=
    hX.cthickening
  calc
    _ = ∑ i ∈ s, (carrier (j i)).val.det :=
      Finset.sum_congr rfl (fun i hi => (carrier_det _ (hp i hi)).symm)
    _ ≤ _ := by
      refine frame_mass s (fun i => (j i).c) (fun i => carrier (j i)) r hr _
        hu.measure_lt_top.ne ?_ hd
      intro i hi
      have hnorm := (carrier_norm _ (hp i hi)).trans_le (hn i hi)
      exact Set.Subset.trans (frameBall_subset_closed (j i).c r (carrier (j i)).val)
        (frameClosedBall_subset_cthickening X (hc i hi) r r (abs_of_pos hr).le _ hnorm)
#print axioms frame_mass
#print axioms frame_overlap
#print axioms adaptive_overlap
#print axioms adaptive_mass
end PaperII.Adaptive
