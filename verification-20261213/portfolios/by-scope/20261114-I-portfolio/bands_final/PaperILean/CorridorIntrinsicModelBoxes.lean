import PaperILean.CorridorIntrinsicPacking

/-! Model boxes contained in path balls. Reuse the saved intrinsic reach and arc
mesh. The finite packing argument below generalizes the same maximal packing
and boundary argument to measurable subsets of the balls. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

open Classical

namespace PaperI.CorridorBands

open PaperI.BoundedCharacteristic

private theorem interior_neighborhood_subset
    {C E : Set Plane} {d : Plane → ℝ} {p : Plane} {r : ℝ}
    (hC : IsOpen C) (hp : p ∈ C)
    (hfar : ∀ x ∈ frontier C, ¬ IntrinsicReach E d p x r) :
    intrinsicNeighborhood E d p r ⊆ C := by
  intro q hq
  by_contra hqC
  obtain ⟨x,hx,hpx⟩ := IntrinsicReach.meets_frontier hC hp hqC hq
  exact hfar x hx hpx

private theorem separated_neighborhoods_disjoint
    {E : Set Plane} {d : Plane → ℝ} {p q : Plane} {r : ℝ} (hr : 0 ≤ r)
    (hsep : ¬ IntrinsicReach E d p q (2*r)) :
    Disjoint (intrinsicNeighborhood E d p r) (intrinsicNeighborhood E d q r) := by
  apply disjoint_left.mpr
  intro x hx hy
  apply hsep
  simpa only [two_mul] using IntrinsicReach.trans hr hr hx (IntrinsicReach.symm hy)

private theorem bounded_label_cover {ι J : Type} [DecidableEq ι]
    {L : Finset ι} {S : Finset J} {rel : J → ι → Prop} {M : ℝ}
    (hlocal : ∀ j ∈ S, ((L.filter (rel j)).card : ℝ) ≤ M)
    (hcover : ∀ i ∈ L, ∃ j ∈ S, rel j i) :
    (L.card : ℝ) ≤ (S.card : ℝ) * M := by
  classical
  calc
    (L.card : ℝ) ≤ ((S.biUnion fun j => L.filter (rel j)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun i hi => by
        obtain ⟨j,hj,hr⟩ := hcover i hi
        exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_filter.mpr ⟨hi,hr⟩⟩)
    _ ≤ ↑(∑ j ∈ S, (L.filter (rel j)).card) := by
      exact_mod_cast Finset.card_biUnion_le
    _ = ∑ j ∈ S, ((L.filter (rel j)).card : ℝ) := by norm_cast
    _ ≤ ∑ _j ∈ S, M := Finset.sum_le_sum hlocal
    _ = (S.card : ℝ)*M := by simp

private theorem disjoint_area_card_bound {ι : Type} {C : Set Plane}
    {s : Finset ι} {V : ι → Set Plane} {a : ℝ}
    (hV : ∀ i ∈ s, MeasurableSet (V i))
    (hVc : ∀ i ∈ s, V i ⊆ C) (hVlo : ∀ i ∈ s, ENNReal.ofReal a ≤ volume (V i))
    (hdisj : (s : Set ι).PairwiseDisjoint V) (hfin : volume C ≠ ⊤) (ha : 0 < a) :
    (s.card : ℝ) ≤ volume.real C / a := by
  have hsum : (∑ i ∈ s, volume (V i)) ≤ volume C := by
    rw [← measure_biUnion_finset hdisj hV]
    exact measure_mono (iUnion₂_subset hVc)
  have hpoint (i : ι) (hi : i ∈ s) : volume (V i) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (hVc i hi))
  have hlo := Finset.sum_le_sum (fun i hi => (ENNReal.ofReal_le_iff_le_toReal (hpoint i hi)).mp (hVlo i hi))
  have hhi := (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hsum) hfin).mpr hsum
  rw [ENNReal.toReal_sum hpoint] at hhi
  have hboth := hlo.trans hhi
  rw [Finset.sum_const, nsmul_eq_mul] at hboth
  exact (le_div_iff₀ ha).mpr hboth

/-- Interior packing uses measurable model boxes contained in the actual path balls. -/
private theorem corridor_interior_model_box_count {ι : Type} [DecidableEq ι] {C E : Set Plane}
    {d : Plane → ℝ} {center : ι → Plane} {L : Finset ι} {r a M : ℝ}
    (hC : IsOpen C) (hCE : C ⊆ E) (hfinite : volume C ≠ ⊤)
    (hr : 0 < r) (ha : 0 < a) (hM : 0 ≤ M)
    (hcenter : ∀ i ∈ L, center i ∈ C)
    (hfar : ∀ i ∈ L, ∀ x ∈ frontier C, ¬ IntrinsicReach E d (center i) x r)
    (boxes : ι → Set Plane) (hbox : ∀ i ∈ L, boxes i ⊆ intrinsicNeighborhood E d (center i) r)
    (hball : ∀ i ∈ L, MeasurableSet (boxes i))
    (harea : ∀ i ∈ L, ENNReal.ofReal a ≤ volume (boxes i))
    (hlocal : ∀ i ∈ L, ((L.filter fun j => IntrinsicReach E d (center i) (center j) (2*r)).card : ℝ) ≤ M) :
    (L.card : ℝ) ≤ M * (volume.real C / a) := by
  classical
  let separated := fun (s : Finset ι) => s ⊆ L ∧ (s : Set ι).Pairwise
    (fun i j => ¬ IntrinsicReach E d (center i) (center j) (2*r))
  have hbound (s : Finset ι) (hs : separated s) : s.card ≤ L.card := Finset.card_le_card hs.1
  obtain ⟨s,hs,hmax⟩ := exists_finset_max_card separated
    (by simp [separated]) L.card hbound
  have hcover (j : ι) (hj : j ∈ L) :
      ∃ i ∈ s, IntrinsicReach E d (center i) (center j) (2*r) := by
    by_cases hjs : j ∈ s
    · exact ⟨j,hjs,intrinsicReach_refl (hCE (hcenter j hj)) (by positivity)⟩
    by_contra! hn
    have hnew : separated (insert j s) := by
      refine ⟨Finset.insert_subset_iff.mpr ⟨hj,hs.1⟩,?_⟩
      rw [Finset.coe_insert,Set.pairwise_insert]
      exact ⟨hs.2,fun i hi _ => ⟨fun h => hn i hi h.symm,hn i hi⟩⟩
    have h := hmax (insert j s) hnew
    simp [Finset.card_insert_of_not_mem hjs] at h
  have hnum := disjoint_area_card_bound
    (s := s) (V := boxes)
    (fun i hi => hball i (hs.1 hi))
    (fun i hi => (hbox i (hs.1 hi)).trans
      (interior_neighborhood_subset hC (hcenter i (hs.1 hi)) (hfar i (hs.1 hi))))
    (fun i hi => harea i (hs.1 hi))
    (fun i hi j hj hij => (separated_neighborhoods_disjoint hr.le (hs.2 hi hj hij)).mono
      (hbox i (hs.1 hi)) (hbox j (hs.1 hj)))
    hfinite ha
  calc
    (L.card : ℝ) ≤ (s.card : ℝ) * M :=
      bounded_label_cover (S := s) (rel := fun i j => IntrinsicReach E d (center i) (center j) (2*r))
        (fun i hi => hlocal i (hs.1 hi)) hcover
    _ ≤ M * (volume.real C / a) := by rw [mul_comm M]; exact mul_le_mul_of_nonneg_right hnum hM

private theorem near_boundary_label_count {ι : Type} [DecidableEq ι] {E : Set Plane}
    {d : Plane → ℝ} {center : ι → Plane} {L : Finset ι} {M : Finset Plane} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K)
    (hcover : ∀ i ∈ L, ∃ p ∈ M, IntrinsicReach E d p (center i) (2*r))
    (hlocal : ∀ i ∈ L, ((L.filter fun j => IntrinsicReach E d (center i) (center j) (4*r)).card : ℝ) ≤ K) :
    (L.card : ℝ) ≤ (M.card : ℝ)*K := by
  classical
  apply bounded_label_cover (S := M) (rel := fun p i => IntrinsicReach E d p (center i) (2*r)) ?_ hcover
  intro p hp
  let F := L.filter fun i => IntrinsicReach E d p (center i) (2*r)
  change (F.card : ℝ) ≤ K
  by_cases he : F.Nonempty
  · obtain ⟨i,hi⟩ := he
    obtain ⟨hiL,hir⟩ := Finset.mem_filter.mp hi
    have hsub : F ⊆ L.filter fun j => IntrinsicReach E d (center i) (center j) (4*r) := by
      intro j hj
      obtain ⟨hjL,hjr⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨hjL,?_⟩
      have hx := IntrinsicReach.trans (by positivity : 0 ≤ 2*r) (by positivity)
        hir.symm hjr
      convert hx using 1
      ring
    exact (show (F.card : ℝ) ≤ ((L.filter fun j =>
      IntrinsicReach E d (center i) (center j) (4*r)).card : ℝ) by
      exact_mod_cast Finset.card_le_card hsub).trans (hlocal i hiL)
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp only [Finset.card_empty,Nat.cast_zero]
    exact hK

private theorem boundary_arc_mesh_family
    {J : Type} [Fintype J] {E : Set Plane} {d : Plane → ℝ}
    {γ : J → ℝ → Plane} {T : J → ℝ} {r : ℝ} (hr : 0 < r)
    (hγ : ∀ j, ACPath (γ j) (T j)) (hE : ∀ j, MapsTo (γ j) (Icc 0 (T j)) E)
    (hI : ∀ j, IntervalIntegrable (coframeSpeed d (γ j)) volume 0 (T j))
    (hT : ∀ j, 0 ≤ T j) :
    ∃ M : Finset Plane,
      (M.card : ℝ) ≤ (Fintype.card J : ℝ) + (∑ j, coframeLength d (γ j) (T j)) / r ∧
      ∀ j t, t ∈ Icc 0 (T j) → ∃ p ∈ M, IntrinsicReach E d p (γ j t) r := by
  classical
  choose M hcard _ hmesh using fun j =>
    intrinsic_arc_mesh hr (hγ j) (hE j) (hI j) (hT j)
  let U := Finset.univ.biUnion M
  refine ⟨U,?_,?_⟩
  · calc
      (U.card : ℝ) ≤ ∑ j, ((M j).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := M))
      _ ≤ ∑ j, (coframeLength d (γ j) (T j) / r + 1) :=
        Finset.sum_le_sum fun j _ => hcard j
      _ = (Fintype.card J : ℝ) + (∑ j, coframeLength d (γ j) (T j)) / r := by
        rw [Finset.sum_add_distrib, ←Finset.sum_div]
        simp [add_comm]
  · intro j t ht
    obtain ⟨p,hp,hrp⟩ := hmesh j t ht
    exact ⟨p,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hp⟩,hrp⟩

/-- The original-index estimate using measurable fixed-radius model neighborhoods. -/
theorem corridor_model_box_count {ι J : Type} [DecidableEq ι] [Fintype J]
    {C E : Set Plane} {d : Plane → ℝ} {center : ι → Plane} {L : Finset ι}
    {γ : J → ℝ → Plane} {T : J → ℝ} {r a K : ℝ}
    (hC : IsOpen C) (hCE : C ⊆ E) (hfinite : volume C ≠ ⊤)
    (hr : 0 < r) (ha : 0 < a) (hK : 0 ≤ K)
    (hcenter : ∀ i ∈ L, center i ∈ C)
    (hboundary : frontier C = ⋃ j, γ j '' Icc 0 (T j))
    (hγ : ∀ j, ACPath (γ j) (T j)) (hE : ∀ j, MapsTo (γ j) (Icc 0 (T j)) E)
    (hI : ∀ j, IntervalIntegrable (coframeSpeed d (γ j)) volume 0 (T j))
    (hT : ∀ j, 0 ≤ T j)
    (boxes : ι → Set Plane) (hbox : ∀ i ∈ L, boxes i ⊆ intrinsicNeighborhood E d (center i) r)
    (hball : ∀ i ∈ L, MeasurableSet (boxes i))
    (harea : ∀ i ∈ L, ENNReal.ofReal a ≤ volume (boxes i))
    (hlocal : ∀ i ∈ L, ((L.filter fun j => IntrinsicReach E d (center i) (center j) (4*r)).card : ℝ) ≤ K) :
    (L.card : ℝ) ≤ K * (volume.real C / a + Fintype.card J +
      (∑ j, coframeLength d (γ j) (T j)) / r) := by
  classical
  let far (i : ι) := ∀ x ∈ frontier C, ¬ IntrinsicReach E d (center i) x r
  let Lint := L.filter far
  let Lbd := L.filter fun i => ¬ far i
  have hIcount := corridor_interior_model_box_count hC hCE hfinite hr ha hK
    (L := Lint) (center := center) (d := d)
    (fun i hi => hcenter i (Finset.mem_filter.mp hi).1)
    (fun i hi => (Finset.mem_filter.mp hi).2) boxes
    (fun i hi => hbox i (Finset.mem_filter.mp hi).1)
    (fun i hi => hball i (Finset.mem_filter.mp hi).1)
    (fun i hi => harea i (Finset.mem_filter.mp hi).1)
    (fun i hi => (show ((Lint.filter fun j =>
      IntrinsicReach E d (center i) (center j) (2*r)).card : ℝ) ≤
      ((L.filter fun j => IntrinsicReach E d (center i) (center j) (4*r)).card : ℝ) by
      exact_mod_cast Finset.card_le_card (fun j hj => by
        obtain ⟨hjI,hjr⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjI).1,hjr.mono (by linarith)⟩)).trans
        (hlocal i (Finset.mem_filter.mp hi).1))
  obtain ⟨M,hM,hm⟩ := boundary_arc_mesh_family hr hγ hE hI hT
  have hBcount := near_boundary_label_count hr hK (L := Lbd) (M := M) (center := center) (d := d)
    (fun i hi => by
      have hnear := (Finset.mem_filter.mp hi).2
      change ¬ (∀ x ∈ frontier C, ¬ IntrinsicReach E d (center i) x r) at hnear
      push_neg at hnear
      obtain ⟨x,hx,hix⟩ := hnear
      rw [hboundary] at hx
      obtain ⟨j,t,ht,rfl⟩ := mem_iUnion.mp hx
      obtain ⟨p,hp,hpγ⟩ := hm j t ht
      exact ⟨p,hp,by simpa only [two_mul] using
        IntrinsicReach.trans hr.le hr.le hpγ hix.symm⟩)
    (fun i hi => (show ((Lbd.filter fun j =>
      IntrinsicReach E d (center i) (center j) (4*r)).card : ℝ) ≤
      ((L.filter fun j => IntrinsicReach E d (center i) (center j) (4*r)).card : ℝ) by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (hlocal i (Finset.mem_filter.mp hi).1))
  have hsplit : (L.card : ℝ) = (Lint.card : ℝ) + (Lbd.card : ℝ) := by
    exact_mod_cast (Finset.filter_card_add_filter_neg_card_eq_card (s := L) far).symm
  rw [hsplit]
  have hB := hBcount.trans (mul_le_mul_of_nonneg_right hM hK)
  calc
    (Lint.card : ℝ) + (Lbd.card : ℝ) ≤
      K * (volume.real C / a) +
        ((Fintype.card J : ℝ) + (∑ j, coframeLength d (γ j) (T j)) / r) * K :=
      add_le_add hIcount hB
    _ = _ := by ring

end PaperI.CorridorBands
