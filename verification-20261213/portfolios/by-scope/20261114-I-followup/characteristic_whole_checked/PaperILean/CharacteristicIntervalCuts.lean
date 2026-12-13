import PaperILean.CharacteristicCrossings
import PaperILean.FiniteExceptionalCuts
import PaperILean.ScalarFrontierTopology108
import PaperILean.FiniteConnectedCover

noncomputable section

namespace PaperI.Characteristic

open Set Filter Topology
open scoped Topology

/-- Consecutive intervals of a finite set of real cuts, indexed by left endpoint. -/
def gapAfter (C : Finset ℝ) (u : ℝ) : Set ℝ :=
  if h : (C.filter (u < ·)).Nonempty then Ioo u ((C.filter (u < ·)).min' h) else ∅

theorem gapAfter_ordConnected (C : Finset ℝ) (u : ℝ) :
    OrdConnected (gapAfter C u) := by
  classical
  unfold gapAfter
  split
  · exact ordConnected_Ioo
  · exact ordConnected_empty

theorem gapAfter_description (C : Finset ℝ) {u v : ℝ}
    (hv : v ∈ C) (huv : u < v) (hgap : ∀ c ∈ C, c ∉ Ioo u v) :
    gapAfter C u = Ioo u v := by
  classical
  let R := C.filter (u < ·)
  have hvR : v ∈ R := Finset.mem_filter.mpr ⟨hv,huv⟩
  let hR : R.Nonempty := ⟨v,hvR⟩
  rw [gapAfter, dif_pos hR]
  have he : R.min' hR = v := by
    apply le_antisymm (R.min'_le _ hvR)
    obtain ⟨hmem,hlt⟩ := Finset.mem_filter.mp (R.min'_mem hR)
    exact le_of_not_gt (fun h => hgap _ hmem ⟨hlt,h⟩)
  exact congrArg (Ioo u) he

theorem gapAfter_cases (C : Finset ℝ) (u : ℝ) :
    gapAfter C u = ∅ ∨ ∃ v ∈ C, u < v ∧ gapAfter C u = Ioo u v ∧
      ∀ c ∈ C, c ∉ Ioo u v := by
  classical
  by_cases hR : (C.filter (u < ·)).Nonempty
  · let R := C.filter (u < ·)
    let v := R.min' hR
    have hv : v ∈ C ∧ u < v := Finset.mem_filter.mp (R.min'_mem hR)
    refine Or.inr ⟨v,hv.1,hv.2,by rw [gapAfter,dif_pos hR],?_⟩
    intro c hc hucv
    have hvc := R.min'_le c (Finset.mem_filter.mpr ⟨hc,hucv.1⟩)
    exact (not_lt_of_ge hvc) hucv.2
  · exact Or.inl (by rw [gapAfter,dif_neg hR])

/-- Each interior point omitted by the cut set lies in one consecutive open interval. -/
theorem exists_gap_of_mem_Ioo {C : Finset ℝ} {a b x : ℝ}
    (ha : a ∈ C) (hb : b ∈ C) (hx : x ∈ Ioo a b) (hnot : x ∉ C) :
    ∃ u ∈ C, ∃ v ∈ C, x ∈ Ioo u v ∧ ∀ c ∈ C, c ∉ Ioo u v := by
  classical
  let L := C.filter (· < x)
  let R := C.filter (x < ·)
  let hL : L.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hx.1⟩⟩
  let hR : R.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨hb,hx.2⟩⟩
  let u := L.max' hL
  let v := R.min' hR
  have hu : u ∈ C ∧ u < x := Finset.mem_filter.mp (L.max'_mem hL)
  have hv : v ∈ C ∧ x < v := Finset.mem_filter.mp (R.min'_mem hR)
  refine ⟨u,hu.1,v,hv.1,⟨hu.2,hv.2⟩,?_⟩
  intro c hc hcuv
  rcases lt_trichotomy c x with hcx | rfl | hxc
  · exact (not_lt_of_ge (L.le_max' _ (Finset.mem_filter.mpr ⟨hc,hcx⟩))) hcuv.1
  · exact hnot hc
  · exact (not_lt_of_ge (R.min'_le _ (Finset.mem_filter.mpr ⟨hc,hxc⟩))) hcuv.2

/-- Local constancy on the consecutive intervals controls the actual frontier. -/
theorem frontier_subset_cuts {S : Set ℝ} {C : Finset ℝ} {a b : ℝ}
    (ha : a ∈ C) (hb : b ∈ C) (hS : S ⊆ Ioo a b)
    (hTruth : ∀ u ∈ C, ∀ v ∈ C, u < v → (∀ c ∈ C, c ∉ Ioo u v) →
      Ioo u v ⊆ S ∨ Ioo u v ⊆ Sᶜ) :
    frontier S ⊆ C := by
  intro x hx
  by_contra hxc
  have hclos := closure_mono (hS.trans Ioo_subset_Icc_self) hx.1
  have hClos : x ∈ Icc a b := by simpa only [isClosed_Icc.closure_eq] using hclos
  have hx' : x ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hClos.1 (by rintro rfl; exact hxc ha),
      lt_of_le_of_ne hClos.2 (by rintro rfl; exact hxc hb)⟩
  obtain ⟨u,hu,v,hv,hxuv,hgap⟩ := exists_gap_of_mem_Ioo ha hb hx' hxc
  rcases hTruth u hu v hv (hxuv.1.trans hxuv.2) hgap with hyes | hno
  · exact hx.2 ((interior_maximal hyes isOpen_Ioo) hxuv)
  · have hInt : x ∈ interior Sᶜ := (interior_maximal hno isOpen_Ioo) hxuv
    rw [interior_compl] at hInt
    exact hInt hx.1

theorem gap_truth_of_frontier_subset_cuts {S : Set ℝ} {C : Finset ℝ} {u v : ℝ}
    (hS : frontier S ⊆ C) (hgap : ∀ c ∈ C, c ∉ Ioo u v) :
    Ioo u v ⊆ S ∨ Ioo u v ⊆ Sᶜ :=
  preconnected_subset_or_subset_compl_of_avoids_frontier isPreconnected_Ioo
    (fun x hx hxf => hgap x (hS hxf) hx)

/-- If the truth set is contained in a bounded time interval and its frontier
lies in a finite cut set containing both endpoints, then its actual number of
connected components is at most twice the number of cuts. -/
theorem components_le_of_frontier_subset_cuts {S : Set ℝ} {C : Finset ℝ} {a b : ℝ}
    (ha : a ∈ C) (hb : b ∈ C) (hS : S ⊆ Icc a b) (hF : frontier S ⊆ C) :
    Finite (ConnectedComponents S) ∧ Nat.card (ConnectedComponents S) ≤ 2 * C.card := by
  classical
  let U : C × Bool → Set ℝ := fun i =>
    if i.2 then gapAfter C i.1 else {(i.1 : ℝ)}
  have hpre (i : C × Bool) : IsPreconnected (S ∩ U i) := by
    rcases i with ⟨⟨u,hu⟩,o⟩
    cases o
    · change IsPreconnected (S ∩ {u})
      exact (Set.subsingleton_singleton.anti inter_subset_right).isPreconnected
    · change IsPreconnected (S ∩ gapAfter C u)
      rcases gapAfter_cases C u with h | ⟨v,hv,huv,he,hgap⟩
      · simp [h,isPreconnected_empty]
      · rw [he]
        rcases gap_truth_of_frontier_subset_cuts hF hgap with hyes | hno
        · rw [inter_eq_right.mpr hyes]
          exact isPreconnected_Ioo
        · suffices S ∩ Ioo u v = ∅ by rw [this]; exact isPreconnected_empty
          exact Set.eq_empty_iff_forall_not_mem.mpr (fun x hx => hno hx.2 hx.1)
  have hcover (x : S) : ∃ i : C × Bool, (x : ℝ) ∈ U i := by
    by_cases hx : (x : ℝ) ∈ C
    · exact ⟨⟨⟨x,hx⟩,false⟩,by simp [U]⟩
    · have h := hS x.property
      have h' : (x : ℝ) ∈ Ioo a b := ⟨lt_of_le_of_ne h.1 (by
        intro hxa; exact hx (hxa ▸ ha)),lt_of_le_of_ne h.2 (by
        intro hxb; exact hx (hxb.symm ▸ hb))⟩
      obtain ⟨u,hu,v,hv,hxuv,hgap⟩ := exists_gap_of_mem_Ioo ha hb h' hx
      exact ⟨⟨⟨u,hu⟩,true⟩,by
        simpa only [U,if_true,gapAfter_description C hv (hxuv.1.trans hxuv.2) hgap] using hxuv⟩
  have hc := finite_connectedComponents_and_card_le_of_finite_preconnected_cover
    (fun i => Subtype.val ⁻¹' U i : C × Bool → Set S)
    (fun i => by
      apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
      change IsPreconnected (Subtype.val '' (Subtype.val ⁻¹' U i : Set S))
      rw [image_preimage_eq_inter_range,Subtype.range_val]
      rw [inter_comm]
      exact hpre i) hcover
  refine ⟨hc.1,hc.2.trans_eq ?_⟩
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

end PaperI.Characteristic
