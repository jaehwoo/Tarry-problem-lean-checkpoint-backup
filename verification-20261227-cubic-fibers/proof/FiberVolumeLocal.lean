import MeshCapArea

/-! S519–525. Change of variables with bounded regular fibers.
Smoothness is only required at points of the integration set. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open MeasureTheory Set
open scoped ENNReal
variable {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)} {s : Set (Fin d → ℝ)}

private theorem local_injective {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hx : detAt f x ≠ 0) :
    ∃ t : Set (Fin d → ℝ), IsOpen t ∧ x ∈ t ∧ InjOn f t := by
  let e := ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero hx).toContinuousLinearEquiv
  have h : HasStrictFDerivAt f (e : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) x :=
    hf.hasStrictFDerivAt le_rfl
  exact ⟨(h.toPartialHomeomorph f).source, (h.toPartialHomeomorph f).open_source,
    h.mem_toPartialHomeomorph_source, (h.toPartialHomeomorph f).injOn⟩

private theorem local_partition (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hs : MeasurableSet s)
    (h : ∀ x ∈ s, detAt f x ≠ 0) :
    ∃ a : ℕ → Set (Fin d → ℝ), s = ⋃ n, a n ∧ Pairwise (fun i j => Disjoint (a i) (a j)) ∧
      ∀ n, MeasurableSet (a n) ∧ a n ⊆ s ∧ InjOn f (a n) := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · exact ⟨fun _ => ∅, by simp [Pairwise]⟩
  haveI : Nonempty s := hn.to_subtype
  choose u hu xu ju using (fun x : s => local_injective (hf x.1 x.2) (h x.1 x.2))
  have hc : s ⊆ ⋃ x, u x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,xu ⟨x,hx⟩⟩
  obtain ⟨g,hg⟩ := (HereditarilyLindelof_LindelofSets s).indexed_countable_subcover u hu hc
  let v := fun n => s ∩ u (g n)
  refine ⟨disjointed v,?_,disjoint_disjointed v,fun n => ?_⟩
  · rw [iUnion_disjointed]
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨n,hn'⟩ := mem_iUnion.mp (hg hx)
    exact mem_iUnion.mpr ⟨n,hx,hn'⟩
  · have sub := disjointed_subset v n
    exact ⟨MeasurableSet.disjointed (fun k => hs.inter (hu (g k)).measurableSet) n,
      fun _ h' => (sub h').1, (ju (g n)).mono fun _ h' => (sub h').2⟩

theorem regular_area_bound (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hs : MeasurableSet s)
    (hr : ∀ x ∈ s, detAt f x ≠ 0) {N : ℕ} {U : Set (Fin d → ℝ)}
    (hN : FiberBound f U N) (hu : s ⊆ U) {W : Set (Fin d → ℝ)} (hw : MapsTo f s W) :
    (∫⁻ x in s, ENNReal.ofReal |detAt f x|) ≤ (N : ℝ≥0∞) * volume W := by
  obtain ⟨a,cov,dis,props⟩ := local_partition hf hs hr
  have hm (n : ℕ) : MeasurableSet (f '' a n) :=
    (props n).1.image_of_continuousOn_injOn (fun x hx =>
      (hf x ((props n).2.1 hx)).continuousAt.continuousWithinAt) (props n).2.2
  have eq (n : ℕ) : (∫⁻ x in a n, ENNReal.ofReal |detAt f x|) = volume (f '' a n) :=
    lintegral_abs_det_fderiv_eq_addHaar_image volume (f' := fderiv ℝ f) (props n).1
      (fun x hx => ((hf x ((props n).2.1 hx)).differentiableAt le_rfl).hasFDerivAt.hasFDerivWithinAt)
      (props n).2.2
  rw [cov, lintegral_iUnion (fun n => (props n).1) dis]
  simp_rw [eq]
  exact image_sum hN a dis (fun n => (props n).2.1.trans hu) hm
    (fun n x hx => hr x ((props n).2.1 hx))
    (fun n => image_subset_iff.mpr (fun _ hx => hw ((props n).2.1 hx)))

theorem local_volume_bound (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (hs : MeasurableSet s)
    {κ : ℝ} (hk : 0 < κ) (h : ∀ x ∈ s, κ ≤ |detAt f x|)
    {N : ℕ} {U : Set (Fin d → ℝ)} (hN : FiberBound f U N) (hu : s ⊆ U)
    {W : Set (Fin d → ℝ)} (hw : MapsTo f s W) :
    ENNReal.ofReal κ * volume s ≤ (N : ℝ≥0∞) * volume W := by
  have nz : ∀ x ∈ s, detAt f x ≠ 0 := fun x hx => abs_pos.mp (hk.trans_le (h x hx))
  refine le_trans ?_ (regular_area_bound hf hs nz hN hu hw)
  rw [← setLIntegral_const]
  exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (h x hx)


/-- An ordered coordinate projection, for arbitrary dimensions. -/
def coordProjection {k n : ℕ} (r : Fin k ↪ Fin n) (y : Fin n → ℝ) (i : Fin k) : ℝ := y (r i)

/-- Cover by the measurable sets on which a chosen minor is large.
The use of ordered coordinate projections only affects the dimensional factor. -/
theorem coordinate_volume_bound {k n N : ℕ} {F : (Fin k → ℝ) → (Fin n → ℝ)}
    {U E : Set (Fin k → ℝ)} (hu : IsOpen U) (he : MeasurableSet E) (heu : E ⊆ U)
    (hf : ∀ r : Fin k ↪ Fin n, ∀ x ∈ U, ContDiffAt ℝ 1 (coordProjection r ∘ F) x)
    (hb : ∀ r : Fin k ↪ Fin n, FiberBound (coordProjection r ∘ F) U N)
    {κ : ℝ} (hk : 0 < κ)
    (hm : ∀ x ∈ E, ∃ r : Fin k ↪ Fin n, κ ≤ |detAt (coordProjection r ∘ F) x|)
    {W : Set (Fin n → ℝ)} (hw : MapsTo F E W) {V : ℝ≥0∞}
    (hv : ∀ r : Fin k ↪ Fin n, volume (coordProjection r '' W) ≤ V) :
    volume E ≤ (Nat.card (Fin k ↪ Fin n) : ℝ≥0∞) * ((N : ℝ≥0∞) * V / ENNReal.ofReal κ) := by
  classical
  let R := Fin k ↪ Fin n
  letI : Fintype R := Fintype.ofFinite R
  let H := fun r : R => coordProjection r ∘ F
  let s := fun r : R => (fun x => |detAt (H r) x|) ⁻¹' Ici κ ∩ E
  have cover : E ⊆ ⋃ r, s r := by
    intro x hx
    obtain ⟨r,hr⟩ := hm x hx
    exact mem_iUnion.mpr ⟨r,hr,hx⟩
  have meas (r : R) : MeasurableSet (s r) := by
    have hC : ContDiffOn ℝ 1 (H r) U := fun x hx => (hf r x hx).contDiffWithinAt
    have hd : ContinuousOn (detAt (H r)) E := ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hC.continuousOn_fderiv_of_isOpen hu le_rfl).mono heu)
    obtain ⟨t,ht,eq⟩ := continuousOn_iff_isClosed.mp hd.abs (Ici κ) isClosed_Ici
    unfold s
    rw [eq]
    exact ht.measurableSet.inter he
  have single (r : R) : volume (s r) ≤ (N : ℝ≥0∞) * V / ENNReal.ofReal κ := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hk).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (local_volume_bound (s := s r) (f := H r)
      (fun x hx => hf r x (heu hx.2)) (meas r) hk (fun _ hx => hx.1) (hb r)
      (fun _ hx => heu hx.2) (W := coordProjection r '' W)
      (fun _ hx => mem_image_of_mem _ (hw hx.2))).trans (mul_le_mul_of_nonneg_left (hv r) (zero_le _))
  calc
    volume E ≤ ∑' r, volume (s r) := (measure_mono cover).trans (measure_iUnion_le _)
    _ ≤ ∑' _r : R, (N : ℝ≥0∞) * V / ENNReal.ofReal κ := ENNReal.tsum_le_tsum single
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

#print axioms regular_area_bound
#print axioms local_volume_bound
#print axioms coordinate_volume_bound
end PaperI.PlanarPacket.Projected

