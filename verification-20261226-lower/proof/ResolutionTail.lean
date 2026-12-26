import AdaptiveTail
/-!
Paper II II559–599 and II624–665. The full coefficient-independent family
uses actual selected membership and literal linear and cubic cutoffs.
-/
open PaperI
noncomputable section
namespace PaperII.AdaptiveTail
section Grouping
variable {ι δ : Type*} [Fintype δ] [DecidableEq δ] [DecidableEq ι]

def fullGroups (J s : Finset ι) (shape : ι → δ) (p : ι → Parent)
    (K : ℝ) (P : CoefficientSpace 3) : ℂ :=
  ∑ d, ((∑ i ∈ J.filter (fun i => shape i = d),
      if i ∈ s ∧ eta K < (p i).u P ∧ (p i).ell P ≤ K then (p i).value P else 0) +
    (∑ i ∈ J.filter (fun i => shape i = d),
      if i ∈ s ∧ (p i).u P ≤ eta K ∧ (p i).ell P ≤ small K then (p i).value P else 0))

theorem insert_selected (J s : Finset ι) (hs : s ⊆ J) (shape : ι → δ)
    (p : ι → Parent) (K : ℝ) (P : CoefficientSpace 3) :
    fullGroups J s shape p K P = groups s shape p K P := by
  have hf : J.filter (fun i => i ∈ s) = s := by
    ext i
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩
  unfold fullGroups groups
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise, Finset.sum_fiberwise,
      Finset.sum_add_distrib, Finset.sum_fiberwise, Finset.sum_fiberwise]
  congr 1
  · conv_rhs => rw [← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i ∈ s <;> simp [h, Parent.above]
  · conv_rhs => rw [← hf, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : i ∈ s <;> simp [h, Parent.below]

end Grouping

/-- II573 transfers ambient support and compactness to the pieces. -/
theorem support_transfer (a f : PhysicalSpace → ℂ) (ψ : PhysicalSpace → ℝ) (C : ℝ)
    (ha : HasCompactSupport a) (hb : ∀ x, ‖f x‖ ≤ C * ‖a x‖ * ψ x) :
    HasCompactSupport f ∧ tsupport f ⊆ tsupport ψ := by
  constructor
  · apply HasCompactSupport.of_support_subset_isCompact ha.isCompact
    apply Set.Subset.trans _ (subset_tsupport a)
    intro x hx
    change f x ≠ 0 at hx
    change a x ≠ 0
    intro hz
    have h := hb x
    rw [hz, norm_zero, mul_zero, zero_mul] at h
    exact hx (norm_le_zero_iff.mp h)
  · apply closure_mono
    intro x hx
    change f x ≠ 0 at hx
    change ψ x ≠ 0
    intro hz
    have h := hb x
    rw [hz, mul_zero] at h
    exact hx (norm_le_zero_iff.mp h)

/-- Inputs at one selected index from II246, II564, II567, II573 and II576.
    The amplitude bound is on the physical function. The support condition is
    the cutoff containment in its own physical ellipsoid. -/
structure ResolutionData (q : Bounds) (N : ℕ) (K W : ℝ) (P : CoefficientSpace 3)
    (U : PositiveFrame) (j : Parent) (a : PhysicalSpace → ℂ)
    (ψ : PhysicalSpace → ℝ) (C : ℝ) : Prop where
  forward : euclideanFrameOperatorNorm (U.val⁻¹ * j.B.val) ≤ q.A
  backward : euclideanFrameOperatorNorm (j.B.val⁻¹ * U.val) ≤ q.A
  jets : jetTensorHSNorm P j.c U.val 2 + jetTensorHSNorm P j.c U.val 3 ≤ q.M
  pos : 0 < j.r
  lower : q.b * Real.sqrt (lam K W q.C₀) / (eta K + jetTensorHSNorm P j.c U.val 3) ≤ j.r
  upper : j.r ≤ q.D * Real.sqrt (lam K W q.C₀) / eta K
  smooth : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) j.a
  domination : ∀ x, ‖j.a x‖ ≤ C * ‖a x‖ * ψ x
  support : tsupport ψ ⊆ frameBall j.c (q.H * j.r) j.B.val
  deriv : ∀ z, ∀ n ≤ N, ‖iteratedFDeriv ℝ n j.amp z‖ ≤ q.Bamp

theorem relative_of_operator {A : ℝ} (ha : 1 ≤ A) (U V : PositiveFrame)
    (h : euclideanFrameOperatorNorm (U.val⁻¹ * V.val) ≤ A) : relative U V A := by
  refine ⟨U.val⁻¹ * V.val, ?_, ?_⟩
  · exact (Matrix.mul_nonsing_inv_cancel_left U.val V.val
      (isUnit_iff_ne_zero.mpr U.property.ne')).symm
  · exact frame_entry_le_of_euclidean_bound _ _
      ((euclideanFrameOperatorNorm_le_iff _ _ (zero_le_one.trans ha)).mp h)

theorem ResolutionData.selected {q N K W P U j a ψ C}
    (h : ResolutionData q N K W P U j a ψ C) (ha : HasCompactSupport a) :
    Selected q N K W P U j := by
  obtain ⟨hc, hs⟩ := support_transfer a j.a ψ C ha h.domination
  refine ⟨relative_of_operator q.ha _ _ h.forward, relative_of_operator q.ha _ _ h.backward,
    (total_eq P j.c U).trans_le h.jets, h.pos, h.lower, h.upper, ⟨h.smooth,hc⟩,
    ?_, fun z _ => h.deriv z⟩
  intro z hz
  exact le_of_lt (affine_pullback_tsupport_norm_lt j.a j.c j.B j.r q.H
    h.pos (zero_lt_one.trans_le q.hh) (hs.trans h.support) hz)

/-- II651 in the original parameterization. Each j in J is a distinct label.
    The parameter W = log(C_X R) need only be at least one. The assertion
    holds for arbitrary cubic P admitting the resolution supplied on ‖P‖ ≤ 2R. -/
theorem adaptive_linear_tail (q : Bounds) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι δ : Type*} [Fintype δ] [DecidableEq δ] [DecidableEq ι]
        (J s : Finset ι) (shape : ι → δ) (p : ι → Parent)
        (U : PhysicalSpace → PositiveFrame) (a : PhysicalSpace → ℂ)
        (ψ : ι → PhysicalSpace → ℝ) (Cdom : ℝ)
        (K R C_X : ℝ) (P : CoefficientSpace 3),
      q.K₀ ≤ K → 1 ≤ Real.log (C_X * R) → s ⊆ J → HasCompactSupport a →
      (∀ i ∈ s, ResolutionData q N K (Real.log (C_X * R)) P (U (p i).c) (p i) a (ψ i) Cdom) →
      (∀ x, a x = ∑ i ∈ s, (p i).a x) →
      (∑ i ∈ s, (p i).r ^ 3 * (p i).B.val.det) ≤ q.V →
      ‖amplitudeIntegral a P - fullGroups J s shape p K P‖ ≤
        C * (K ^ ((1:ℝ)/12) / Real.log (C_X * R)) ^ (-(N : ℤ)) := by
  obtain ⟨C, hC, ht⟩ := large_linear_terms_after_grouping q N
  refine ⟨C, hC, ?_⟩
  intro ι δ _ _ _ J s shape p U a ψ Cdom K R C_X P hk hw hs ha h hid hm
  rw [insert_selected J s hs]
  exact ht s shape p U a K _ P hk hw (fun i hi => (h i hi).selected ha) hid hm

#print axioms insert_selected
#print axioms support_transfer
#print axioms relative_of_operator
#print axioms ResolutionData.selected
#print axioms adaptive_linear_tail
#check adaptive_linear_tail
end PaperII.AdaptiveTail
