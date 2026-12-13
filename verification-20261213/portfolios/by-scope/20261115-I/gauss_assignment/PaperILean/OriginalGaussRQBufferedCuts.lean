import PaperILean.OriginalGaussRQRetainedTags
import PaperILean.OriginalGaussCutTagFormat

/-! Buffered charts of the full actual Gauss root around each preannounced cut. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

theorem gauss_cutCollar_box {I : Set ℝ} {c : ℝ → OriginalGaussPlane} {T r : ℝ}
    (hbox : c '' I ⊆ planarCoordinateBox T) : originalGaussCutCollar I c r ⊆ planarCoordinateBox (T+r) := by
  intro a ha i
  obtain ⟨t,ht,hb⟩ := mem_iUnion₂.mp ha
  have hh := mem_ball.mp hb
  have hdist := (dist_pi_lt_iff (dist_nonneg.trans_lt hh)).mp hh i
  have hi : |a i - c t i| < r := by simpa only [Real.dist_eq] using hdist
  have hT := hbox ⟨t,ht,rfl⟩ i
  have hA : |a i| ≤ |a i - c t i| + |c t i| := by simpa only [sub_add_cancel] using abs_add (a i - c t i) (c t i)
  linarith only [hA,hi,hT]

def gaussMonotoneChartDomain {α : Type} {P : Set ((α ⊕ Fin 2) → ℝ)}
    {S : Set (OriginalGaussCutVariables α → ℝ)} {C : CylindricalFiniteGraphCover 2 P S}
    (tag : GaussMonotoneLiftTag C) : Set ((OriginalGaussCutParameters α ⊕ Fin 2) → ℝ) :=
  originalGaussCutCollarFamily (projectionDomain tag.graph)

theorem gauss_monotoneChartDomain_definable {α : Type} [Finite α] {P : Set ((α ⊕ Fin 2) → ℝ)}
    {S : Set (OriginalGaussCutVariables α → ℝ)} {C : CylindricalFiniteGraphCover 2 P S}
    (tag : GaussMonotoneLiftTag C) :
    (univ : Set ℝ).Definable Language.ring (gaussMonotoneChartDomain tag) :=
  originalGaussCutCollarFamily_definable (realDefinable_exists tag.graph_def)

theorem gauss_actual_tag_buffered_cut {α : Type} {P : Set ((α ⊕ Fin 2) → ℝ)}
    {S : Set (OriginalGaussCutVariables α → ℝ)} {C : CylindricalFiniteGraphCover 2 P S}
    (tag : GaussMonotoneLiftTag C) (p : α → ℝ)
    {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (inner outer : OriginalGaussPlane → OriginalGaussPlane → Prop) (r T : ℝ) (hr : 0 < r)
    (hbox : projectionFiber P p ⊆ planarCoordinateBox T)
    (hActual : ∀ a w, Sum.elim (Sum.elim p a) w ∈ S →
      originalGaussRelevantCutLift F n inner outer (projectionFiber P p) r a w) :
    ∃ D : OriginalGaussBufferedChart F n outer,
      D.domain = projectionFiber (gaussMonotoneChartDomain tag) (Sum.elim p (fun _ => r)) ∧
      D.domain ⊆ planarCoordinateBox (T+r) ∧
      ∀ a w z, dist a z ≤ r/4 → ∀ b, OriginalGaussRetainedBall F n outer a w (5*r) b →
        Sum.elim (Sum.elim p z) (b z) ∈ tag.graph → D.Eligible a w (r/4) := by
  obtain ⟨I,center,hI,hC,hCoord,hMon,hImg⟩ := tag.monotone_support p
  let root (t : ℝ) := C.sectionMap tag.parent (Sum.elim p (center t))
  have hSupport (t : ℝ) (ht : t ∈ I) : ∃ w : OriginalGaussPlane,
      Sum.elim (Sum.elim p (center t)) w ∈ tag.graph := by
    have : center t ∈ projectionFiber (projectionDomain tag.graph) p := by
      rw [hImg]
      exact ⟨t,ht,rfl⟩
    exact this
  have hT (t : ℝ) (ht : t ∈ I) : Sum.elim p (center t) ∈ C.domain tag.parent := by
    obtain ⟨w,hw⟩ := hSupport t ht
    exact (tag.graph_in_parent hw).1
  have hP (x : OriginalGaussPlane) (hx : x ∈ center '' I) : x ∈ projectionFiber P p := by
    obtain ⟨t,ht,rfl⟩ := hx
    exact C.domain_subset _ (hT t ht)
  have hRel (t : ℝ) (ht : t ∈ I) :
      originalGaussRelevantCutLift F n inner outer (projectionFiber P p) r (center t) (root t) := by
    exact hActual _ _ ((C.cover _ (C.domain_subset _ (hT t ht)) _).mpr ⟨tag.parent,hT t ht,rfl⟩)
  have hRoot : ContinuousOn root I := by
    have hG : Continuous (fun a : OriginalGaussPlane => Sum.elim p a) := by
      apply continuous_pi
      intro i
      cases i
      · exact continuous_const
      · exact continuous_apply _
    exact (C.continuousOn tag.parent).comp (hG.comp_continuousOn hC) hT
  have hB := gauss_cutCollar_box (c := center) (r := r) (fun a ha => hbox (hP a ha))
  have hBound := (planarCoordinateBox_euclidean_isBounded (T+r)).subset (image_mono hB)
  obtain ⟨D,hD,hNear⟩ := originalGauss_cut_chart_eligibility F n outer hI tag.direction center root
    hCoord hC hMon hRoot r hr hBound (fun t ht => originalGauss_relevant_cut_has_retained_ball
      F n inner outer (projectionFiber P p) r hr _ _ (hRel t ht))
  refine ⟨D,hD.trans (originalGaussCutCollarFamily_fiber _ p r I center hImg).symm, hD.symm ▸ hB,?_⟩
  intro a w z hNear' b hb hz
  have hpz : z ∈ projectionFiber (projectionDomain tag.graph) p := ⟨b z,hz⟩
  rw [hImg] at hpz
  obtain ⟨t,ht,rfl⟩ := hpz
  have hz' := (tag.graph_in_parent hz).2
  exact hNear t ht a w hNear' b hb hz'.symm

end PaperI
