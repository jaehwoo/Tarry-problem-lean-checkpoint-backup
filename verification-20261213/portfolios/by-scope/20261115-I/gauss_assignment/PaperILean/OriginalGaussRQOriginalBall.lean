import PaperILean.OriginalGaussRQCovariance
import PaperILean.OriginalGaussRQRadiusBound

/-! Actual original-frame launch and strict retention on a common ball. -/
noncomputable section
namespace PaperI
open Set Filter Metric
open scoped Topology Matrix

def gaussFramePhysicalCenter (q : PhysicalSpace) (B : PositiveFrame) (g : Fin 6 → ℝ) : PhysicalSpace :=
  q + B.val *ᵥ ![g 2,g 4,g 5]

def gaussOriginalInner {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3 → ℝ) (s : OriginalGaussWindowBounds)
    (models : Set (CoefficientSpace k)) (a w : OriginalGaussPlane) : Prop :=
  originalGaussParameterEquations F n (a,w) = 0 ∧
    ∃ M ∈ models,
      let g := originalGaussLiftFrame (n := n) F a w
      let B' := gauss_rqPositiveFrame B g
      OriginalGaussInnerTests s (originalUpperCoefficientPullback F g) M
        (gaussFramePhysicalCenter q B g) B' (gauss_rqSortedShape B') d
        (gaussRootNormalPivot F n a w) (gaussRootFirstCurvature F n a w) (gaussRootHessianDet F n a w)

def gaussOriginalOuter {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3 → ℝ) (s : OriginalGaussWindowBounds)
    (models : Set (CoefficientSpace k)) (a w : OriginalGaussPlane) : Prop :=
  ∃ M ∈ models, OriginalGaussOuterTests s
    (originalGaussAugmentedPullback F q B.val (originalGaussLiftFrame (n := n) F a w))
    M d B.val.det (gaussRootNormalPivot F n a w) (gaussRootFirstCurvature F n a w)
    (gaussRootHessianDet F n a w)

theorem gauss_actual_inner_original_ball (k : ℕ) :
    ∃ C L A : ℝ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ A ∧
      let R := gaussRQRadius C L A
      let ρ := gaussRQDisc C
      (∀ s K δ, 1 ≤ s.launchNorm → 1 ≤ K → 0 < δ → 0 < R s K δ ∧ 0 < ρ s K δ) ∧
      ∀ (m : ℕ), 2 ≤ m → m ≤ k/2 →
      ∀ (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3 → ℝ)
        (s : OriginalGaussWindowBounds) (K δ : ℝ) (models : Set (CoefficientSpace k))
        (a w : OriginalGaussPlane),
      (∀ i, 0 < d i) → 1 ≤ K → 0 < δ → K⁻¹ ≤ δ → OriginalGaussWindowMargins s δ →
      gaussOriginalInner F (m-1) q B d s models a w →
      let g := originalGaussLiftFrame (n := m-1) F a w
      let J := originalUpperCoefficientPullback F g
      ∃ b : OriginalGaussPlane → OriginalGaussPlane,
        OriginalGaussRetainedBall F (m-1) (gaussOriginalOuter F (m-1) q B d s models) a w (R s K δ)
          (fun z => originalGaussRootTransport g (z-a) (b (z-a))) ∧
        (∀ t ∈ ball (0 : OriginalGaussPlane) (R s K δ),
          b t ∈ closedBall 0 (ρ s K δ) ∧ originalGaussParameterEquations J (m-1) (t,b t) = 0 ∧
          ∀ v ∈ closedBall (0 : OriginalGaussPlane) (ρ s K δ),
            originalGaussParameterEquations J (m-1) (t,v) = 0 → v = b t) ∧
        ∀ z ∈ ball a (R s K δ),
          let u := originalGaussLiftFrame (n := m-1) J (z-a) (b (z-a))
          let w' := originalGaussRootTransport g (z-a) (b (z-a))
          originalGaussLiftFrame (n := m-1) F z w' = originalUpperAffineComp g u ∧ ‖u‖ ≤ 1/4 ∧
          0 < gaussRootNormalPivot F (m-1) z w' * gaussRootNormalPivot F (m-1) a w ∧
          0 < gaussRootFirstCurvature F (m-1) z w' * gaussRootFirstCurvature F (m-1) a w ∧
          0 < gaussRootHessianDet F (m-1) z w' * gaussRootHessianDet F (m-1) a w := by
  obtain ⟨C,L,A,hC,hL,hA,hR,hBall⟩ := gaussRQExactFullOuterBall k
  let R := gaussRQRadius C L A
  let ρ := gaussRQDisc C
  refine ⟨C,L,A,hC,hL,hA,hR,?_⟩
  intro m hm hmk F q B d s K δ models a w hd hK hδ hKδ hgap hInner g J
  obtain ⟨hzero,M,hM,hInner⟩ := hInner
  let B' := gauss_rqPositiveFrame B g
  let e := gauss_rqSortedShape B'
  obtain ⟨he,he₀,he₁⟩ := gauss_rqSortedShape_spec B'
  have hκL : K⁻¹ ≤ |gaussRootNormalPivot F (m-1) a w| :=
    hKδ.trans ((le_add_of_nonneg_left hgap.normalOut).trans (hgap.normal.trans hInner.normal))
  have hrL : K⁻¹ ≤ |gaussRootFirstCurvature F (m-1) a w| :=
    hKδ.trans ((le_add_of_nonneg_left hgap.curvatureOut).trans (hgap.curvature.trans hInner.curvature))
  have hΔL : K⁻¹ ≤ |gaussRootHessianDet F (m-1) a w| :=
    hKδ.trans ((le_add_of_nonneg_left hgap.detOut).trans (hgap.det.trans hInner.determinant))
  have hKi : 0 < K⁻¹ := by positivity
  have hκ : gaussRootNormalPivot F (m-1) a w ≠ 0 := abs_pos.mp (hKi.trans_le hκL)
  have hr : gaussRootFirstCurvature F (m-1) a w ≠ 0 := abs_pos.mp (hKi.trans_le hrL)
  obtain ⟨_,c,hc₀,hc,hroot,hslope,_⟩ := originalGauss_rational_actual_regular_root F a w hzero hκ hr
  let Y := fun _ : OriginalGaussPlane => w 1
  have hc₂ : ContDiffAt ℝ 2 c ![Y a,a 1] := hc.of_le (by decide)
  have hX : originalNormalLift c ![Y a,a 1] = gaussRootPhysicalPoint a w := by
    change (![c ![w 1,a 1],w 1,a 1] : PhysicalSpace) = _
    rw [hc₀]
    rfl
  have hκeq : originalNormalPhase F m (originalNormalLift c ![Y a,a 1]) =
      gaussRootNormalPivot F (m-1) a w := by
    rw [hX,gaussRootNormalPivot,show m-1+1=m by omega]
  have hreq := gaussRootFirstCurvature_eq F a w c hc₀ hc₂ hroot hκ
  have hΔeq := gaussRootHessianDet_eq F a w c hc₀ hc₂ hroot hκ
  have hw : (![c ![Y a,a 1],Y a] : OriginalGaussPlane) = w := by
    change (![c ![w 1,a 1],w 1] : OriginalGaussPlane) = _
    rw [hc₀]
    ext i
    fin_cases i <;> rfl
  have hκg : originalNormalPhase F (m-1+1) (originalNormalLift c ![Y a,a 1]) ≠ 0 := by
    rwa [show m-1+1=m by omega,hκeq]
  have hg := originalGaussLiftFrame_eq (n := m-1) F c Y a hc₂ hroot hκg
  rw [hw] at hg
  change g = originalGaussFrameField c Y a at hg
  have hInner' : OriginalGaussInnerTests s (originalUpperCoefficientPullback F (originalGaussFrameField c Y a)) M
      (gaussFramePhysicalCenter q B g) B' e d
      (originalNormalPhase F m (originalNormalLift c ![Y a,a 1])) (originalGaussR c ![Y a,a 1])
      ((originalGaussGraphHessian c ![Y a,a 1]).det) := by
    rw [← hg,hκeq,← hreq,← hΔeq]
    exact hInner
  obtain ⟨b,hb₀,hcont,hB,hU,hstart,hC⟩ := hBall m hm hmk F M c Y a
    (gaussFramePhysicalCenter q B g) B' e d s K δ he he₀ he₁ hd hK hδ hgap hc₂ hroot hslope
    (hκeq.symm ▸ hκL) (hreq ▸ hrL) (hΔeq ▸ hΔL) hInner'
  rw [← hg] at hB hU hstart hC
  have hTrans (z : OriginalGaussPlane) : originalGaussParameterTranslate g (z-a) = z := by
    rw [originalGaussParameterTranslate_eq_add]
    have hOrigin : (![g 0,g 5] : OriginalGaussPlane) = a := by
      ext i
      fin_cases i <;> rfl
    rw [hOrigin,sub_add_cancel]
  have hRel (z : OriginalGaussPlane) (hz : z ∈ ball a (R s K δ)) : z-a ∈ ball 0 (R s K δ) := by
    rw [mem_ball,dist_zero_right,← dist_eq_norm]
    exact hz
  have hκnorm (t v : OriginalGaussPlane) : gaussRootNormalPivot J (m-1) t v =
      originalNormalPhase J m ![v 0,v 1,t 1] := by
    rw [gaussRootNormalPivot,show m-1+1=m by omega]
    rfl
  have hAt (z : OriginalGaussPlane) (hz : z ∈ ball a (R s K δ)) := hB (z-a) (hRel z hz)
  refine ⟨b,⟨hstart.trans hw,hC,?_⟩,?_,?_⟩
  · intro z hz
    obtain ⟨hz₀,hdisc,hreg,hframe,hclose,hOuter,hκsign,hrsign,hΔsign⟩ := hAt z hz
    rw [add_sub_cancel] at hreg hframe
    refine ⟨hreg,M,hM,?_⟩
    rw [hframe,gauss_augmented_pullback_comp]
    have hnonzero : gaussRootNormalPivot J (m-1) (z-a) (b (z-a)) ≠ 0 := by
      intro h
      have hh := (hκnorm (z-a) (b (z-a))).symm.trans h
      rw [hh,zero_mul] at hκsign
      exact (lt_irrefl _ hκsign)
    obtain ⟨hκ',hr',hΔ'⟩ := gauss_actual_root_pivots_transport F (by omega : 1 ≤ m-1) g
      (z-a) (b (z-a)) hz₀ hnonzero
    rw [hTrans] at hκ' hr' hΔ'
    rw [hκ',hr',hΔ',← gauss_rqPositiveFrame_det B g]
    rw [hκnorm]
    exact hOuter
  · intro t ht
    have H := hB t ht
    exact ⟨H.2.1,H.1,hU t ht⟩
  · intro z hz u w'
    obtain ⟨hz₀,hdisc,hreg,hframe,hclose,hOuter,hκsign,hrsign,hΔsign⟩ := hAt z hz
    rw [add_sub_cancel] at hframe
    have hnonzero : gaussRootNormalPivot J (m-1) (z-a) (b (z-a)) ≠ 0 := by
      intro h
      have hh := (hκnorm (z-a) (b (z-a))).symm.trans h
      rw [hh,zero_mul] at hκsign
      exact (lt_irrefl _ hκsign)
    obtain ⟨hκ',hr',hΔ'⟩ := gauss_actual_root_pivots_transport F (by omega : 1 ≤ m-1) g
      (z-a) (b (z-a)) hz₀ hnonzero
    rw [hTrans] at hκ' hr' hΔ'
    change gaussRootNormalPivot F (m-1) z w' = _ at hκ'
    change gaussRootFirstCurvature F (m-1) z w' = _ at hr'
    change gaussRootHessianDet F (m-1) z w' = _ at hΔ'
    refine ⟨hframe,hclose,?_,?_,?_⟩
    · rw [hκ',← hκeq]
      rwa [hκnorm]
    · rw [hr',hreq]
      exact hrsign
    · rw [hΔ',hΔeq]
      exact hΔsign

end PaperI
