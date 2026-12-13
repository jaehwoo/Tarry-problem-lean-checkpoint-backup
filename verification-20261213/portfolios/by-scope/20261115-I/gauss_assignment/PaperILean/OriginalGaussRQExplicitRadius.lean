import PaperILean.OriginalGaussFullWindows

/-! Extract the common radius from the saved full-window proof so that its
size, in the original polynomial parameters, can be tracked downstream. -/
noncomputable section
namespace PaperI
open Set Filter Metric
open scoped Topology Matrix

def gaussRQStep (A H δ : ℝ) : ℝ := min (1/4) (δ/(2*A*H))

def gaussRQDisc (C : ℝ) (s : OriginalGaussWindowBounds) (K _δ : ℝ) : ℝ :=
  1/(4*(2*K^3*C*s.launchNorm)*(C*s.launchNorm))

def gaussRQRadius (C L A : ℝ) (s : OriginalGaussWindowBounds) (K δ : ℝ) : ℝ :=
  let H := s.launchNorm
  let B := 2*K^3*C*H
  let E := C*H
  let η := gaussRQDisc C s K δ/(4*B*E)
  let M := L*H
  let V := 50*M^8*(2*K)^10
  let Q := 5*M^4*(2*K)^4
  let W := 1+2*M^2*(2*K)^2+V*(2*K)
  let J₀ := 1+L*H+4*Q*V+2*B*E
  originalGaussConditioningRadius η (min (δ/2) ((4*K)⁻¹)) J₀ (min (δ/2) ((2*K)⁻¹)) W (gaussRQStep A H δ)

private theorem gaussRQAbsoluteTestPerturb (x y innerL outerL innerU outerU δ : ℝ)
    (hδ : 0 < δ) (hl : outerL+δ ≤ innerL) (hu : innerU+δ ≤ outerU)
    (hxl : innerL ≤ |x|) (hxu : |x| ≤ innerU) (hxy : |y-x| ≤ δ/2) :
    outerL < |y| ∧ |y| < outerU := by
  have haux₁ : |x| ≤ |x-y|+|y| := by
    simpa only [sub_add_cancel] using abs_add (x-y) y
  have haux₂ : |y| ≤ |y-x|+|x| := by
    simpa only [sub_add_cancel] using abs_add (y-x) x
  rw [abs_sub_comm x y] at haux₁
  exact ⟨by linarith only [hδ,hl,hxl,hxy,haux₁],by linarith only [hδ,hu,hxu,hxy,haux₂]⟩

/-- Local I1305 endpoint, with the normal equality, unchanged selected
branch, all scalar pivots, and the complete augmented outer windows on
one positive radius. The common radius and root disc precede the phase,
the original root coordinates and the choice of same fixed anchor. -/
theorem gaussRQExactFullOuterBall (k : ℕ) :
    ∃ C L A : ℝ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ A ∧
      let R := gaussRQRadius C L A
      let ρ := gaussRQDisc C
      (∀ s K δ, 1 ≤ s.launchNorm → 1 ≤ K → 0 < δ → 0 < R s K δ ∧ 0 < ρ s K δ) ∧
      ∀ (m : ℕ), 2 ≤ m → m ≤ k/2 →
      ∀ (F Model : CoefficientSpace k) (c Y : OriginalGaussPlane → ℝ)
        (a : OriginalGaussPlane) (q : PhysicalSpace) (B : PositiveFrame) (e d : Fin 3 → ℝ)
        (s : OriginalGaussWindowBounds) (K δ : ℝ),
      HasFrameSingularValues B e → e 0 ≤ e 1 → e 1 ≤ e 2 → (∀ i, 0 < d i) →
      1 ≤ K → 0 < δ → OriginalGaussWindowMargins s δ →
      ContDiffAt ℝ 2 c ![Y a,a 1] →
      (∀ᶠ t in 𝓝 (![Y a,a 1] : OriginalGaussPlane),
        originalNormalPhase F (m-1) (originalNormalLift c t) = 0) →
      originalGaussCy c ![Y a,a 1] = a 0 →
      let u := ![Y a,a 1]
      let g := originalGaussFrameField c Y a
      let J := originalUpperCoefficientPullback F g
      let κ := originalNormalPhase F m (originalNormalLift c u)
      let r := originalGaussR c u
      let Δ := (originalGaussGraphHessian c u).det
      K⁻¹ ≤ |κ| → K⁻¹ ≤ |r| → K⁻¹ ≤ |Δ| →
      OriginalGaussInnerTests s J Model q B e d κ r Δ →
      ∃ b : OriginalGaussPlane → OriginalGaussPlane, b 0 = 0 ∧
        ContinuousOn b (ball 0 (R s K δ)) ∧
        (∀ q' ∈ ball (0 : OriginalGaussPlane) (R s K δ),
          let X : PhysicalSpace := ![b q' 0,b q' 1,q' 1]
          let w := originalGaussRootTransport g q' (b q')
          let u' := originalGaussLiftFrame (n := m-1) J q' (b q')
          let G := originalNormalPhase J (m-1)
          let S := originalGaussAugmentedPullback J q B.val u'
          let κ' := originalNormalPhase J m X
          let r' := originalGaussNormalHessian G X ![1,0] ![1,0]
          let Δ' := originalGaussReadoutHessianDet G X
          originalGaussParameterEquations J (m-1) (q',b q') = 0 ∧
          b q' ∈ closedBall 0 (ρ s K δ) ∧
          w ∈ originalGaussRegularRootSet F (m-1) ((a+q') 0) ((a+q') 1) ∧
          originalGaussLiftFrame (n := m-1) F (a+q') w = originalUpperAffineComp g u' ∧
          ‖u'‖ ≤ 1/4 ∧ OriginalGaussOuterTests s S Model d B.val.det κ' r' Δ' ∧
          0 < κ'*κ ∧ 0 < r'*r ∧ 0 < Δ'*Δ) ∧
        (∀ q' ∈ ball (0 : OriginalGaussPlane) (R s K δ), ∀ w ∈ closedBall (0 : OriginalGaussPlane) (ρ s K δ),
          originalGaussParameterEquations J (m-1) (q',w) = 0 → w = b q') ∧
        let b₀ := fun q' => originalGaussRootTransport g (q'-a) (b (q'-a))
        b₀ a = ![c ![Y a,a 1],Y a] ∧ ContinuousOn b₀ (ball a (R s K δ)) := by
  obtain ⟨C,L,hC,hL,hBall⟩ := originalGauss_quantitative_admissible_root_ball k
  obtain ⟨A,hA,hOuter⟩ := originalGauss_strict_outer_tests k
  let ε := gaussRQStep A
  let ρ := gaussRQDisc C
  let R := gaussRQRadius C L A
  have hεpos (H δ : ℝ) (hH : 1 ≤ H) (hδ : 0 < δ) : 0 < ε H δ := by
    dsimp only [ε,gaussRQStep]
    apply lt_min <;> positivity
  refine ⟨C,L,A,hC,hL,hA,?_,?_⟩
  · intro s K δ hH hK hδ
    have hε' := hεpos s.launchNorm δ hH hδ
    dsimp only [R,ρ,gaussRQDisc,gaussRQRadius,originalGaussConditioningRadius]
    constructor
    · apply lt_min
      · positivity
      · apply div_pos
        · apply lt_min <;> apply lt_min <;> try positivity
        · positivity
    · positivity
  · intro m hm hmk F Model c Y a q B e d s K δ he he₀ he₁ hd hK hδ hgaps hc hroot hslope
      u g J κ r Δ hκ hr hΔ hInner
    let H := s.launchNorm
    have hH : 1 ≤ H := hgaps.launchNorm
    have hε' := hεpos H δ hH hδ
    have hεQ : ε H δ ≤ 1/4 := min_le_left _ _
    have hSmall : A*H*(ε H δ) ≤ δ/2 := by
      have h₀ : 0 < A*H := by positivity
      apply (le_div_iff₀' h₀).mp
      exact (min_le_right (1/4) _).trans_eq (by field_simp; simp [mul_assoc])
    have hco : coefficientEuclideanNorm J ≤ H := by
      have hm₁ : 0 ≤ coefficientEuclideanNorm J := coefficientEuclideanNorm_nonneg J
      have hm₂ : 0 ≤ augmentedStateNorm (J,(q,B.val)) := augmentedStateNorm_nonneg _
      apply le_trans _ hInner.state
      apply (sq_le_sq₀ hm₁ hm₂).mp
      rw [augmentedStateNorm_sq_eq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    obtain ⟨_,b,hb₀,hb,hmove,hunique,hstart,hcont⟩ :=
      hBall m hm hmk F c Y a H K (δ/2) (ε H δ) hH hK (by positivity) hε' hc hroot hslope hco hκ hr hΔ
    refine ⟨b,hb₀,hb,?_,hunique,hstart,hcont⟩
    intro q' hq' X w u' G S κ' r' Δ'
    obtain ⟨hzero,hdisc,hreg,hframe,hclose,hκclose,hrclose,hΔclose,hκsign,hrsign,hΔsign⟩ := hmove q' hq'
    obtain ⟨hAug,hDef,hPos,hMat,hDet,hShape,hStop⟩ :=
      hOuter J Model q B e d he he₀ he₁ hd H s.outerNorm s.defectIn s.defectOut s.positionIn
        s.positionOut s.matrixIn s.matrixOut s.shapeInMin s.shapeOutMin s.shapeInMax s.shapeOutMax
        s.stopIn s.stopOut δ (ε H δ) hH hδ hε'.le hεQ hSmall hInner.state hgaps.augmented
        hInner.defect hgaps.defect hInner.position hgaps.position hInner.matrix hgaps.matrix
        hInner.shape hgaps.shapeSize hgaps.shapeOut hgaps.shapeMin hgaps.shapeMax
        hgaps.stopOut hgaps.stop hgaps.stopSize hInner.stop u' hclose
    have hK := gaussRQAbsoluteTestPerturb κ κ' _ _ _ _ δ hδ hgaps.normal hgaps.normalMax
      hInner.normal hInner.normalMax hκclose
    have hR := gaussRQAbsoluteTestPerturb r r' _ _ _ _ δ hδ hgaps.curvature hgaps.curvatureMax
      hInner.curvature hInner.curvatureMax hrclose
    have hΔ := gaussRQAbsoluteTestPerturb Δ Δ' _ _ _ _ δ hδ hgaps.det hgaps.detMax
      hInner.determinant hInner.determinantMax hΔclose
    exact ⟨hzero,hdisc,hreg,hframe,hclose.trans hεQ,
      ⟨hAug,hDef,hPos,hMat,hDet,hShape,hStop,hK,hR,hΔ⟩,hκsign,hrsign,hΔsign⟩

end PaperI
