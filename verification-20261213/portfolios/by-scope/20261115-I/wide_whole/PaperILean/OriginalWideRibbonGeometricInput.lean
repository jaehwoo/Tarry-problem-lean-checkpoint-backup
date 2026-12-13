import PaperILean.OriginalWideRibbonModeratePhase

/-! One original fixed-anchor coefficient set with its complete prepared
moderate corridors. The endpoint cover is assembled in the fixed anchor
frame, with no choice of a measurable phase-dependent preparation needed. -/

noncomputable section
namespace PaperI.WideRibbon
open Set Filter MeasureTheory BoundedCharacteristic ModerateCorridor CommonNullAssignment
open OrderMIncidence OriginalHaarWindowMeasures
open scoped Topology ENNReal Matrix

structure OriginalWideCoefficientSet (ι : Type) [DecidableEq ι] (k m : ℕ) (P w H : ℝ)
    (e ratePow comparePow fmtSize fmtDegree u pp sp winSize winDegree winPow : ℕ) where
  phases : Set (CoefficientSpace k)
  anchor : Fin 6 → ℝ
  ribbons : ∀ F∈phases,
    Nonempty (OriginalWideModeratePhase (ι:=ι) m F anchor P w H e ratePow comparePow fmtSize fmtDegree u pp sp)
  window : Set (CoefficientSpace k)
  window_measurable : MeasurableSet window
  window_members : ∀ F∈phases, originalUpperCoefficientPullback F anchor∈window
  window_signs : Finset (MvPolynomial (MonomialIndex k) ℝ)
  window_count : window_signs.card≤winSize
  window_degree : ∀ q∈window_signs,q.totalDegree≤winDegree
  window_format : PolynomialSignDetermined window_signs window
  window_norm : ∀ F∈window, coefficientEuclideanNorm F≤P^(winPow:ℝ)
  window_pivot : ∀ F∈window, P^(-(winPow:ℝ))≤originalHaarPhysicalLeastSingularValue .H0 F

/-- Build the actual incidence input from the original selected null branch,
moderate certificate, and fixed geometric chart. -/
theorem OriginalWideCoefficientSet.incidence {ι : Type} [DecidableEq ι] {k m : ℕ}
    {P w H : ℝ} {e ratePow comparePow fmtSize fmtDegree u pp sp winSize winDegree winPow nPow hp : ℕ}
    (X : OriginalWideCoefficientSet ι k m P w H e ratePow comparePow fmtSize fmtDegree u pp sp winSize winDegree winPow)
    (hm : 2≤m) (hk : m+2≤k) (hP : 2≤P) (hH : 1≤H) (hWide : H≤w)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions)
    (hBudget : nullOriginalNormalBudget k≤P^nPow)
    (hHaar : ∀ J g₀, subgroupHaar (activeSubgroup .null)
      (orbitCosetWindow (activeSubgroup .null) X.window J g₀ false)≤ENNReal.ofReal (P^hp)) :
    ∃ G : WideGeometricIncidence k m hm hk P w H (e+max ratePow comparePow+4)
        (e+e*(2*k)+(u+max nPow (ratePow+2))) pp sp (3*(max ratePow comparePow)+e+11) hp,
      G.phases=(fun F => originalUpperCoefficientPullback F X.anchor) '' X.phases := by
  classical
  have hP₀ : 0<P := by linarith
  have hH₀ : 0<H := by linarith
  have hw : 1≤w := hH.trans hWide
  have hw₀ : 0<w := by linarith
  let F₀ := fun F : CoefficientSpace k => originalUpperCoefficientPullback F X.anchor
  let Q := fun F : X.phases => Classical.choice (X.ribbons F F.property)
  have hs (F : X.phases) := (Q F).regular_good hCell hHardt hQE hNash hPiece hP hw hH hWide
  choose U hSub hArea hΓ using hs
  let G : Set (PhysicalCoordinates k) :=
    {z | ∃ F : X.phases, ∃ p∈U F, z=(F₀ F,(Q F).physicalPoint p)}
  let a₀ := wideOriginalGoodArea P w H e
  have ha₀ : a₀≠0 := by
    refine (ENNReal.ofReal_pos.mpr ?_).ne'
    dsimp [a₀,wideOriginalGoodArea]
    positivity
  refine ⟨{
    phases := F₀ '' X.phases
    good := G
    a₀ := a₀
    a₀_pos := ha₀
    a₀_finite := ENNReal.ofReal_ne_top
    good_area := ?_
    candidate := wideCandidateWindow P w H ratePow comparePow
    candidate_measurable := wideCandidateWindow_measurable P w H ratePow comparePow
    candidateArea := wideCandidateArea P w H ratePow comparePow
    candidateArea_upper := (wideCandidateWindow_volume ratePow comparePow hP₀.le hw₀.le hH₀.le).le
    area_ratio := wideCandidateArea_ratio ratePow comparePow e hP hw₀.le hH₀.le
    window := X.window
    window_measurable := X.window_measurable
    haar_cap := hHaar
    physical_endpoints := ?_
  },rfl⟩
  · rintro _ ⟨f,hf,rfl⟩
    let j : X.phases := ⟨f,hf⟩
    exact (hArea j).trans (measure_mono (by
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨j,p,hp,rfl⟩))
  · rintro _ ⟨F,p,hp,rfl⟩
    let g := PaperII.EndpointRangesWhole.fixedEndpointFrame X.anchor (Q F).c (Q F).d
      (point (Q F).Γ p)
    let c := originalGaussGraphPullback X.anchor (fun v : Fin 2→ℝ => (Q F).c (v 0,v 1))
    obtain ⟨hpt,hr,hCand,hEnd⟩ := (Q F).point hm (by omega) hP hw hH hWide hBudget p
      (hSub F hp) (hΓ F p hp)
    exact ⟨g,c,fixedFrameRibbonSeed X.anchor (Q F).Γ,hpt,hr,hCand,X.window_members F F.property,hEnd⟩

end PaperI.WideRibbon
