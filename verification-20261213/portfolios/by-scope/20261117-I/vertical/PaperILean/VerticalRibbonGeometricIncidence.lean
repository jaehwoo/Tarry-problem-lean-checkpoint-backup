import PaperILean.VerticalRibbonOriginalPhase

noncomputable section
namespace PaperI.VerticalRibbon

open Set Filter MeasureTheory ModerateCorridor CommonNullAssignment WideRibbon
open OrderMIncidence OrderMSlice OriginalHaarWindowMeasures StrongAtlasActualConstantColumn
open scoped Topology ENNReal Matrix

structure VerticalGeometricIncidence (k m : ℕ) (hm : 2≤m) (hk : m+2≤k)
    (P W L : ℝ) (seedPow widthPow pivotPow slopePow pointPow haarPow : ℕ) where
  phases : Set (CoefficientSpace k)
  good : Set (PhysicalCoordinates k)
  a₀ : ℝ≥0∞
  a₀_pos : a₀≠0
  a₀_finite : a₀≠∞
  good_area : ∀ F∈phases, a₀≤(volume : Measure Center) {v | (F,v)∈good}
  candidate : Set Center
  candidate_measurable : MeasurableSet candidate
  candidateArea : ℝ≥0∞
  candidateArea_upper : volume candidate≤candidateArea
  area_ratio : candidateArea≤a₀*ENNReal.ofReal (P^pointPow*L^2*(L/W))
  window : Set (CoefficientSpace k)
  window_measurable : MeasurableSet window
  haar_cap : ∀ J g₀, subgroupHaar (activeSubgroup .null)
    (orbitCosetWindow (activeSubgroup .null) window J g₀ false)≤ENNReal.ofReal (P^haarPow)
  physical_endpoints : ∀ q∈good, ∃ (g : Fin 6 → ℝ) (c : Tangent → ℝ) (Γ : ℝ → ℝ),
    q.2=![g 4,g 5] ∧
    (∀ i, originalUpperCoefficientPullback q.1 g (rowIndex .null hm (by omega) i)=0) ∧
    (endpointHaarPair g).2∈candidate ∧ q.1∈window ∧
    VerticalEndpointData m (originalUpperCoefficientPullback q.1 g) (originalGaussGraphPullback g c)
      (centeredSeed Γ g) P W L (P^seedPow*(L/W)) widthPow pivotPow slopePow

structure OriginalVerticalCoefficientSet (ι : Type) [DecidableEq ι] (k m : ℕ) (P W L : ℝ)
    (e ratePow comparePow fmtSize fmtDegree u pp sp seedPow winSize winDegree winPow : ℕ) where
  phases : Set (CoefficientSpace k)
  anchor : Fin 6 → ℝ
  ribbons : ∀ F∈phases,
    Nonempty (OriginalVerticalRibbonPhase (ι:=ι) m F anchor P W L e ratePow comparePow fmtSize fmtDegree u pp sp seedPow)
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
theorem OriginalVerticalCoefficientSet.incidence {ι : Type} [DecidableEq ι] {k m : ℕ}
    {P W L : ℝ} {e ratePow comparePow fmtSize fmtDegree u pp sp seedPow winSize winDegree winPow nPow hp : ℕ}
    (X : OriginalVerticalCoefficientSet ι k m P W L e ratePow comparePow fmtSize fmtDegree u pp sp seedPow winSize winDegree winPow)
    (hm : 2≤m) (hk : m+2≤k) (hmK : m≤k/2) (hP : 2≤P) (hW : 1≤W) (hWL : W≤L)
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions)
    (hBudget : nullOriginalNormalBudget k≤P^nPow)
    (hHaar : ∀ J g₀, subgroupHaar (activeSubgroup .null)
      (orbitCosetWindow (activeSubgroup .null) X.window J g₀ false)≤ENNReal.ofReal (P^hp)) :
    ∃ G : VerticalGeometricIncidence k m hm hk P W L seedPow
        (e+(u+max nPow (ratePow+2))+e) pp sp (3*(max ratePow comparePow)+e+11) hp,
      G.phases=(fun F => originalUpperCoefficientPullback F X.anchor) '' X.phases := by
  classical
  have hP₀ : 0<P := by linarith
  have hL : 1≤L := hW.trans hWL
  have hL₀ : 0<L := by linarith
  have hW₀ : 0<W := by linarith
  let F₀ := fun F : CoefficientSpace k => originalUpperCoefficientPullback F X.anchor
  let Q := fun F : X.phases => Classical.choice (X.ribbons F F.property)
  have hs (F : X.phases) := (Q F).regular_good hCell hHardt hQE hNash hPiece hP hW hL hWL
  choose U hSub hArea hΓ using hs
  let G : Set (PhysicalCoordinates k) :=
    {z | ∃ F : X.phases, ∃ p∈U F, z=(F₀ F,(Q F).physicalPoint p)}
  let a₀ := verticalGoodArea L W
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
    candidate := verticalCandidateWindow P L e ratePow comparePow
    candidate_measurable := (verticalCandidateWindow_measure P L e ratePow comparePow hP₀.le hL₀.le).1
    candidateArea := volume (verticalCandidateWindow P L e ratePow comparePow)
    candidateArea_upper := le_rfl
    area_ratio := verticalCandidateWindow_ratio P L W e ratePow comparePow hP hL₀.le hW₀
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
    obtain ⟨hpt,hr,hCand,hEnd⟩ := (Q F).point hm (by omega) hmK hP hW hL hWL hBudget p
      (hSub F hp) (hΓ F p hp)
    exact ⟨g,c,fixedFrameRibbonSeed X.anchor (Q F).Γ,hpt,hr,hCand,X.window_members F F.property,hEnd⟩

end PaperI.VerticalRibbon
