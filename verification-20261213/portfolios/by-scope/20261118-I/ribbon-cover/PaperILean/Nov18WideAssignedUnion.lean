import PaperILean.Nov18WideCommonBins
import PaperILean.Nov18CommonRibbonNative
import PaperILean.OriginalWideRibbonWhole

/-! Paper I I2861–2872. Integrate all wide ribbons in one nominal pair
of coordinate bins at the same original frame and assigned geometric scales.
Raw coordinate dimensions need not agree between witnesses. -/

noncomputable section
namespace PaperI.CommonTail
open Set Filter MeasureTheory WideRibbon CommonNullAssignment ModerateCorridor
open OrderMIncidence OriginalHaarWindowMeasures PaperII.EndpointRangesWhole
open scoped Topology ENNReal

section
variable {ι : Type} [DecidableEq ι] {k : ℕ}

/-- A witness specifies the actual original label, fixed frame and selected tag.
The raw coordinate dimensions of its complete ribbon remain part of this witness. -/
structure WideBinWitness (m : ℕ) (e rate comp fs fd u pp sp : ℕ)
    (anchor : Fin 6 → ℝ) (j : ι) (P S K w H : ℝ) (W : Set (CoefficientSpace k))
    (J : CoefficientSpace k) where
  original : CoefficientSpace k
  phase : OriginalRibbonPhase (ι:=ι) m original anchor P e rate comp fs fd u pp sp
  coeff : originalUpperCoefficientPullback original anchor=J
  member : J∈W
  label : phase.index=j
  area : phase.Q.scale.S=S
  aspect : phase.Q.scale.K=K
  wide : phase.height<phase.width
  width_lo : w≤phase.width
  width_hi : phase.width≤2*w
  height_lo : H≤phase.height
  height_hi : phase.height≤2*H

def wideNormalizedBin (m : ℕ) (e rate comp fs fd u pp sp : ℕ)
    (anchor : Fin 6 → ℝ) (j : ι) (P S K w H : ℝ) (W : Set (CoefficientSpace k)) :
    Set (CoefficientSpace k) :=
  {J | Nonempty (WideBinWitness m e rate comp fs fd u pp sp anchor j P S K w H W J)}

theorem wide_bin_incidence {m e rt cp fs fd u pp sp nPow hp : ℕ} {anchor : Fin 6 → ℝ}
    {j : ι} {P S K w H : ℝ} {W : Set (CoefficientSpace k)}
    (hm : 2≤m) (hk : m+2≤k) (hP : 2≤P) (hH : 1≤H) (hWH : H≤w)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hBudget : nullOriginalNormalBudget k≤P^nPow)
    (hW : MeasurableSet W)
    (hHaar : ∀ J g₀, subgroupHaar (activeSubgroup .null)
      (orbitCosetWindow (activeSubgroup .null) W J g₀ false)≤ENNReal.ofReal (P^hp)) :
    ∃ G : WideGeometricIncidence k m hm hk P w H
          (1*(2*k+4+3)+(e+max rt cp+4)) (1*(2*k+4+2)+(e+e*(2*k)+(u+max nPow (rt+2))))
          pp sp (3*(max rt cp+2)+e+11) hp,
      G.phases=wideNormalizedBin m e rt cp fs fd u pp sp anchor j P S K w H W := by
  let E := wideNormalizedBin m e rt cp fs fd u pp sp anchor j P S K w H W
  let Y (J : E) := Classical.choice J.property
  let X (J : E) := (Y J).phase
  have hsel (J : E) := (X J).good hP hQE hNash
  choose U hSub hArea hΓ using hsel
  let V : Set (PhysicalCoordinates k) := {z | ∃ J : E, ∃ q∈U J, z=(J.val,(X J).physicalPoint q)}
  have hP₁ : 1≤P := by linarith
  have hP₀ : 0<P := by linarith
  have hH₀ : 0<H := by linarith
  have hw₀ : 0<w := hH₀.trans_le hWH
  let a₀ := wideOriginalGoodArea P w H e
  have ha₀ : a₀≠0 := by
    apply (ENNReal.ofReal_pos.mpr _).ne'
    change 0<(P^e)⁻¹*w*H/2
    positivity
  let r := max rt cp + 2
  refine ⟨{
    phases := E
    good := V
    a₀ := a₀
    a₀_pos := ha₀
    a₀_finite := ENNReal.ofReal_ne_top
    candidate := wideCandidateWindow P w H r r
    candidate_measurable := wideCandidateWindow_measurable P w H r r
    candidateArea := wideCandidateArea P w H r r
    candidateArea_upper := (wideCandidateWindow_volume r r hP₀.le hw₀.le hH₀.le).le
    area_ratio := by simpa only [max_self] using wideCandidateArea_ratio r r e hP hw₀.le hH₀.le
    window := W
    window_measurable := hW
    haar_cap := hHaar
    good_area := ?_
    physical_endpoints := ?_
  },rfl⟩
  · intro f hf
    let J : E := ⟨f,hf⟩
    exact (wide_good_bin e hP₀.le hw₀.le hH₀.le (Y J).width_lo (Y J).height_lo).trans
      ((hArea J).trans (measure_mono (by
        rintro _ ⟨q,hq,rfl⟩
        exact ⟨J,q,hq,rfl⟩)))
  · rintro _ ⟨J,q,hq,rfl⟩
    let g := fixedEndpointFrame anchor (X J).c (X J).d (point (X J).Γ q)
    let c := originalGaussGraphPullback anchor (fun x : Fin 2→ℝ => (X J).c (x 0,x 1))
    obtain ⟨hpt,hr,hCand,hEnd⟩ := (X J).wide_point hm (by omega) hP (Y J).wide hBudget q
      (hSub J hq) (hΓ J q hq)
    have hwRaw : 0<(X J).width := zero_lt_one.trans_le (X J).unit.1
    have hHRaw : 0<(X J).height := zero_lt_one.trans_le (X J).unit.2
    have sc : ComparableRibbonScales (P^1) (X J).width (X J).height w H := by
      rw [pow_one]
      exact ⟨hP₁,hwRaw,hHRaw,hw₀,hH₀,
        (Y J).width_hi.trans (mul_le_mul_of_nonneg_right hP hw₀.le),
        (Y J).height_hi.trans (mul_le_mul_of_nonneg_right hP hH₀.le),
        (Y J).width_lo.trans (le_mul_of_one_le_left hwRaw.le hP₁),
        (Y J).height_lo.trans (le_mul_of_one_le_left hHRaw.le hP₁)⟩
    have hJ : originalUpperCoefficientPullback (Y J).original anchor=J.val := (Y J).coeff
    rw [hJ] at hr hEnd
    exact ⟨g,c,fixedFrameRibbonSeed anchor (X J).Γ,hpt,hr,
      wide_candidate_bin hP hHRaw.le hw₀.le hH₀.le (Y J).width_hi (Y J).height_hi hCand,
      (Y J).member,wide_endpoint_comparable hP₁ sc hEnd⟩

theorem wide_original_bin_volume (hk : 10≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hCompatible : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hQuantQE : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (e rt cp fs fd u pp sp ws wd wp : ℕ) :
    ∃ C : ℕ, ∀ (m : ℕ), 2≤m → m≤k/2 → ∀ {P S K w H : ℝ}, 2≤P → 1≤H → H≤w →
      ∀ (anchor : Fin 6 → ℝ) (j : ι) (W : Set (CoefficientSpace k))
        (A : Finset (MvPolynomial (MonomialIndex k) ℝ)),
      MeasurableSet W → A.card≤ws → (∀ q∈A,q.totalDegree≤wd) → PolynomialSignDetermined A W →
      (∀ F∈W, coefficientEuclideanNorm F≤P^(wp:ℝ)) →
      (∀ F∈W, P^(-(wp:ℝ))≤originalHaarPhysicalLeastSingularValue .H0 F) →
      WideRibbonVolumeBound k m C P w H (wideNormalizedBin m e rt cp fs fd u pp sp anchor j P S K w H W) := by
  obtain ⟨n,hN⟩ := uniform_constant_le_power (nullOriginalNormalBudget k)
  obtain ⟨hp,hA⟩ := wide_haar_window_uniform k ws wd wp hCells hPath hCompatible hQE hNash hPiece
  obtain ⟨C,hC⟩ := wide_ribbon_volume_uniform_order hk hCells hHardt hQuantQE
    (1*(2*k+4+3)+(e+max rt cp+4)) (1*(2*k+4+2)+(e+e*(2*k)+(u+max n (rt+2))))
    pp sp (3*(max rt cp+2)+e+11) hp
  refine ⟨C,?_⟩
  intro m hm hmK P S K w H hP hH hWH anchor j W A hW hcard hdegree hfmt hnorm hpiv
  obtain ⟨G,hG⟩ := wide_bin_incidence (j:=j) (anchor:=anchor) (S:=S) (K:=K)
    (e:=e) (rt:=rt) (cp:=cp) (fs:=fs) (fd:=fd) (u:=u) (pp:=pp) (sp:=sp)
    hm (by omega) hP hH hWH hQE hNash (hN P hP) hW (hA hP A W hcard hdegree hfmt hnorm hpiv)
  exact hG ▸ hC m hm hmK hP hH hWH G
end
end PaperI.CommonTail
