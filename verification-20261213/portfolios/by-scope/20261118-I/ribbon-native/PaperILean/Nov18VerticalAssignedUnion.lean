import PaperILean.Nov18WideCommonBins
import PaperILean.Nov18CommonRibbonNative
import PaperILean.Nov18CommonVerticalNative
import PaperILean.VerticalRibbonSource

/-! Paper I I2861–2872. Integrate all vertically long ribbons in one nominal pair
of coordinate bins at the same original frame and assigned geometric scales.
Raw coordinate dimensions need not agree between witnesses. -/

noncomputable section
namespace PaperI.CommonTail
open Set Filter MeasureTheory VerticalRibbon WideRibbon CommonNullAssignment ModerateCorridor
open OrderMIncidence OriginalHaarWindowMeasures PaperII.EndpointRangesWhole
open scoped Topology ENNReal

section
variable {ι : Type} [DecidableEq ι] {k : ℕ}

/-- A witness specifies the actual original label, fixed frame and selected tag.
The raw coordinate dimensions of its complete ribbon remain part of this witness. -/
structure VerticalBinWitness (m : ℕ) (e rate comp fs fd u pp sp : ℕ)
    (anchor : Fin 6 → ℝ) (j : ι) (P S K w H : ℝ) (W : Set (CoefficientSpace k))
    (J : CoefficientSpace k) where
  original : CoefficientSpace k
  phase : OriginalRibbonPhase (ι:=ι) m original anchor P e rate comp fs fd u pp sp
  coeff : originalUpperCoefficientPullback original anchor=J
  member : J∈W
  label : phase.index=j
  area : phase.Q.scale.S=S
  aspect : phase.Q.scale.K=K
  vertical : phase.width≤phase.height
  width_lo : w≤phase.width
  width_hi : phase.width≤2*w
  height_lo : H≤phase.height
  height_hi : phase.height≤2*H

def verticalNormalizedBin (m : ℕ) (e rate comp fs fd u pp sp : ℕ)
    (anchor : Fin 6 → ℝ) (j : ι) (P S K w H : ℝ) (W : Set (CoefficientSpace k)) :
    Set (CoefficientSpace k) :=
  {J | Nonempty (VerticalBinWitness m e rate comp fs fd u pp sp anchor j P S K w H W J)}

private theorem vertical_window_bin {P H H' : ℝ} (rt cp : ℕ)
    (hP : 0≤P) (hH : 0≤H) (h : H≤2*H') :
    verticalCandidateWindow P H 0 rt cp ⊆ verticalCandidateWindow P (2*H') 0 rt cp := by
  apply Set.image_mono
  apply candidateBox_subset (by positivity) hH (by positivity) h
  gcongr

private theorem vertical_bin_ratio {P w H : ℝ} (e rt cp : ℕ)
    (hP : 2≤P) (hw : 0<w) (hH : 0<H) :
    volume (verticalCandidateWindow P (2*H) 0 rt cp)≤wideOriginalGoodArea P w H e *
      ENNReal.ofReal (P^(3*(max rt cp)+e+15)*H^2*(H/w)) := by
  have hp : 0<P := by linarith
  rw [(verticalCandidateWindow_measure P (2*H) 0 rt cp hp.le (by positivity)).2]
  unfold wideOriginalGoodArea
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hN : (23040:ℝ)≤P^15 := (by norm_num : (23040:ℝ)≤2^15).trans
    (pow_le_pow_left₀ (by norm_num) hP _)
  calc
    _ = 11520*P^(3*max rt cp)*H^4 := by simp only [add_zero]; ring
    _ ≤ (P^15/2)*P^(3*max rt cp)*H^4 := by gcongr; linarith only [hN]
    _ = _ := by rw [pow_add P (3*(max rt cp)+e) 15,pow_add P (3*(max rt cp)) e]; field_simp [hp.ne',hw.ne']; ring

theorem vertical_bin_incidence {m e rt cp fs fd u pp sp nPow hp : ℕ} {anchor : Fin 6 → ℝ}
    {j : ι} {P S K w H : ℝ} {W : Set (CoefficientSpace k)}
    (hm : 2≤m) (hk : m+2≤k) (hP : 2≤P) (hw : 1≤w) (hWH : w≤H)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hBudget : nullOriginalNormalBudget k≤P^nPow)
    (hW : MeasurableSet W)
    (hHaar : ∀ J g₀, subgroupHaar (activeSubgroup .null)
      (orbitCosetWindow (activeSubgroup .null) W J g₀ false)≤ENNReal.ofReal (P^hp)) :
    ∃ G : VerticalGeometricIncidence k m hm hk P w H
          ((e+1)*(2*k+4+5)+e) ((e+1)*(2*k+4+2)+(e+(u+max nPow (rt+2))+e))
          pp sp (3*(max rt cp)+e+15) hp,
      G.phases=verticalNormalizedBin m e rt cp fs fd u pp sp anchor j P S K w H W := by
  let E := verticalNormalizedBin m e rt cp fs fd u pp sp anchor j P S K w H W
  let Y (J : E) := Classical.choice J.property
  let X (J : E) := (Y J).phase
  have hsel (J : E) := (X J).good hP hQE hNash
  choose U hSub hArea hΓ using hsel
  let V : Set (PhysicalCoordinates k) := {z | ∃ J : E, ∃ q∈U J, z=(J.val,(X J).physicalPoint q)}
  have hP₁ : 1≤P := by linarith
  have hP₀ : 0<P := by linarith
  have hw₀ : 0<w := by linarith
  have hH₀ : 0<H := hw₀.trans_le hWH
  let a₀ := wideOriginalGoodArea P w H e
  have ha₀ : a₀≠0 := by
    apply (ENNReal.ofReal_pos.mpr _).ne'
    change 0<(P^e)⁻¹*w*H/2
    positivity
  refine ⟨{
    phases := E
    good := V
    a₀ := a₀
    a₀_pos := ha₀
    a₀_finite := ENNReal.ofReal_ne_top
    candidate := verticalCandidateWindow P (2*H) 0 rt cp
    candidate_measurable := (verticalCandidateWindow_measure P (2*H) 0 rt cp hP₀.le (by positivity)).1
    candidateArea := volume (verticalCandidateWindow P (2*H) 0 rt cp)
    candidateArea_upper := le_rfl
    area_ratio := vertical_bin_ratio e rt cp hP hw₀ hH₀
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
    obtain ⟨hpt,hr,hCand,hEnd⟩ := (X J).vertical_point hm (by omega) hP (Y J).vertical hBudget q
      (hSub J hq) (hΓ J q hq)
    have sc := (X J).aperture_comparable hP hw (hw.trans hWH)
      ⟨(Y J).width_lo,(Y J).width_hi⟩ ⟨(Y J).height_lo,(Y J).height_hi⟩
    have hJ : originalUpperCoefficientPullback (Y J).original anchor=J.val := (Y J).coeff
    rw [hJ] at hr hEnd
    exact ⟨g,c,fixedFrameRibbonSeed anchor (X J).Γ,hpt,hr,
      vertical_window_bin rt cp hP₀.le (zero_le_one.trans (X J).unit.2) (Y J).height_hi hCand,
      (Y J).member,vertical_endpoint_comparable hP₁ sc hEnd⟩

theorem vertical_original_bin_volume (hk : 10≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hCompatible : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hQuantQE : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (e rt cp fs fd u pp sp ws wd wp : ℕ) :
    ∃ C : ℕ, ∀ (m : ℕ), 2≤m → m≤k/2 → ∀ {P S K w H : ℝ}, 2≤P → 1≤w → w≤H →
      ∀ (anchor : Fin 6 → ℝ) (j : ι) (W : Set (CoefficientSpace k))
        (A : Finset (MvPolynomial (MonomialIndex k) ℝ)),
      MeasurableSet W → A.card≤ws → (∀ q∈A,q.totalDegree≤wd) → PolynomialSignDetermined A W →
      (∀ F∈W, coefficientEuclideanNorm F≤P^(wp:ℝ)) →
      (∀ F∈W, P^(-(wp:ℝ))≤originalHaarPhysicalLeastSingularValue .H0 F) →
      ∃ Eg Ew : Set (CoefficientSpace k),
        Eg∪Ew=verticalNormalizedBin m e rt cp fs fd u pp sp anchor j P S K w H W ∧
        volume Eg≤ENNReal.ofReal (P^C*verticalAreaAspectScale k m false H w) ∧
        volume Ew≤ENNReal.ofReal (P^C*verticalAreaAspectScale k m true H w) := by
  obtain ⟨n,hN⟩ := uniform_constant_le_power (nullOriginalNormalBudget k)
  obtain ⟨hp,hA⟩ := wide_haar_window_uniform k ws wd wp hCells hPath hCompatible hQE hNash hPiece
  obtain ⟨C,hC⟩ := vertical_ribbon_volume_uniform_order hk hCells hHardt hQuantQE
    ((e+1)*(2*k+4+5)+e) ((e+1)*(2*k+4+2)+(e+(u+max n (rt+2))+e))
    pp sp (3*(max rt cp)+e+15) hp
  refine ⟨C,?_⟩
  intro m hm hmK P S K w H hP hH hWH anchor j W A hW hcard hdegree hfmt hnorm hpiv
  obtain ⟨G,hG⟩ := vertical_bin_incidence (j:=j) (anchor:=anchor) (S:=S) (K:=K)
    (e:=e) (rt:=rt) (cp:=cp) (fs:=fs) (fd:=fd) (u:=u) (pp:=pp) (sp:=sp)
    hm (by omega) hP hH hWH hQE hNash (hN P hP) hW (hA hP A W hcard hdegree hfmt hnorm hpiv)
  obtain ⟨Eg,Ew,hEq,hg,hw,_⟩ := hC m hm hmK hP hH hWH G
  exact ⟨Eg,Ew,hEq.trans hG,hg,hw⟩
end
end PaperI.CommonTail
