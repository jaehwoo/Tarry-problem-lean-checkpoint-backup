import PaperILean.CorridorBandLocalCoframe
import PaperILean.CorridorBandActualCells

/-! Validity of the area, length, and perimeter estimates on the actual
open pieces selected by the jointly defined band locators. -/

namespace PaperI.CorridorBands

open Set Filter MeasureTheory
open scoped Topology ENNReal
open PaperI.BoundedCharacteristic

noncomputable section

structure ActualBandedCorridor (C E : Set Plane) (d : Plane → ℝ)
    (wstar c CP τ T U : ℝ) where
  a : ℝ
  b : ℝ
  left : ℝ → ℝ
  right : ℝ → ℝ
  index : WidthResidualIndex
  w₀ : ℝ
  represented : C = graphCorridor a b left right
  geometry : LocalCorridorBounds a b left right E d w₀ U T
  width_scale : w₀ = match index with
    | .small _ => wstar
    | .large j _ => wstar*2^j
  exact_band : ∀ z ∈ Ioo a b, widthResidual wstar c CP τ T (corridorWidth left right z)
    (corridorResidual d left right z) index

private theorem widthResidual_width {wstar c CP τ T w a : ℝ} (hstar : 0 ≤ wstar)
    {i : WidthResidualIndex} : widthResidual wstar c CP τ T w a i →
    w ≤ 2 * (match i with | .small _ => wstar | .large j _ => wstar * 2^j) := by
  cases i with
  | small => intro h; linarith [h.1]
  | large j _ =>
    intro h
    change w ≤ 2 * (wstar * (2 : ℝ)^j)
    have hlt := h.2.1.2
    rw [pow_succ] at hlt
    linarith [show wstar * ((2 : ℝ)^j * 2) = 2*(wstar*2^j) by ring]

theorem widthResidual_band_endpoints {wstar c CP τ T w a : ℝ} (hstar : 0 ≤ wstar)
    {i : WidthResidualIndex} (h : widthResidual wstar c CP τ T w a i) :
    match i with
    | .small _ => w ≤ wstar
    | .large j _ => wstar ≤ wstar*2^j ∧ wstar*2^j ≤ w ∧ w ≤ 2*(wstar*2^j) := by
  cases i with
  | small => exact h.1
  | large j r => exact ⟨le_mul_of_one_le_right hstar (one_le_pow₀ (by norm_num)),h.2.1.1,
    widthResidual_width hstar h⟩

theorem actualOpenCorridor {a b wstar c CP τ T U : ℝ} {l r : ℝ → ℝ} {A E : Set Plane} {d : Plane → ℝ}
    (hab : a < b) (hT : 2 ≤ T) (hU : 0 ≤ U) (hstar : 0 ≤ wstar)
    (hA : graphCorridor a b l r ⊆ A) (hAE : closure A ⊆ E)
    (hc : ContinuousOn d E) (hd : ∀ p ∈ closure A, |d p| ≤ T)
    (hu : ∀ p ∈ A, ∃ u : ℝ, HasDerivAt (fun t => d (t,p.2)) u p.1 ∧ |u| ≤ U)
    (hl : AnalyticOnNhd ℝ l (Ioo a b)) (hr : AnalyticOnNhd ℝ r (Ioo a b))
    (hls : OneDerivativeSign l (Ioo a b)) (hrs : OneDerivativeSign r (Ioo a b))
    (hms : OneDerivativeSign (corridorMid l r) (Ioo a b))
    (hws : OneDerivativeSign (corridorWidth l r) (Ioo a b))
    (hlt : ∀ z ∈ Ioo a b, l z < r z) (hb : ∀ z ∈ Ioo a b, |l z| ≤ T ∧ |r z| ≤ T)
    (hProj : Ioo a b ⊆ Icc (-T) T) (i : WidthResidualIndex)
    (hBand : ∀ z ∈ Ioo a b, widthResidual wstar c CP τ T (corridorWidth l r z)
      (corridorResidual d l r z) i) :
    Nonempty (ActualBandedCorridor (graphCorridor a b l r) E d wstar c CP τ T U) := by
  obtain ⟨L⟩ := analyticClosedSide hab hl hls (fun z hz => (hb z hz).1)
  obtain ⟨R⟩ := analyticClosedSide hab hr hrs (fun z hz => (hb z hz).2)
  let w₀ := match i with | .small _ => wstar | .large j _ => wstar * 2^j
  have hw₀ : 0 ≤ w₀ := by cases i <;> dsimp [w₀] <;> positivity
  have hE : graphCorridor a b l r = graphCorridor a b L.extend R.extend := by
    ext p
    constructor <;> intro hp
    · exact ⟨hp.1,by simpa only [L.agrees hp.1,R.agrees hp.1] using hp.2⟩
    · exact ⟨hp.1,by simpa only [L.agrees hp.1,R.agrees hp.1] using hp.2⟩
  have hlt' (z : ℝ) (hz : z ∈ Ioo a b) : L.extend z < R.extend z :=
    by rw [L.agrees hz,R.agrees hz]; exact hlt z hz
  have hle (z : ℝ) (hz : z ∈ Icc a b) : L.extend z ≤ R.extend z := by
    have hc : IsClosed (Icc a b ∩ (fun z => R.extend z-L.extend z) ⁻¹' Ici 0) :=
      (R.continuous.sub L.continuous).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hsub : Ioo a b ⊆ Icc a b ∩ (fun z => R.extend z-L.extend z) ⁻¹' Ici 0 :=
      fun z hz => ⟨Ioo_subset_Icc_self hz,sub_nonneg.mpr (hlt' z hz).le⟩
    have h := closure_minimal hsub hc
    rw [closure_Ioo hab.ne] at h
    exact sub_nonneg.mp (h hz).2
  have hwidth (z : ℝ) (hz : z ∈ Icc a b) : corridorWidth L.extend R.extend z ≤ 2*w₀ := by
    have hc : ContinuousOn (corridorWidth L.extend R.extend) (Icc a b) :=
      (R.continuous.sub L.continuous).div_const 2
    have hm : MapsTo (corridorWidth L.extend R.extend) (Ioo a b) (Iic (2*w₀)) := by
      intro z hz
      change (R.extend z-L.extend z)/2 ≤ 2*w₀
      rw [L.agrees hz,R.agrees hz]
      exact widthResidual_width hstar (hBand z hz)
    have hclose := hm.closure_of_continuousOn (by rwa [closure_Ioo hab.ne])
    rw [closure_Ioo hab.ne,isClosed_Iic.closure_eq] at hclose
    exact hclose hz
  have hproj : b-a ≤ 2*T := by
    have hp := closure_minimal hProj isClosed_Icc
    rw [closure_Ioo hab.ne] at hp
    have h₁ := (hp (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)).1
    have h₂ := (hp (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)).2
    linarith
  have hCore : closedGraphCorridor a b L.extend R.extend ⊆ closure A := by
    rw [← closure_graphCorridor hab L.continuous R.continuous hlt' hle,← hE]
    exact closure_mono hA
  have hOut : closedGraphCorridor a b L.extend R.extend ⊆ E := hCore.trans hAE
  have hA' : graphCorridor a b L.extend R.extend ⊆ A := by
    rw [← hE]
    exact hA
  have hHorizontal (z : ℝ) (hz : z ∈ Ioo a b) (x : ℝ) (hx : x ∈ Icc (L.extend z) (R.extend z))
      (y : ℝ) (hy : y ∈ Icc (L.extend z) (R.extend z)) : |d (y,z)-d (x,z)| ≤ U*|y-x| :=
    corridor_horiz_difference_of_core hA' hOut hc hu hz hx hy
  have hLD (z : ℝ) (hz : z ∈ Ioo a b) : HasDerivAt L.extend (deriv L.extend z) z :=
    (L.derivative z hz).deriv.symm ▸ L.derivative z hz
  have hRD (z : ℝ) (hz : z ∈ Ioo a b) : HasDerivAt R.extend (deriv R.extend z) z :=
    (R.derivative z hz).deriv.symm ▸ R.derivative z hz
  have hMid (z : ℝ) (hz : z ∈ Ioo a b) : deriv (corridorMid l r) z = (deriv L.extend z+deriv R.extend z)/2 := by
    rw [(L.derivative z hz).deriv,(R.derivative z hz).deriv]
    exact (((hl z hz).differentiableAt.hasDerivAt.add (hr z hz).differentiableAt.hasDerivAt).div_const 2).deriv
  have hWidth (z : ℝ) (hz : z ∈ Ioo a b) : deriv (corridorWidth l r) z = (deriv R.extend z-deriv L.extend z)/2 := by
    rw [(L.derivative z hz).deriv,(R.derivative z hz).deriv]
    exact (((hr z hz).differentiableAt.hasDerivAt.sub (hl z hz).differentiableAt.hasDerivAt).div_const 2).deriv
  have hms' : (∀ z ∈ Ioo a b, 0 ≤ (deriv L.extend z+deriv R.extend z)/2) ∨
      (∀ z ∈ Ioo a b, (deriv L.extend z+deriv R.extend z)/2 ≤ 0) := by
    rcases hms with hm | hm
    · exact Or.inl fun z hz => hMid z hz ▸ hm z hz
    · exact Or.inr fun z hz => hMid z hz ▸ hm z hz
  have hws' : (∀ z ∈ Ioo a b, 0 ≤ (deriv R.extend z-deriv L.extend z)/2) ∨
      (∀ z ∈ Ioo a b, (deriv R.extend z-deriv L.extend z)/2 ≤ 0) := by
    rcases hws with hw | hw
    · exact Or.inl fun z hz => hWidth z hz ▸ hw z hz
    · exact Or.inr fun z hz => hWidth z hz ▸ hw z hz
  refine ⟨⟨a,b,L.extend,R.extend,i,w₀,hE,⟨hab,hw₀,hU,hT,L.continuous,R.continuous,
    hle,hlt',fun z hz => ⟨L.bounded z hz,R.bounded z hz⟩,hwidth,hproj,hOut,hc,fun q hq => hd q (hCore hq),hHorizontal,
    hLD,hRD,L.sign,R.sign,hms',hws'⟩,rfl,?_⟩⟩
  intro z hz
  have hw : corridorWidth L.extend R.extend z = corridorWidth l r z := by
    simp only [corridorWidth,L.agrees hz,R.agrees hz]
  have hm : corridorMid L.extend R.extend z = corridorMid l r z := by
    simp only [corridorMid,L.agrees hz,R.agrees hz]
  have hme : deriv (corridorMid L.extend R.extend) z = deriv (corridorMid l r) z :=
    (((hLD z hz).add (hRD z hz)).div_const 2).deriv.trans (hMid z hz).symm
  rw [hw,corridorResidual,hm,hme]
  exact hBand z hz

end

end PaperI.CorridorBands
