import PaperILean.VerticalRibbonNativeTags
import PaperILean.VerticalRibbonTagCutoff
import PaperILean.OriginalWideRibbonPrefactors

noncomputable section
namespace PaperI.VerticalRibbon

open Filter Set MeasureTheory OrderMSlice OrderMIncidence OriginalHaarWindowMeasures WideRibbon
open scoped ENNReal

theorem fixed_vertical_tag_image_bound {k m D : ℕ} {w : Bool} {hm : 2≤m} {hk : m+2≤k}
    (T : VerticalTagContext k m hm hk) (hD : 6≤D) (A : VerticalNativeAtlas k D w)
    (hFib : ∀ y, ((zeroNormal (rowIndex .null hm (by omega : m+1≤k)) '' A.domain T hD) ∩
      A.raw ⁻¹' {y}).encard≤T.Nfib)
    {P e Ω : ℝ} (hP : 2≤P) (hΩ : 0≤Ω) (pp hp fp d bp t : ℕ)
    (hEta : (P^pp)⁻¹≤T.η) (hB : T.Bstar≤P^pp) (hB0 : 0≤T.Bstar)
    (hDelta : (P^d)⁻¹*verticalDetGain w t e≤T.δ)
    (hN : (T.Nfib:ℝ)≤P^fp)
    (hHaar : ∀ J g₀, subgroupHaar (activeSubgroup .null)
      (orbitCosetWindow (activeSubgroup .null) T.window J g₀ false)≤ENNReal.ofReal (P^hp))
    (hBox : volume (A.box T hD) ≤ ENNReal.ofReal (P^bp*Ω*verticalDetGain w t e)) :
    volume (haarIncidence .null (rowIndex .null hm (by omega : m+1≤k)) ''
      wideTagIncidence _ (A.domain T hD) T.candidate T.window) ≤
      ENNReal.ofReal (P^(wideFactorialCost k m+4*pp+hp+fp+4*pp+d+bp)*Ω)*T.candidateArea := by
  have hP0 : 0<P := by linarith
  let X := A.pointFactor T hD hFib
  let gain := verticalDetGain w t e
  have hGain : 0<gain := verticalDetGain_pos w t e
  let s := if w then t else 0
  let V := (1+|e|)⁻¹
  have hV0 : 0<V := by dsimp [V]; positivity
  have hG1 : V^(-(s:ℝ))=gain := by
    rw [Real.rpow_neg hV0.le,Real.rpow_natCast]
    cases w <;> simp [s,V,gain,verticalDetGain]
  have hG2 : V^(s:ℝ)=gain⁻¹ := by
    rw [← hG1,Real.rpow_neg hV0.le,inv_inv]
  have hDelta' : P^(-(d:ℝ))*V^(-(s:ℝ))≤T.δ := by
    rw [hG1,Real.rpow_neg hP0.le,Real.rpow_natCast]
    exact hDelta
  have hData := A.pointFactor_data T hD hFib
  have hPref := wide_tag_prefactor_bound (k:=k) (m:=m) (p:=pp) (Bpow:=pp) (haarPow:=hp)
    (fibPow:=fp) (d:=d) (μ:=s) hP hV0 T.η_pos T.δ_pos hB0 hEta hDelta' hB
    (le_rfl : ENNReal.ofReal (P^hp)≤ENNReal.ofReal (P^hp)) hN
  rw [hG2] at hPref
  have hBound (p) (hp' : p∈X.S) : coefficientEuclideanNorm (zeroNormal _ p.1.1)≤T.Bstar := by
    change p∈(A.pointFactor T hD hFib).S at hp'
    rw [hData.1] at hp'
    exact hp'.1.2.2.2.2.1
  have hM : MeasurableSet X.originalWindow := by
    change MeasurableSet (A.pointFactor T hD hFib).originalWindow
    rw [hData.2.2.1]
    exact T.window_measurable
  have hi := joint_point_factor_image X hM T.Bstar hB0 hBound (ENNReal.ofReal (P^hp))
    (fun J g₀ => by
      change subgroupHaar (activeSubgroup .null) (orbitCosetWindow (activeSubgroup .null)
        (A.pointFactor T hD hFib).originalWindow J g₀ false)≤_
      rw [hData.2.2.1]
      exact hHaar J g₀)
  rw [← hData.1]
  change volume (haarIncidence .null _ '' X.S)≤_
  refine hi.trans ?_
  unfold jointPointFactorOutput
  change _ * _ * (((A.pointFactor T hD hFib).multiplicity:ℝ≥0∞) *
    ENNReal.ofReal (A.pointFactor T hD hFib).lowerJacobian⁻¹ *
    volume (A.pointFactor T hD hFib).outputBox * (A.pointFactor T hD hFib).candidateArea) ≤ _
  rw [hData.2.1,hData.2.2.2.1,hData.2.2.2.2.1,hData.2.2.2.2.2]
  let coeffPow := wideFactorialCost k m+4*pp+hp+fp+4*pp+d
  calc
    _ = (ENNReal.ofReal (4*(k.factorial:ℝ)^4*T.Bstar^4) * ENNReal.ofReal (P^hp) *
          (T.Nfib:ℝ≥0∞) * ENNReal.ofReal (T.δ/(((m-1).factorial:ℝ)/T.η)^4)⁻¹) *
          volume (A.box T hD)*T.candidateArea := by ac_rfl
    _ ≤ ENNReal.ofReal (P^coeffPow*gain⁻¹)*ENNReal.ofReal (P^bp*Ω*gain)*T.candidateArea := by
      gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity),pow_add]
      congr 2
      field_simp [hGain.ne']
      simp only [pow_add]
      ring

end PaperI.VerticalRibbon
