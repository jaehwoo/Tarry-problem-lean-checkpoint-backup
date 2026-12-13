import PaperILean.Nov18OriginalCollarGeometry
import PaperILean.Nov18CollarH3Incidence
import PaperILean.Nov18CollarVolumePowers

noncomputable section
namespace PaperI.CollarVolume

open Set MeasureTheory CommonNullAssignment WideRibbon OrderMSlice OrderMIncidence
open OriginalHaarWindowMeasures PaperII.EndpointRangesWhole
open scoped ENNReal

theorem collar_window_powers {P L : ℝ} (hP : 2≤P) (hL : 1≤L) (e : ℕ) :
    volume (collarShearWindow P L e) ≤ ENNReal.ofReal (P^(e+1)*L) ∧
    volume (collarCandidateWindow P L e)/collarGoodArea P L e ≤ ENNReal.ofReal (P^(3*e+2)*L^2) := by
  have hp : 0<P := by linarith
  have hl : 0<L := by linarith
  have h := collar_physical_windows P L e hp hl
  rw [h.2.2.1,h.2.2.2,collarGoodArea,←ENNReal.ofReal_div_of_pos (by positivity)]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hP (by positivity : 0≤P^e*L)]
  · apply ENNReal.ofReal_le_ofReal
    have heq : 4*(P^e)^2*L^3/((P^e)⁻¹*L) = 4*(P^e)^3*L^2 := by
      field_simp
      ring
    rw [heq,pow_add,show 3*e=e*3 by omega,pow_mul]
    have h₄ : 4≤P^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h₄ (by positivity : 0≤(P^e)^3*L^2)]

private theorem rowDegree {k m : ℕ} (hm : 2≤m) (hmk : 2*m≤k) : m+1≤k := by omega

theorem original_collar_outer {ι τ : Type} [DecidableEq ι] [Fintype τ] {k m : ℕ}
    (hk : 9≤k) (hm : 2≤m) (hmk : 2*m≤k)
    {P L δ : ℝ} (hP : 2≤P) (hL : 1≤L) (anchor : Fin 6→ℝ)
    {e seedPow ratePow fmtSize fmtDegree u pp sp : ℕ}
    (E : Set (CoefficientSpace k))
    (data : ∀ f : E, OriginalCollarPhase (ι:=ι) m f.val anchor P L δ e seedPow ratePow fmtSize fmtDegree u pp sp)
    (U : τ → Set (FreeCoordinates (rowIndex .null hm (rowDegree hm hmk))))
    (hU : ∀ z, MeasurableSet (U z)) (W : Set (CoefficientSpace k)) (hW : MeasurableSet W)
    (hWin : ∀ f : E, originalUpperCoefficientPullback f.val anchor ∈ W)
    (B : ℝ) (hB : 0≤B)
    (s j f h : ℕ)
    (hCard : (Fintype.card τ : ℝ) ≤ P^s*L^(5*k-1))
    (hDensity : 4*(k.factorial:ℝ)^4*B^4 ≤ P^j)
    (hSec : ∀ z, volume (U z) ≤ ENNReal.ofReal (P^f*L^(-scalarIndexSum k m+(k:ℝ))))
    (hReg : ∀ z v, v∈U z → RegularGraph .null m (zeroNormal _ v) ∧ coefficientEuclideanNorm (zeroNormal _ v)≤B)
    (hHaar : ∀ J g₀, subgroupHaar .H3 (orbitCosetWindow .H3 W J g₀ false) ≤ ENNReal.ofReal (P^h))
    (hMatch : ∀ f : E, ∀ q∈(data f).Q.certificate.certificate.prepared.goodParam,
      let X := data f
      let g := fixedEndpointFrame anchor X.c X.d (X.eval q)
      ∃ z, (splitCoefficients (rowIndex .null hm (rowDegree hm hmk))
        (originalUpperCoefficientPullback (originalUpperCoefficientPullback f.val anchor) g)).1∈U z) :
    volume E ≤ ENNReal.ofReal (P^(s+j+(e+1)+f+(3*e+2)+h) * L^(-CollarExponentMargins.beta k m)) ∧
      CollarExponentMargins.chiR k+4 ≤ CollarExponentMargins.beta k m := by
  have hp : 0<P := by linarith
  have hl : 0<L := by linarith
  let a := collarGoodArea P L e
  let V := collarCandidateWindow P L e
  let I := collarShearWindow P L e
  let A : τ → Set (ℝ × FreeCoordinates (rowIndex .null hm (rowDegree hm hmk))) := fun z => Set.univ ×ˢ U z
  let E' := (fun F => originalUpperCoefficientPullback F anchor) '' E
  let G := originalCollarGood E data
  have hmeas := collar_physical_windows P L e hp hl
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (pow_pos hp _)) hl)).ne'
  have hA (z : τ) : MeasurableSet (A z) := MeasurableSet.univ.prod (hU z)
  have hPre (z : τ) (t : ℝ) : (Prod.mk t) ⁻¹' A z = U z := by ext v; simp [A]
  have hInc := CollarH3.finite_shear_incidence hm (rowDegree hm hmk) E' G a ha ENNReal.ofReal_ne_top
    (originalCollarGood_fibers E data hp) I hmeas.1 V hmeas.2.1 W hW A hA
    (ENNReal.ofReal (P^f*L^(-scalarIndexSum k m+(k:ℝ)))) (ENNReal.ofReal (P^h))
    (fun z t _ => hPre z t ▸ hSec z) hHaar B hB
    (fun z _ v _ hv => (hReg z v hv.2).2) (fun z _ v _ hv => (hReg z v hv.2).1) (by
      rintro x ⟨F,q,hq,rfl⟩
      obtain ⟨hx,hI,hV,hr,_⟩ := (data F).physical_endpoint hP hm (by omega) q hq
      obtain ⟨z,hz⟩ := hMatch F q hq
      exact ⟨_,hx,hr,hI,hV,hWin F,z,Set.mem_univ _,hz⟩)
  have hscale := collar_window_powers hP hL e
  have hcard' : (Fintype.card τ : ℝ≥0∞) ≤ ENNReal.ofReal (P^s*L^(5*k-1)) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hCard
  have hResult := collar_volume_powers hk hm hmk (by linarith : 1≤P) hL s j (e+1) f (3*e+2) h
    hInc hcard' (ENNReal.ofReal_le_ofReal hDensity) hscale.1 le_rfl hscale.2 le_rfl
  rwa [show volume E'=volume E from original_upper_pullback_volume anchor E] at hResult

end PaperI.CollarVolume
