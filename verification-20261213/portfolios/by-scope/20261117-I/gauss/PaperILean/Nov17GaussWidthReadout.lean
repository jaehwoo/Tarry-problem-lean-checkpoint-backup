import PaperILean.Nov17GaussWidthCatalogue
import PaperILean.Nov17GaussWidthScalar

/-! The long axis of the square Gauss outputs is coordinate zero. The
preparation/shift calculations use the short-first physical rectangle. -/

noncomputable section
namespace PaperI.GaussWidths

open Preparation CollarNet GaussAtlas StrongAtlasActualConstantColumn WideRibbon
open scoped ContDiff

private def planeSwap : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ

private theorem mixedJet_swap_at_zero {f : Plane → ℝ} {i j : ℕ}
    (hf : ContDiffAt ℝ (i+j : ℕ) f 0) :
    mixedJet (f ∘ planeSwap) i j 0 = mixedJet f j i 0 := by
  have hswapSmooth : ContDiffAt ℝ (i+j : ℕ) (f ∘ planeSwap) 0 := by
    apply ContDiffAt.comp 0 _ planeSwap.contDiff.contDiffAt
    simpa only [map_zero] using hf
  let word := mixedAxisWord i j
  let changed := fun a => !(word a)
  have hswap : iteratedFDeriv ℝ (i+j) (f ∘ planeSwap) 0 =
      (iteratedFDeriv ℝ (i+j) f 0).compContinuousLinearMap
        (fun _ => planeSwap.toContinuousLinearMap) := by
    simpa only [Set.preimage_univ,iteratedFDerivWithin_univ,map_zero,ContinuousLinearEquiv.coe_coe] using
      planeSwap.iteratedFDerivWithin_comp_right (s := Set.univ) f uniqueDiffOn_univ (show planeSwap 0 ∈ Set.univ from Set.mem_univ _) (i+j)
  have hword : (fun a => planeSwap (axis (word a))) = axis ∘ changed := by
    funext a
    cases h : word a <;> simp [changed,h,planeSwap,axis]
  obtain ⟨hi,hj⟩ := mixedAxisWord_counts i j
  have hj' : horizontalCount changed = j := by
    simpa [changed,word,horizontalCount,verticalCount] using hj
  have hi' : verticalCount changed = i := by
    simpa [changed,word,horizontalCount,verticalCount] using hi
  calc
    _ = axisJet f (i+j) changed := by
      rw [mixedJet_eq_axisTensor _ i j _ hswapSmooth,hswap]
      exact congrArg (iteratedFDeriv ℝ (i+j) f 0) hword
    _ = _ := axisJet_eq_mixedJet_of_counts (Nat.add_comm i j) hf changed hj' hi'

def gaussShortDirection (dir : Fin 4) (u : Plane) : Tangent :=
  signedPlanarDecode (planarDirectionI dir) (planarDirectionSign dir) ![u.2,u.1]

private theorem fixed_seed_contDiff (k N T : ℕ) (d : GaussData N) :
    ContDiff ℝ T (fixedGaussSeed k N d) := by
  let I : Tangent → GaussJointInput k (GaussData N) := fun u => ((0,d),u)
  have hI : ContDiff ℝ (T:ℕ) I := contDiff_const.prodMk contDiff_id
  exact (readGaussSeed_polynomial_bound k N T).1.comp hI

theorem literal_rounded_gauss_scalar_row {i j k N : ℕ} (hN : 1≤N) (dir : Fin 4)
    (a : Fin N → ℝ) (R : GaussDirectionIndex → ℝ) (f : Tangent → ℝ)
    (hf : ContDiffAt ℝ (i+j : ℕ) f 0) :
    let d := finiteGaussStripData N hN dir a R
    let seed := taylor N (gaussRoundedRaw a)
    spatialTaylorCoeff i j (f ∘ fixedGaussSeed k N d) =
      (((i.factorial:ℝ)*(j.factorial:ℝ))⁻¹) *
        mixedJet ((f ∘ gaussShortDirection dir) ∘ shear seed) j i 0 := by
  intro d seed
  have hc : fixedGaussSeed k N d 0 = 0 := finiteGaussStripData_seed_centered k N hN dir a R
  have hs : ContDiffAt ℝ (i+j : ℕ) (f ∘ fixedGaussSeed k N d) 0 :=
    (show ContDiffAt ℝ (i+j : ℕ) f (fixedGaussSeed k N d 0) by rwa [hc]).comp
      0 (fixed_seed_contDiff k N _ d).contDiffAt
  have he : (f ∘ fixedGaussSeed k N d) ∘ tangentOfPlane =
      ((f ∘ gaussShortDirection dir) ∘ shear seed) ∘ planeSwap := by
    funext u
    change f (fixedGaussSeed k N d (tangentOfPlane u)) =
      f (gaussShortDirection dir (shear seed (planeSwap u)))
    congr 1
    funext a'
    rw [tangentOfPlane_apply]
    simp only [d,gaussRoundedRaw_seed_readout]
    simp [seed,gaussShortDirection,planeSwap,shear,signedPlanarDecode,add_comm]
  have ho : ContDiffAt ℝ (i+j : ℕ) (((f ∘ gaussShortDirection dir) ∘ shear seed) ∘ planeSwap) 0 := by
    rw [← he]
    exact (show ContDiffAt ℝ (i+j : ℕ) (f ∘ fixedGaussSeed k N d) (tangentOfPlane 0) by
      simpa only [map_zero] using hs).comp 0 tangentOfPlane.contDiff.contDiffAt
  have hUns : ContDiffAt ℝ (i+j : ℕ) ((f ∘ gaussShortDirection dir) ∘ shear seed) 0 := by
    have hComp := (show ContDiffAt ℝ (i+j : ℕ) (((f ∘ gaussShortDirection dir) ∘ shear seed) ∘ planeSwap)
        (planeSwap.symm 0) by simpa only [map_zero] using ho).comp 0 planeSwap.symm.contDiff.contDiffAt
    have hExact : ((((f ∘ gaussShortDirection dir) ∘ shear seed) ∘ planeSwap) ∘ planeSwap.symm) =
        ((f ∘ gaussShortDirection dir) ∘ shear seed) := by
      funext x
      simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    rwa [hExact] at hComp
  rw [spatialTaylorCoeff_eq_mixedJet i j hs,he,mixedJet_swap_at_zero hUns]

end PaperI.GaussWidths
