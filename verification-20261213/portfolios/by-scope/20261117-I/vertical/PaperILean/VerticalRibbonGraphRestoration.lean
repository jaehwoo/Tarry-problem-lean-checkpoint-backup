import PaperILean.VerticalRibbonNativeSlots
import PaperILean.OriginalWideRibbonAxisReadout

/-! The coefficient maps use long-first output indices, while the
literal physical graph and the triangular shear kernel use the short
coordinate first. -/

noncomputable section
namespace PaperI.VerticalRibbon

open Set MvPolynomial Matrix
open Preparation CollarNet NullSlice StrongAtlas
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity WideRibbon
open scoped ContDiff

def swapAxes (v : Tangent) : Tangent := ![v 1,v 0]

def verticalCoordinates (P : SeedPolynomial) : Tangent → Tangent :=
  shearCoordinates P ∘ swapAxes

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
    simpa only [preimage_univ,iteratedFDerivWithin_univ,map_zero,ContinuousLinearEquiv.coe_coe] using
      planeSwap.iteratedFDerivWithin_comp_right (s := univ) f uniqueDiffOn_univ (mem_univ _) (i+j)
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

theorem spatialTaylorCoeff_swap {f : Tangent → ℝ} (i j : ℕ)
    (hf : ContDiffAt ℝ (i+j : ℕ) f 0) :
    spatialTaylorCoeff i j (f ∘ swapAxes) = spatialTaylorCoeff j i f := by
  let swap : Tangent →L[ℝ] Tangent :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0]
  have hs : (swap : Tangent → Tangent) = swapAxes := by
    funext v
    ext a
    fin_cases a <;> rfl
  have hswap : ContDiffAt ℝ (i+j : ℕ) (f ∘ swapAxes) 0 := by
    rw [← hs]
    exact (show ContDiffAt ℝ (i+j : ℕ) f (swap 0) by simpa only [map_zero] using hf).comp
      0 swap.contDiff.contDiffAt
  have hf' : ContDiffAt ℝ (j+i : ℕ) f 0 := by simpa only [Nat.add_comm j i] using hf
  have hfP : ContDiffAt ℝ (i+j : ℕ) (f ∘ tangentOfPlane) 0 :=
    (show ContDiffAt ℝ (i+j : ℕ) f (tangentOfPlane 0) by rwa [map_zero]).comp
      0 tangentOfPlane.contDiff.contDiffAt
  have hc : (f ∘ swapAxes) ∘ tangentOfPlane = (f ∘ tangentOfPlane) ∘ planeSwap := by
    funext p
    change f (swapAxes (tangentOfPlane p)) = f (tangentOfPlane (planeSwap p))
    rw [tangentOfPlane_apply,tangentOfPlane_apply]
    rfl
  rw [spatialTaylorCoeff_eq_mixedJet i j hswap,spatialTaylorCoeff_eq_mixedJet j i hf',hc,
    mixedJet_swap_at_zero hfP,mul_comm (i.factorial : ℝ)]

private theorem graph_readout_as_short_first {w : Bool} {D : ℕ} (hD : 6≤D)
    {c : Tangent → ℝ} (hc : ContDiffAt ℝ (2*D : ℕ) c 0) :
    graphTaylorReadout (w:=w) (D:=D) (c ∘ swapAxes) =
      fun r => coeff (verticalGraphIndex r) (tangentTaylorPolynomial (2*D) c) := by
  funext r
  let i := r.val.val.2.1
  let j := r.val.val.2.2
  have hij : i+j≤2*D := selectedRow_tangent_order_le D hD w r.val
  have hji : j+i≤2*D := by omega
  exact (spatialTaylorCoeff_swap i j (hc.of_le (by exact_mod_cast hij))).trans
    (coeff_tangentTaylorPolynomial (2*D) c hc j i hji).symm

def verticalLowerMatrix {w : Bool} {D : ℕ} (P : SeedPolynomial) :
    Matrix (GraphRows w D) (GraphRows w D) ℝ :=
  partialGraphRestoration (@verticalGraphIndex w D) restoreVerticalLowerRow (-P)

def verticalWeightedNonlinearMatrix {D : ℕ} (P : SeedPolynomial) :
    Matrix (GraphRows true D) (GraphRows true D) ℝ :=
  partialGraphRestoration (@verticalGraphIndex true D) (fun _ => true) (-P)

theorem verticalLowerMatrix_det {w : Bool} {D : ℕ} (P : SeedPolynomial) :
    (verticalLowerMatrix (w:=w) (D:=D) P).det = 1 :=
  partialGraphRestoration_det _ verticalGraphIndex_injective _ _

theorem verticalWeightedNonlinearMatrix_det {D : ℕ} (P : SeedPolynomial) :
    (verticalWeightedNonlinearMatrix (D:=D) P).det = 1 :=
  partialGraphRestoration_det _ verticalGraphIndex_injective _ _

private theorem shear_graph_smooth {D : ℕ} (P : SeedPolynomial) (hP : coeff 0 P = 0)
    (c : Tangent → ℝ) (hc : ContDiffAt ℝ (2*D : ℕ) c 0) :
    ContDiffAt ℝ (2*D : ℕ) (c ∘ shearCoordinates P) 0 :=
  (show ContDiffAt ℝ (2*D : ℕ) c (shearCoordinates P 0) by rwa [shearCoordinates_center P hP]).comp
    0 (shearCoordinates_contDiff P _).contDiffAt

theorem verticalLowerMatrix_readout {w : Bool} {D : ℕ} (hD : 6≤D)
    (P : SeedPolynomial) (hP : coeff 0 P = 0) (c : Tangent → ℝ)
    (hc : ContDiffAt ℝ (2*D : ℕ) c 0) :
    verticalLowerMatrix P *ᵥ graphTaylorReadout (w:=w) (D:=D) (c ∘ verticalCoordinates P) =
      fun r => if restoreVerticalLowerRow r then
        spatialTaylorCoeff r.val.val.2.2 r.val.val.2.1 c
      else graphTaylorReadout (c ∘ verticalCoordinates P) r := by
  have hRead := graph_readout_as_short_first (w:=w) hD (shear_graph_smooth P hP c hc)
  change verticalLowerMatrix P *ᵥ graphTaylorReadout (w:=w) (D:=D)
      ((c ∘ shearCoordinates P) ∘ swapAxes) = _
  rw [hRead,verticalLowerMatrix,(verticalLowerGraphRestoration hD P hP _).2]
  funext r
  by_cases hr : restoreVerticalLowerRow r = true
  · simp only [hr,if_true]
    exact shearGraph_restored_jet P hP c (2*D) _ _ hc
      ((Nat.add_comm _ _).le.trans (selectedRow_tangent_order_le D hD w r.val))
  · simp only [hr,Bool.false_eq_true,if_false]
    exact (congrFun hRead r).symm

theorem verticalWeightedNonlinearMatrix_readout {D : ℕ} (hD : 6≤D)
    (P : SeedPolynomial) (hP : ∀ e : Fin 1 →₀ ℕ, e 0 < 2 → coeff e P = 0) (c : Tangent → ℝ)
    (hc : ContDiffAt ℝ (2*D : ℕ) c 0) :
    verticalWeightedNonlinearMatrix P *ᵥ graphTaylorReadout (w:=true) (D:=D) (c ∘ verticalCoordinates P) =
      graphTaylorReadout (c ∘ swapAxes) := by
  have hP0 : coeff 0 P = 0 := hP 0 (by simp)
  have hRead := graph_readout_as_short_first (w:=true) hD (shear_graph_smooth P hP0 c hc)
  change verticalWeightedNonlinearMatrix P *ᵥ graphTaylorReadout (w:=true) (D:=D)
      ((c ∘ shearCoordinates P) ∘ swapAxes) = _
  rw [hRead,verticalWeightedNonlinearMatrix,(weightedNonlinearGraphRestoration P hP _).2,
    graph_readout_as_short_first hD hc]
  funext r
  let i := r.val.val.2.1
  let j := r.val.val.2.2
  have hij : j+i≤2*D := by
    have h := selectedRow_tangent_order_le D hD true r.val
    change i+j≤2*D at h
    omega
  exact (shearGraph_restored_jet P hP0 c (2*D) j i hc hij).trans
    (coeff_tangentTaylorPolynomial (2*D) c hc j i hij).symm

end PaperI.VerticalRibbon
