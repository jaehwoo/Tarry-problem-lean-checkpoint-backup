import PaperILean.VerticalRibbonBoxes
import PaperILean.VerticalRibbonActualWidths
import PaperILean.OriginalWideRibbonRowBounds

noncomputable section
namespace PaperI.VerticalRibbon

open MvPolynomial Preparation CollarNet NullSlice WideRibbon Filter Set
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open scoped Topology

private theorem shortFirstSmooth {P : SeedPolynomial} (hP : coeff 0 P=0)
    {f : Tangent → ℝ} {N : WithTop ℕ∞} (hf : ContDiffAt ℝ N f 0) :
    ContDiffAt ℝ N (f ∘ shearCoordinates P) 0 :=
  (show ContDiffAt ℝ N f (shearCoordinates P 0) by rwa [shearCoordinates_center P hP]).comp 0
    (shearCoordinates_contDiff P N).contDiffAt

theorem vertical_bounded_taylor_width {f : Tangent → ℝ} {P : SeedPolynomial} (i j : ℕ)
    (hP : coeff 0 P=0) (hf : ContDiffAt ℝ (i+j : ℕ) f 0)
    {L W K : ℝ} (hL : 0<L) (hW : 0<W) (hK : 0≤K)
    (h : |mixedJet ((f ∘ tangentOfPlane) ∘ shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P))
      j i 0| * (W^j*L^i) ≤ K) :
    |spatialTaylorCoeff i j (f ∘ verticalCoordinates P)| ≤ K*boundedVerticalWidth L W i j := by
  have hs := shortFirstSmooth hP hf
  have hs' : ContDiffAt ℝ (j+i : ℕ) (f ∘ shearCoordinates P) 0 := by simpa [Nat.add_comm j i] using hs
  change |spatialTaylorCoeff i j ((f ∘ shearCoordinates P) ∘ swapAxes)| ≤ _
  rw [spatialTaylorCoeff_swap i j hs]
  have h' := actual_bounded_native_width j i hs' hW hL hK h
  simpa only [boundedNativeWidth,boundedVerticalWidth,mul_comm (W^(-(j:ℝ)))] using h'

theorem vertical_parent_taylor_width {f : Tangent → ℝ} {P : SeedPolynomial} (i j : ℕ)
    (hP : coeff 0 P=0) (hf : ContDiffAt ℝ (i+j : ℕ) f 0)
    {L W K : ℝ} (hL : 0<L) (hW : 0<W) (hK : 0≤K)
    (h : |mixedJet ((f ∘ tangentOfPlane) ∘ shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P))
      j i 0| * (W^j*L^i) ≤ K*(if j=0 then L^2 else W)) :
    |spatialTaylorCoeff i j (f ∘ verticalCoordinates P)| ≤ K*parentVerticalWidth L W i j := by
  have hKN : 0≤K*(if j=0 then L^2 else W) := by split <;> positivity
  have h' := vertical_bounded_taylor_width i j hP hf hL hW hKN h
  convert h' using 1
  unfold parentVerticalWidth boundedVerticalWidth
  by_cases hj : j=0
  · subst j
    simp only [if_true,Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one]
    rw [sub_eq_add_neg,Real.rpow_add hL,Real.rpow_two]
    ring
  · simp only [if_neg hj]
    rw [Real.rpow_sub hW,Real.rpow_one,Real.rpow_neg hW.le]
    ring

theorem vertical_curved_graph_width {c : Tangent → ℝ} {P : SeedPolynomial} {i j : ℕ}
    (hi : 2≤j) (hP : coeff 0 P=0) (hc : ContDiffAt ℝ (i+j : ℕ) c 0)
    {L W K : ℝ} (hL : 0<L) (hW : 0<W) (hK : 0≤K)
    (h : |mixedJet ((horizontalJet (c ∘ tangentOfPlane) 2) ∘
      shear (fun z : ℝ => eval (fun _ : Fin 1 => z) P)) (j-2) i 0| * (W^(j-2)*L^i) ≤ K) :
    |spatialTaylorCoeff i j (c ∘ verticalCoordinates P)| ≤ K*L^(-(i:ℝ))*W^(2-(j:ℝ)) := by
  have hs := shortFirstSmooth hP hc
  have hs' : ContDiffAt ℝ (j+i : ℕ) (c ∘ shearCoordinates P) 0 := by simpa [Nat.add_comm j i] using hs
  change |spatialTaylorCoeff i j ((c ∘ shearCoordinates P) ∘ swapAxes)| ≤ _
  rw [spatialTaylorCoeff_swap i j hs]
  have h' := original_curved_graph_width hi hs' hW hL hK h
  rw [graphNativeWidth,if_neg (by omega : ¬j≤1)] at h'
  exact h'.trans_eq (by ring)

theorem vertical_graph_readout_germ {w : Bool} {D : ℕ} {c₁ c₂ : Tangent → ℝ}
    {P : SeedPolynomial} (hP : coeff 0 P=0) (h : c₁ =ᶠ[𝓝 (0:Tangent)] c₂)
    (a : GraphRows w D) :
    graphTaylorReadout (c₁ ∘ verticalCoordinates P) a = graphTaylorReadout (c₂ ∘ verticalCoordinates P) a := by
  let swap : Tangent →L[ℝ] Tangent :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 0]
  have hs : (swap : Tangent → Tangent) = swapAxes := by
    funext v
    ext a
    fin_cases a <;> rfl
  have hP' : Continuous (verticalCoordinates P) := by
    rw [verticalCoordinates,← hs]
    exact (shearCoordinates_contDiff P 0).continuous.comp swap.continuous
  have h0 : verticalCoordinates P 0=0 := by
    unfold verticalCoordinates
    rw [← hs,Function.comp_apply,map_zero,shearCoordinates_center P hP]
  unfold graphTaylorReadout
  apply spatialTaylorCoeff_eq_of_germ
  exact h.comp_tendsto (hP'.continuousAt.tendsto.trans (by rw [h0]))

end PaperI.VerticalRibbon
