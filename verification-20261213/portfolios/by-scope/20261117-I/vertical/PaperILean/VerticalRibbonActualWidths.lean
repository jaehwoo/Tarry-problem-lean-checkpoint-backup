import PaperILean.VerticalRibbonWidthTransport
import PaperILean.VerticalRibbonJointPreparation
import PaperILean.VerticalRibbonGraphRestoration

noncomputable section
namespace PaperI.VerticalRibbon

open MvPolynomial Preparation CollarNet NullSlice WideRibbon
open StrongAtlasActualConstantColumn StrongAtlas

/-- The output widths are those of one polynomial fixed through order
`J`. Use `J=k` in the ordinary chart and `J=2D` in the weighted
chart. The order `2*k` of the prepared widths is common to both. -/
theorem rounded_vertical_widths {k J : ℕ} (hJ : 1≤J) (hJN : J≤2*k)
    {L W M A B : ℝ} (hL : 1≤L) (hW : 0<W) (hA : 0≤A) (hB : 0≤B)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (hc : ContDiffAt ℝ (2*k : ℕ) c 0)
    (old : ℝ → ℝ) (hPrepared : PreparedWideWidths F c old W L M A B)
    (hSeed : ∀ a : SeedOrder J, |iteratedDeriv (derivativeOrder a) old 0| * L^derivativeOrder a ≤
      M*W*L^countOrder a) :
    ∃ a ∈ WideRibbon.seedGrid J M 1 L,
      let p := fixedWideSeedPolynomial 1 W L a 0
      let q := fun s : ℝ => eval (fun _ : Fin 1 => s) p
      let K := partitionBound (2*k) * ((2:ℝ)^(2*k)*B) * (4:ℝ)^(2*k)
      let Kp := partitionBound (2*k) * ((2:ℝ)^(2*k)*A) * (4:ℝ)^(2*k)
      (|rounded 1 W L a (.inl ())-deriv old 0| *L≤W) ∧
      (∀ n, 1≤n → n≤k → ∀ i j, i+j≤2*k → j≤J →
        |mixedJet ((graphRestriction F c n ∘ tangentOfPlane) ∘ shear q) i j 0| *(W^i*L^j)≤K) ∧
      (∀ i j, i+j≤2*k → j≤J →
        |mixedJet (horizontalJet (c ∘ tangentOfPlane) 2 ∘ shear q) i j 0| *(W^i*L^j)≤K) ∧
      (∀ j≤J, |mixedJet ((graphRestriction F c 0 ∘ tangentOfPlane) ∘ shear q) 0 j 0| *L^j ≤
        ((2:ℝ)^(2*k)*A+Kp)*L) ∧
      (∀ i j, 0 < i → i+j≤2*k → j≤J →
        |mixedJet ((graphRestriction F c 0 ∘ tangentOfPlane) ∘ shear q) i j 0| *(W^i*L^j)≤Kp) := by
  let roster : Fin k ⊕ Unit → Plane → ℝ :=
    Sum.elim (fun n => graphRestriction F c (n.val+1) ∘ tangentOfPlane)
      (fun _ => horizontalJet (c ∘ tangentOfPlane) 2)
  let parent := graphRestriction F c 0 ∘ tangentOfPlane
  have hSmooth (n : ℕ) : ContDiffAt ℝ (2*k : ℕ) (graphRestriction F c n ∘ tangentOfPlane) 0 := by
    have hLocal := graphRestriction_contDiffAt F n hc
    exact (show ContDiffAt ℝ _ (graphRestriction F c n) (tangentOfPlane 0) by rwa [map_zero]).comp
      0 tangentOfPlane.contDiff.contDiffAt
  have hR : ∀ a, ContDiffAt ℝ (2*k : ℕ) (roster a) 0 := by
    rintro (n|_)
    · exact hSmooth _
    · exact hPrepared.curvature_smooth
  have hRb : ∀ a i j, i+j≤2*k → |mixedJet (roster a ∘ shear old) i j 0| *(W^i*L^j)≤B := by
    rintro (n|_) i j hij
    · exact hPrepared.positive_restriction _ (by omega) (by omega) i j hij
    · exact hPrepared.curvature i j hij
  obtain ⟨a,ha,hError,hWidths⟩ := actual_fixed_vertical_widths
    (N:=2*k) (M:=M) (A:=A) (B:=B) (R:=L) hJ hJN (by norm_num : (0:ℝ)<1)
    hW hL hL hA hB old hPrepared.old_smooth hPrepared.old_centered hSeed roster hR hRb
    parent (hSmooth 0) hPrepared.parent_pure hPrepared.parent_mixed
  obtain ⟨hScalar,hPure,hMixed⟩ := hWidths 0 (by simp)
  simp only [show (1:ℝ)+1+2=4 by norm_num] at hScalar hPure hMixed
  refine ⟨a,ha,by simpa only [one_mul] using hError,?_,?_,hPure,hMixed⟩
  · intro n hn hnk i j hij hj
    have hb := hScalar (.inl ⟨n-1,by omega⟩) i j hij hj
    simpa only [roster,Sum.elim_inl,Nat.sub_add_cancel hn] using hb
  · exact hScalar (.inr ())

end PaperI.VerticalRibbon
