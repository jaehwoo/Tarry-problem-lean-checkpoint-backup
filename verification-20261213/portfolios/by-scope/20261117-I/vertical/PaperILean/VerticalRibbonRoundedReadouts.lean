import PaperILean.VerticalRibbonSeedTruncation
import PaperILean.VerticalRibbonPhysicalEndpoint

noncomputable section
namespace PaperI.VerticalRibbon

open Preparation CollarNet NullSlice MvPolynomial WideRibbon
open StrongAtlas StrongAtlasActualConstantColumn

structure VerticalRoundedReadouts {k : ℕ} (J : ℕ) (F : CoefficientSpace k)
    (c : Tangent → ℝ) (p : SeedPolynomial) (W L K : ℝ) : Prop where
  scalar : ∀ n, 1≤n → n≤k → ∀ i j, i+j≤2*k → j≤J →
    |mixedJet ((graphRestriction F c n ∘ tangentOfPlane) ∘
      shear (fun z : ℝ => eval (fun _ : Fin 1 => z) p)) i j 0| * (W^i*L^j)≤K
  curvature : ∀ i j, i+j≤2*k → j≤J →
    |mixedJet (horizontalJet (c ∘ tangentOfPlane) 2 ∘
      shear (fun z : ℝ => eval (fun _ : Fin 1 => z) p)) i j 0| * (W^i*L^j)≤K
  parent : ∀ i j, i+j≤2*k → j≤J →
    |mixedJet ((graphRestriction F c 0 ∘ tangentOfPlane) ∘
      shear (fun z : ℝ => eval (fun _ : Fin 1 => z) p)) i j 0| * (W^i*L^j)≤
        K*(if i=0 then L^2 else W)

theorem original_vertical_rounded_readouts {k m J : ℕ} (hJ : 1≤J) (hJN : J≤2*k) (hOrder : J≤2*(k-m+2))
    {P W L M K : ℝ} (pp wp sp : ℕ) (hP : 0<P) (hW : 0<W) (hL : 1≤L) (hWL : W≤L)
    (hK : (2:ℝ)^(2*k)*P^wp + partitionBound (2*k)*((2:ℝ)^(2*k)*P^wp)*(4:ℝ)^(2*k)≤K)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (old : ℝ → ℝ)
    (h : VerticalEndpointData m F c old P W L M wp pp sp) :
    ∃ a ∈ WideRibbon.seedGrid J M 1 L,
      VerticalRoundedReadouts J F c (fixedWideSeedPolynomial 1 W L a 0) W L K := by
  let N := 2*k
  let C := partitionBound N*((2:ℝ)^N*P^wp)*(4:ℝ)^N
  let C0 := (2:ℝ)^N*P^wp
  have hC0 : 0≤C0 := by dsimp [C0]; positivity
  have hCpos : 0≤C := by
    exact mul_nonneg (mul_nonneg (zero_le_one.trans (one_le_partitionBound _)) hC0) (by positivity)
  have hK0 : 0≤K := (add_nonneg hC0 hCpos).trans hK
  have hCK : C≤K := (le_add_of_nonneg_left hC0).trans hK
  obtain ⟨a,ha,_,hS,hC,hPure,hMix⟩ := rounded_vertical_widths hJ hJN hL hW
    (by positivity : 0≤P^wp*W) (by positivity : 0≤P^wp) F c h.cSmooth old h.prepared (h.seedOrders J hOrder)
  refine ⟨a,ha, ⟨?_,?_,?_⟩⟩
  · intro n hn hnk i j hij hj
    exact (hS n hn hnk i j hij hj).trans hCK
  · intro i j hij hj
    exact (hC i j hij hj).trans hCK
  · intro i j hij hj
    by_cases hi : i=0
    · subst i
      rw [if_pos rfl,pow_zero,one_mul]
      refine (hPure j hj).trans ?_
      have hA : (2:ℝ)^N*(P^wp*W)+partitionBound N*((2:ℝ)^N*(P^wp*W))*(4:ℝ)^N =
          (C0+C)*W := by dsimp [C0,C]; ring
      rw [hA]
      calc
        _ ≤ (K*W)*L := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hK hW.le) (by linarith)
        _ ≤ _ := by
          rw [mul_assoc,pow_two]
          apply mul_le_mul_of_nonneg_left _ hK0
          exact mul_le_mul_of_nonneg_right hWL (by linarith)
    · rw [if_neg hi]
      refine (hMix i j (Nat.pos_of_ne_zero hi) hij hj).trans ?_
      have hA : partitionBound N*((2:ℝ)^N*(P^wp*W))*(4:ℝ)^N=C*W := by dsimp [C]; ring
      rw [hA]
      exact mul_le_mul_of_nonneg_right hCK hW.le

theorem truncate_vertical_rounded_readouts {k I J : ℕ} (hIJ : I≤J) {F : CoefficientSpace k}
    {c : Tangent → ℝ} {W L K : ℝ} (a : SeedOrder J → ℤ)
    (hc : ContDiffAt ℝ (2*k : ℕ) c 0)
    (hCurv : ContDiffAt ℝ (2*k : ℕ) (horizontalJet (c ∘ tangentOfPlane) 2) 0)
    (h : VerticalRoundedReadouts J F c (fixedWideSeedPolynomial 1 W L a 0) W L K) :
    VerticalRoundedReadouts I F c (fixedWideSeedPolynomial 1 W L (truncateSeedTag hIJ a) 0) W L K := by
  let big := fun z : ℝ => eval (fun _ : Fin 1 => z) (fixedWideSeedPolynomial 1 W L a 0)
  let small := fun z : ℝ => eval (fun _ : Fin 1 => z)
    (fixedWideSeedPolynomial 1 W L (truncateSeedTag hIJ a) 0)
  have hBig : ContDiffAt ℝ (2*k:ℕ) big 0 := by
    have he : big = taylor J (fixedSeedDerivative 1 W L a 0) :=
      funext (fixedWideSeedPolynomial_eval 1 W L a 0)
    rw [he]
    exact (taylor_smooth _ _ _).contDiffAt
  have hSmall : ContDiffAt ℝ (2*k:ℕ) small 0 := by
    have he : small = taylor I (fixedSeedDerivative 1 W L (truncateSeedTag hIJ a) 0) :=
      funext (fixedWideSeedPolynomial_eval 1 W L (truncateSeedTag hIJ a) 0)
    rw [he]
    exact (taylor_smooth _ _ _).contDiffAt
  have h0 : big 0=0 := by simp [big,fixedWideSeedPolynomial_eval,taylor_center,fixedSeedDerivative_zero]
  have h0' : small 0=0 := by simp [small,fixedWideSeedPolynomial_eval,taylor_center,fixedSeedDerivative_zero]
  have hSmooth (n : ℕ) : ContDiffAt ℝ (2*k:ℕ) (graphRestriction F c n ∘ tangentOfPlane) 0 :=
    (show ContDiffAt ℝ (2*k:ℕ) (graphRestriction F c n) (tangentOfPlane 0) by
      rw [map_zero]; exact graphRestriction_contDiffAt F n hc).comp 0 tangentOfPlane.contDiff.contDiffAt
  have hEq (f : Plane → ℝ) (hf : ContDiffAt ℝ (2*k:ℕ) f 0) (i j : ℕ)
    (hij : i+j≤2*k) (hj : j≤I) :
      mixedJet (f ∘ shear small) i j 0 = mixedJet (f ∘ shear big) i j 0 :=
    mixedJet_shear_seed_congr hSmall hBig h0' h0 hf hij
      (fun n hn => truncateSeedTag_derivative hIJ 1 W L 0 a n (hn.trans hj))
  refine ⟨?_,?_,?_⟩
  · intro n hn hk i j hij hj
    have hs := h.scalar n hn hk i j hij (hj.trans hIJ)
    rw [← hEq _ (hSmooth n) i j hij hj] at hs
    exact hs
  · intro i j hij hj
    have hs := h.curvature i j hij (hj.trans hIJ)
    rw [← hEq _ hCurv i j hij hj] at hs
    exact hs
  · intro i j hij hj
    have hs := h.parent i j hij (hj.trans hIJ)
    rw [← hEq _ (hSmooth 0) i j hij hj] at hs
    exact hs

end PaperI.VerticalRibbon
