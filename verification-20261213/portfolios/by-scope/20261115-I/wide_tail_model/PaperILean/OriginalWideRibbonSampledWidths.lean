import PaperILean.OriginalWideRibbonActualWidths
import PaperILean.OriginalWideRibbonNativeBoxes
import PaperILean.NullSliceParentGraphWidths
import PaperILean.BufferedComponentIndexPacking

/-! Original joint preparation, with the total mixed order kept distinct
from the long seed order. No atlas determinant or row bound is a preparation
field. The retained original-coordinate graph intervals follow separately. -/

noncomputable section
namespace PaperI.WideRibbon
open Filter Set Preparation CollarNet NullSlice MvPolynomial
open StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology Matrix BigOperators

structure PreparedWideWidths {k : ℕ} (F : CoefficientSpace k) (c : Tangent → ℝ)
    (old : ℝ → ℝ) (w H M A B : ℝ) : Prop where
  old_smooth : ContDiffAt ℝ (2*k:ℕ) old 0
  old_centered : old 0=0
  old_jet : ∀ i : SeedOrder k, |iteratedDeriv (derivativeOrder i) old 0| * H^derivativeOrder i ≤
    M*w*H^countOrder i
  positive_restriction : ∀ n, 1≤n → n≤k → ∀ i j, i+j≤2*k →
    |mixedJet ((graphRestriction F c n ∘ tangentOfPlane) ∘ shear old) i j 0| * (w^i*H^j) ≤ B
  curvature_smooth : ContDiffAt ℝ (2*k:ℕ) (horizontalJet (c ∘ tangentOfPlane) 2) 0
  curvature : ∀ i j, i+j≤2*k →
    |mixedJet (horizontalJet (c ∘ tangentOfPlane) 2 ∘ shear old) i j 0| * (w^i*H^j) ≤ B
  parent_pure : ∀ (j : ℕ), j≤2*k →
    |mixedJet ((graphRestriction F c 0 ∘ tangentOfPlane) ∘ shear old) 0 j 0| * H^j ≤ A*H
  parent_mixed : ∀ (i j : ℕ), 0 < i → i+j ≤ 2*k →
    |mixedJet ((graphRestriction F c 0 ∘ tangentOfPlane) ∘ shear old) i j 0| * (w^i*H^j) ≤ A

theorem rounded_native_sampled_widths {k D : ℕ} (hk : 1≤k)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (hc : ContDiffAt ℝ (2*k:ℕ) c 0)
    (old : ℝ → ℝ) {P w H : ℝ} (hP : 2≤P) (hw : 0<w) (hH : 1≤H)
    (e₀ e₁ e₂ : ℕ) (hpre : PreparedWideWidths F c old w H (P^e₀) (P^e₁*w) (P^e₁))
    (hgraph : ∀ i j, i≤1 → i+j≤2*D → |spatialTaylorCoeff i j c|≤P^e₂) :
    ∃ a ∈ seedGrid k (P^e₀) 1 H,
      |rounded 1 w H a (.inl ())| ≤ P^(e₀+1)*w ∧
      ∀ t, |t|≤1 → SampledWideWidths D F c (fixedWideSeedPolynomial 1 w H a t) w H
        (max (P^e₂) ((2:ℝ)^(2*k)*P^e₁ +
          partitionBound (2*k)*((2:ℝ)^(2*k)*P^e₁)*(4:ℝ)^(2*k))) := by
  let roster : Fin k ⊕ Unit → Plane → ℝ :=
    Sum.elim (fun n => graphRestriction F c (n.val+1) ∘ tangentOfPlane)
      (fun _ => horizontalJet (c ∘ tangentOfPlane) 2)
  let parent := graphRestriction F c 0 ∘ tangentOfPlane
  let N := 2*k
  have hU (n : ℕ) : ContDiffAt ℝ (2*k:ℕ) (graphRestriction F c n ∘ tangentOfPlane) 0 := by
    have hLocal := graphRestriction_contDiffAt F n hc
    exact (show ContDiffAt ℝ _ (graphRestriction F c n) (tangentOfPlane 0) by rwa [map_zero]).comp 0
      tangentOfPlane.contDiff.contDiffAt
  have hR : ∀ i, ContDiffAt ℝ (2*k:ℕ) (roster i) 0 := by
    rintro (n|_)
    · exact hU _
    · exact hpre.curvature_smooth
  have hRb : ∀ l i j, i+j≤N → |mixedJet (roster l ∘ shear old) i j 0| * (w^i*H^j)≤P^e₁ := by
    rintro (n|_) i j hij
    · exact hpre.positive_restriction _ (by omega) (by omega) i j hij
    · exact hpre.curvature i j hij
  have hp : 0<P := by linarith
  obtain ⟨a,ha,herror,hbounds⟩ := actual_fixed_wide_widths (N:=N) (M:=P^e₀) (A:=P^e₁*w) (B:=P^e₁) hk (by dsimp [N]; omega)
    (by norm_num : (0:ℝ)<1) hw hH (mul_nonneg (by positivity) hw.le) (by positivity)
    old hpre.old_smooth hpre.old_centered hpre.old_jet roster hR hRb parent (hU 0)
    hpre.parent_pure hpre.parent_mixed
  have hOld : |deriv old 0|≤P^e₀*w := by
    have h := hpre.old_jet (.inl ())
    simp only [derivativeOrder,countOrder,iteratedDeriv_one,pow_one,pow_zero,mul_one] at h
    exact le_of_mul_le_mul_right h (by linarith)
  have hErr : |rounded 1 w H a (.inl ())-deriv old 0|≤w :=
    (le_mul_of_one_le_right (abs_nonneg _) hH).trans (by simpa only [one_mul] using herror)
  have hDist := abs_sub_le (rounded 1 w H a (.inl ())) (deriv old 0) 0
  have hE : |rounded 1 w H a (.inl ())|≤P^(e₀+1)*w := by
    simp only [sub_zero] at hDist
    refine hDist.trans ((add_le_add hErr hOld).trans ?_)
    have hK : 1≤P^e₀ := one_le_pow₀ (by linarith)
    have h := mul_le_mul_of_nonneg_left hP (show 0≤P^e₀ by positivity)
    calc
      _ = (1+P^e₀)*w := by ring
      _ ≤ (P^e₀*P)*w := mul_le_mul_of_nonneg_right (by linarith) hw.le
      _ = _ := by rw [pow_succ]
  refine ⟨a,ha,hE,?_⟩
  intro t ht
  let K₀ := (2:ℝ)^N*P^e₁
  let C := partitionBound N*K₀*(4:ℝ)^N
  let K := max (P^e₂) (K₀+C)
  have hPart : 0≤partitionBound N := zero_le_one.trans (one_le_partitionBound N)
  have hC : 0≤C := by dsimp [C,K₀]; positivity
  have hK₀ : 0≤K₀ := by dsimp [K₀]; positivity
  have hKC : C≤K := (le_add_of_nonneg_left hK₀).trans (le_max_right _ _)
  obtain ⟨hB,hPa,hPb⟩ := hbounds t ht
  simp only [show (1:ℝ)+1+2=4 by norm_num] at hB hPa hPb
  have hb (l : Fin k ⊕ Unit) (i j : ℕ) (hij : i+j≤N) (hj : j≤k) :
      |mixedJet (roster l ∘ shear (fun z : ℝ =>
        eval (fun _ : Fin 1 => z) (fixedWideSeedPolynomial 1 w H a t))) i j 0| * (w^i*H^j)≤K :=
    (hB l i j hij hj).trans hKC
  refine ⟨?_,?_,fun i j hij hj => hb (.inr ()) i j hij hj,?_⟩
  · intro n hn hnk i j hij hj
    have h := hb (.inl ⟨n-1,by omega⟩) i j hij hj
    simpa only [roster,Sum.elim_inl,Nat.sub_add_cancel hn] using h
  · intro i j hij hj
    by_cases hi : i=0
    · subst i
      rw [if_pos rfl,pow_zero,one_mul]
      change _ ≤ K*w*H
      exact (hPa j hj).trans (by
          rw [show (2:ℝ)^N*(P^e₁*w)+partitionBound N*((2:ℝ)^N*(P^e₁*w))*(4:ℝ)^N=(K₀+C)*w by
            dsimp [K₀,C]; ring]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hw.le)
            (by linarith : 0≤H))
    · rw [if_neg hi,mul_one]
      refine (hPb i j (by omega) hij hj).trans ?_
      rw [show partitionBound N*((2:ℝ)^N*(P^e₁*w))*(4:ℝ)^N=C*w by dsimp [K₀,C]; ring]
      exact mul_le_mul_of_nonneg_right hKC hw.le
  · intro i j hi hij
    exact (hgraph i j hi hij).trans (le_max_left _ _)

end PaperI.WideRibbon
