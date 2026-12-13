import PaperILean.GaussAtlasBranches
import PaperILean.CollarImplicitJets

/-! Bounds on the two successive implicit jets, with the complete coefficient
vector included as a parameter in both. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter StrongAtlas StrongAtlasActualConstantColumn CollarNet
open scoped Topology

section Consecutive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def partialRead : ((E × Tangent) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ ((0,yDirection) : E × Tangent)

private theorem partialRead_norm : ‖(partialRead : ((E × Tangent) →L[ℝ] ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  change ‖T (0,yDirection)‖ ≤ 1 * ‖T‖
  have he : ‖((0,yDirection) : E × Tangent)‖ ≤ 1 := by
    rw [Prod.norm_def,max_le_iff]
    refine ⟨by simp,?_⟩
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i <;> simp [yDirection]
  exact (T.le_opNorm ((0,yDirection) : E × Tangent)).trans
    (by simpa only [one_mul,mul_comm] using mul_le_mul_of_nonneg_left he (norm_nonneg T))

private def gaussGraphArguments : ((E × Tangent) × ℝ) →L[ℝ] (E × Tangent) :=
  let P : ((E × Tangent) × ℝ) →L[ℝ] (E × Tangent) := ContinuousLinearMap.fst ℝ _ _
  let T := (ContinuousLinearMap.snd ℝ E Tangent).comp P
  ((ContinuousLinearMap.fst ℝ E Tangent).comp P).prod
    (ContinuousLinearMap.pi fun i : Fin 2 => if i = 0 then ContinuousLinearMap.snd ℝ _ _
      else (ContinuousLinearMap.proj 1).comp T)

private theorem gaussGraphArguments_apply (q : (E × Tangent) × ℝ) :
    gaussGraphArguments q = (q.1.1,(![q.2,q.1.2 1] : Tangent)) := by
  apply Prod.ext
  · simp [gaussGraphArguments]
  · ext i
    fin_cases i <;> simp [gaussGraphArguments]

private theorem gaussGraphArguments_norm : ‖(gaussGraphArguments : ((E × Tangent) × ℝ) →L[ℝ] (E × Tangent))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  have h0 : ‖q.1.1‖ ≤ ‖q‖ := (norm_fst_le _).trans (norm_fst_le _)
  have hy : ‖q.2‖ ≤ ‖q‖ := norm_snd_le _
  have hz : ‖q.1.2 1‖ ≤ ‖q‖ := (norm_le_pi_norm _ _).trans ((norm_snd_le _).trans (norm_fst_le _))
  rw [one_mul,gaussGraphArguments_apply,Prod.norm_def,max_le_iff]
  exact ⟨h0,(pi_norm_le_iff_of_nonneg (norm_nonneg q)).mpr (by intro i; fin_cases i <;> assumption)⟩

private def gaussPRead : ((E × Tangent) × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp ((ContinuousLinearMap.snd ℝ E Tangent).comp
    (ContinuousLinearMap.fst ℝ (E × Tangent) ℝ))

private theorem gaussPRead_norm : ‖(gaussPRead : ((E × Tangent) × ℝ) →L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  simpa [gaussPRead] using
    ((norm_le_pi_norm q.1.2 0).trans ((norm_snd_le q.1).trans (norm_fst_le q)))

/-- The spatial Gauss equation loses only one joint derivative of the actual
first graph. The parameter component includes every off-slice direction. -/
theorem gaussEquation_JetLE {N : ℕ} {C : E × Tangent → ℝ} {B : ℝ}
    (hC : ContDiffAt ℝ (N+1 : ℕ) C 0) (hB : JetLE (N+1) C 0 B) :
    JetLE N (gaussEquation C) 0 (B+1) := by
  let D : E × Tangent → ℝ := partialRead ∘ fderiv ℝ C
  have hD : ContDiffAt ℝ (N : ℕ) D 0 :=
    (partialRead (E := E)).contDiff.contDiffAt.comp 0
      (hC.fderiv_right (m := (N : ℕ)) (by exact_mod_cast (le_refl (N+1))))
  have hDJ : JetLE N D 0 B := by
    have h := hB.fderiv.post partialRead (hC.fderiv_right
      (m := (N : ℕ)) (by exact_mod_cast (le_refl (N+1))))
    exact h.mono (mul_le_of_le_one_left ((norm_nonneg _).trans hB.value) partialRead_norm)
  let A : ((E × Tangent) × ℝ) →L[ℝ] (E × Tangent) := gaussGraphArguments
  have hA0 : A 0 = 0 := map_zero A
  have hDA : ContDiffAt ℝ (N : ℕ) D (A 0) := by simpa only [hA0] using hD
  have hS' : ContDiffAt ℝ (N : ℕ) (D ∘ A) 0 := by
    exact hDA.comp 0 A.contDiff.contDiffAt
  have hDJA : JetLE N D (A 0) B := by simpa only [hA0] using hDJ
  have hSJ : JetLE N (D ∘ A) 0 B := hDJA.pre A hDA gaussGraphArguments_norm
  have hpJ : JetLE N (gaussPRead : ((E × Tangent) × ℝ) →L[ℝ] ℝ) 0 1 := JetLE.linear gaussPRead_norm
  have hz := hSJ.sub hS' (gaussPRead (E := E)).contDiff.contDiffAt hpJ
  apply hz.congr
  have hc : ∀ᶠ u : E × Tangent in 𝓝 0, DifferentiableAt ℝ C u :=
    (hC.eventually (by simp)).mono fun _ hu => hu.differentiableAt
      (by exact_mod_cast (show 1 ≤ N+1 by omega))
  have hT : Tendsto A (𝓝 (0 : (E × Tangent) × ℝ)) (𝓝 0) := by
    simpa only [hA0] using (A.continuous.continuousAt (x := (0 : (E × Tangent) × ℝ))).tendsto
  filter_upwards [hT.eventually hc] with q hq
  rw [show A q = (q.1.1,(![q.2,q.1.2 1] : Tangent)) from gaussGraphArguments_apply q] at hq
  unfold gaussEquation
  rw [graphDy,joint_spatialDirection_eq E C _ _ yDirection hq]
  change _ = D (A q) - gaussPRead q
  rw [show A q = (q.1.1,(![q.2,q.1.2 1] : Tangent)) from gaussGraphArguments_apply q]
  rfl

/-- Both actual branches satisfy a polynomial iteration of the saved
single-equation implicit bounds. Only the normal and Gauss pivot inverses
are required. -/
theorem both_implicit_jet_bounds (N : ℕ) (g : (E × Tangent) × ℝ → ℝ)
    (C Y : E × Tangent → ℝ) (M : ℝ) (hM : 1 ≤ M)
    (hg : ContDiffAt ℝ (N+1 : ℕ) g 0) (hgj : JetLE (N+1) g 0 M)
    (hC : ContDiffAt ℝ (N+1 : ℕ) C 0) (hC0 : C 0 = 0)
    (hY : ContDiffAt ℝ (N : ℕ) Y 0) (hY0 : Y 0 = 0)
    (hRoot : ∀ᶠ q in 𝓝 (0 : E × Tangent), g (q,C q) = 0)
    (hGauss : ∀ᶠ q in 𝓝 (0 : E × Tangent), gaussEquation C (q,Y q) = 0)
    (hκ : partialU g 0 ≠ 0) (hκM : |(partialU g 0)⁻¹| ≤ M)
    (hr : partialU (gaussEquation C) 0 ≠ 0) (hrM : |(partialU (gaussEquation C) 0)⁻¹| ≤ M) :
    JetLE (N+1) C 0 (implicitBound M (N+1)) ∧
      JetLE N Y 0 (implicitBound (M+implicitBound M (N+1)+1) N) := by
  have hCJ := implicitJetBound hM hg hC hC0 hRoot hκ hκM hgj
  refine ⟨hCJ,?_⟩
  have hm : M ≤ M + implicitBound M (N+1) + 1 := by
    have h := one_le_implicitBound hM (N+1)
    linarith
  have hgJ := gaussEquation_JetLE hC hCJ
  have hb : implicitBound M (N+1)+1 ≤ M + implicitBound M (N+1)+1 := by linarith
  have hgs : ContDiffAt ℝ (N : ℕ) (gaussEquation C) 0 := by
    have hs := graphDy_contDiffAt_finite N C (0:E) (0:Tangent) hC
    have hs' : ContDiffAt ℝ (N : ℕ) (fun q : E × Tangent => graphDy C q.1 q.2)
        ((gaussGraphArguments : ((E × Tangent) × ℝ) →L[ℝ] (E × Tangent)) 0) := by
      rw [map_zero]; exact hs
    have hc := hs'.comp (0 : (E × Tangent) × ℝ)
      (gaussGraphArguments : ((E × Tangent) × ℝ) →L[ℝ] (E × Tangent)).contDiff.contDiffAt
    have he : gaussEquation C = (fun q => graphDy C (gaussGraphArguments q).1 (gaussGraphArguments q).2 - gaussPRead q) := by
      funext q
      rw [gaussGraphArguments_apply]
      rfl
    rw [he]
    exact hc.sub (gaussPRead (E := E)).contDiff.contDiffAt
  exact implicitJetBound (hM.trans hm) hgs hY hY0 hGauss hr (hrM.trans hm) (hgJ.mono hb)

end Consecutive

end PaperI.GaussAtlas
