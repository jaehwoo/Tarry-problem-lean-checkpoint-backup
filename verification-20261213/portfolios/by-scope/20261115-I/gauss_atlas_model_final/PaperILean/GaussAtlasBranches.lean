import PaperILean.GaussAtlasOutputs
import PaperILean.OriginalNormalImplicitFunction

/-! Joint construction of the selected physical graph and of its Gauss inverse.
Both are functions of the complete coefficient vector on a neighborhood. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

def normalEquation (k n : ℕ) (q : (FullCoefficients k × Tangent) × ℝ) : ℝ :=
  normalValue k q.1.1 n ![q.2,q.1.2 0,q.1.2 1]

theorem normalEquation_contDiff (k n : ℕ) (d : WithTop ℕ∞) :
    ContDiff ℝ d (normalEquation k n) := by
  let A := (FullCoefficients k × Tangent) × ℝ
  let x : A → (Fin 3 → ℝ) := fun q => ![q.2,q.1.2 0,q.1.2 1]
  have hx : ContDiff ℝ d x := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_snd
    · exact (contDiff_apply ℝ ℝ 0).comp contDiff_fst.snd
    · exact (contDiff_apply ℝ ℝ 1).comp contDiff_fst.snd
  let f : A → FullCoefficients k × (Fin 3 → ℝ) := fun q => (q.1.1,x q)
  let g : FullCoefficients k × (Fin 3 → ℝ) → ℝ := fun q => normalValue k q.1 n q.2
  have hf : ContDiff ℝ d f := contDiff_fst.fst.prodMk hx
  have hg : ContDiff ℝ d g := normalValue_joint_contDiff k n d
  change ContDiff ℝ d (g ∘ f)
  exact hg.comp hf

private theorem scalarRoot_local (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : E × ℝ → ℝ) (q : E) (z : ℝ) (d : WithTop ℕ∞) (hd : 1 ≤ d)
    (hg : ContDiffAt ℝ d g (q,z)) (hz : g (q,z) = 0) (v : ℝ) (hv : v ≠ 0)
    (h : HasDerivAt (fun s => g (q,s)) v z) :
    ∃ C : E → ℝ, C q = z ∧ ContDiffAt ℝ d C q ∧
      (∀ᶠ p in 𝓝 q, g (p,C p)=0) ∧
      (∀ᶠ u in 𝓝 (q,z), g u=0 → u.2=C u.1) := by
  let L : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ v hv).toContinuousLinearEquiv
  have he : (L : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v := by
    apply ContinuousLinearMap.ext
    intro t
    change v*t=t*v
    exact mul_comm _ _
  exact original_parameter_local_zero g q z d hd hg hz L (he.symm ▸ h.hasFDerivAt)

theorem actualPhysicalGraph_local (k n : ℕ) (d : WithTop ℕ∞) (hd : 1 ≤ d)
    (F : FullCoefficients k) (v : Tangent) (z : ℝ)
    (hzero : normalEquation k n ((F,v),z) = 0)
    (hκ : normalEquation k (n+1) ((F,v),z) ≠ 0) :
    ∃ C : FullCoefficients k × Tangent → ℝ,
      C (F,v) = z ∧ ContDiffAt ℝ d C (F,v) ∧
      (∀ᶠ q in 𝓝 (F,v), physicalScalar n C q = 0) ∧
      (∀ᶠ q in 𝓝 (F,v), physicalScalar (n+1) C q ≠ 0) ∧
      (∀ᶠ u in 𝓝 ((F,v),z), normalEquation k n u = 0 → u.2 = C u.1) := by
  obtain ⟨C,hC,hcd,hroot,hunique⟩ := scalarRoot_local _ (normalEquation k n) (F,v) z d hd
    (normalEquation_contDiff k n d).contDiffAt hzero
    (normalEquation k (n+1) ((F,v),z)) hκ (normalValue_hasDerivAt_x k F n v z)
  have hκ0 : physicalScalar (n+1) C (F,v) ≠ 0 := by
    change normalEquation k (n+1) ((F,v),C (F,v)) ≠ 0
    rwa [hC]
  exact ⟨C,hC,hcd,hroot,(physicalScalar_contDiffAt _ C _ hcd).continuousAt.eventually_ne hκ0,hunique⟩

theorem graphDy_contDiffAt_finite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (C : E × Tangent → ℝ) (F : E) (v : Tangent)
    (hC : ContDiffAt ℝ (N+1 : ℕ) C (F,v)) :
    ContDiffAt ℝ (N : ℕ) (fun q : E × Tangent => graphDy C q.1 q.2) (F,v) := by
  have hd := hC.fderiv_right (m := (N : ℕ)) (by exact_mod_cast (le_refl (N+1)))
  have hfn : ContDiffAt ℝ (N : ℕ) (fun q : E × Tangent => fderiv ℝ C q (0,yDirection)) (F,v) :=
    hd.clm_apply contDiffAt_const
  apply hfn.congr_of_eventuallyEq
  obtain ⟨U,hU,hb,hCU⟩ := hC.contDiffOn' (m := (1 : WithTop ℕ∞))
    (by exact_mod_cast (show 1 ≤ N+1 by omega)) (by simp)
  have hCU' : ContDiffOn ℝ 1 C U := by simpa using hCU
  filter_upwards [hU.eventually_mem hb] with q hq
  rcases q with ⟨P,w⟩
  exact joint_spatialDirection_eq E C P w yDirection
    ((hCU'.contDiffAt (hU.mem_nhds hq)).differentiableAt le_rfl)

def gaussEquation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E × Tangent → ℝ) (q : (E × Tangent) × ℝ) : ℝ :=
  graphDy C q.1.1 ![q.2,q.1.2 1] - q.1.2 0

theorem actualGaussInverse_local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (N : ℕ) (hN : 1 ≤ N) (C : E × Tangent → ℝ) (F : E) (a : Tangent) (y : ℝ)
    (hC : ContDiffAt ℝ (N+1 : ℕ) C (F,(![y,a 1] : Tangent)))
    (hy : graphDy C F ![y,a 1] = a 0)
    (hr : fderiv ℝ (graphDy C F) ![y,a 1] yDirection ≠ 0) :
    ∃ Y : E × Tangent → ℝ, Y (F,a) = y ∧ ContDiffAt ℝ (N : ℕ) Y (F,a) ∧
      (∀ᶠ q in 𝓝 (F,a), graphDy C q.1 (sectionGaussY Y q.1 q.2) = q.2 0) ∧
      (∀ᶠ u in 𝓝 ((F,a),y), gaussEquation C u = 0 → u.2 = Y u.1) := by
  let A := (E × Tangent) × ℝ
  let p : A → E × Tangent := fun q => (q.1.1,![q.2,q.1.2 1])
  have hp : ContDiff ℝ (N : ℕ) p := by
    apply contDiff_fst.fst.prodMk
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_snd
    · change ContDiff ℝ (N : ℕ) (fun q : A => q.1.2 1)
      exact (contDiff_apply ℝ ℝ 1).comp contDiff_fst.snd
  let cs : E × Tangent → ℝ := fun q => graphDy C q.1 q.2
  have hc : ContDiffAt ℝ (N : ℕ) cs (p ((F,a),y)) := graphDy_contDiffAt_finite N C F _ hC
  have hread : ContDiff ℝ (N : ℕ) (fun q : A => q.1.2 0) :=
    (contDiff_apply ℝ ℝ 0).comp contDiff_fst.snd
  have hg : ContDiffAt ℝ (N : ℕ) (gaussEquation C) ((F,a),y) :=
    (hc.comp ((F,a),y) hp.contDiffAt).sub hread.contDiffAt
  have hzero : gaussEquation C ((F,a),y) = 0 := sub_eq_zero.mpr hy
  have hd : DifferentiableAt ℝ (graphDy C F) ![y,a 1] := by
    have hf : ContDiffAt ℝ (N : ℕ) (graphDy C F) ![y,a 1] :=
      hc.comp (![y,a 1] : Tangent) (contDiffAt_const.prodMk contDiffAt_id)
    exact hf.differentiableAt (by exact_mod_cast hN)
  have hline : HasDerivAt (fun s : ℝ => (![s,a 1] : Tangent)) yDirection y := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasDerivAt_id y
    · simpa [yDirection] using hasDerivAt_const y (a 1)
  have hD := (hd.hasFDerivAt.comp_hasDerivAt y hline).sub_const (a 0)
  obtain ⟨Y,hY,hYs,hroot,hunique⟩ := scalarRoot_local _ (gaussEquation C) (F,a) y (N : ℕ)
    (by exact_mod_cast hN) hg hzero (fderiv ℝ (graphDy C F) ![y,a 1] yDirection) hr hD
  refine ⟨Y,hY,hYs,?_,hunique⟩
  exact hroot.mono (fun q hq => sub_eq_zero.mp hq)

end PaperI.GaussAtlas
