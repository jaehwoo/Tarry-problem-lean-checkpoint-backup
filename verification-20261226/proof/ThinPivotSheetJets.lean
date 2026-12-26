import ThinPivotNullGraph
import PaperILean.OriginalFullParentCoreAssembly
import PaperILean.OriginalNormalGraphSmooth
import PaperILean.Nov18CollarGoodEndpoint

/-! The outer frame equations concern the chosen original graph. A
continuous choice of its normal root is enough to recover smoothness
on an open domain. No smoothness of the null slope is used here. -/
noncomputable section
namespace PaperI.Incidence
open FullParentCore PaperII.QuarticConnection Filter
open scoped ContDiff Topology
variable {k n : ℕ} {c d : Plane → ℝ} {p : Plane} {F : CoefficientSpace k}

theorem sheet_origin (g : Fin 6 → ℝ) : originalUpperAffineEval g 0 = frameCenter g := by
  ext i
  fin_cases i <;> simp [originalUpperAffineEval,frameCenter]

theorem sheet_normal (F : CoefficientSpace k) (n : ℕ) (g : Fin 6 → ℝ) :
    originalNormalPhase (originalUpperCoefficientPullback F g) (n+1) 0 =
      originalNormalPhase F (n+1) (frameCenter g) := by
  rw [originalUpperCoefficientPullback_normal F g _ (by omega : 1 ≤ n+1),sheet_origin]

theorem sheet_smooth (hc : ContinuousAt c p)
    (hr : ∀ᶠ v in 𝓝 p, originalNormalPhase F n ![c v,v.1,v.2] = 0)
    (hκ : originalNormalPhase F (n+1) ![c p,p.1,p.2] ≠ 0) : ContDiffAt ℝ ∞ c p := by
  let u := coordinatePair.symm p
  have hu : coordinatePair u = p := coordinatePair.apply_symm_apply _
  have ht : Tendsto coordinatePair (𝓝 u) (𝓝 p) := by
    simpa only [hu] using (coordinatePair.continuous.continuousAt (x:=u)).tendsto
  have hc' : ContinuousAt (c ∘ coordinatePair) u := hc.tendsto.comp ht
  have hr' : ∀ᶠ v in 𝓝 u, originalNormalPhase F n ![(c ∘ coordinatePair) v,v 0,v 1] = 0 :=
    ht.eventually hr
  have hκ' : originalNormalPhase F (n+1) ![(c ∘ coordinatePair) u,u 0,u 1] ≠ 0 := by
    simp only [Function.comp_apply,hu]
    exact hκ
  have hh := originalNormalPhase_same_graph_smooth F n _ u hc' hr' hκ'
  have hcomp : ContDiffAt ℝ ∞ ((c ∘ coordinatePair) ∘ coordinatePair.symm) p :=
    hh.comp p coordinatePair.symm.contDiff.contDiffAt
  simpa [Function.comp_def] using hcomp

theorem sheet_rows {g : Fin 6 → ℝ} (hc : ContDiffAt ℝ 2 c p)
    (hr : ∀ᶠ v in 𝓝 p, originalNormalPhase F n ![c v,v.1,v.2] = 0)
    (hκ : originalNormalPhase F (n+1) ![c p,p.1,p.2] ≠ 0)
    (hf : originalNullFrameRows F n g)
    (hg : frameCenter g = ![c p,p.1,p.2]) (hd : g 3 = d p) :
    g = tangentFrame c d p ∧ graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0 := by
  have hx : g 2 = c p := congrFun hg 0
  have hy : g 4 = p.1 := congrFun hg 1
  have hz : g 5 = p.2 := congrFun hg 2
  obtain ⟨ha,hb,hn⟩ :=
    (originalNullFrameRows_cartesian_graph_iff F n c p g hc hr hκ hx hy hz).mp hf
  rw [hd] at hb hn
  refine ⟨?_,hn⟩
  ext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hx
  · exact hd
  · exact hy
  · exact hz

theorem sheet_yy (hc : ContDiffAt ℝ 2 c p)
    (hr : ∀ᶠ v in 𝓝 p, originalNormalPhase F n ![c v,v.1,v.2] = 0)
    (d : Plane → ℝ) :
    let g := tangentFrame c d p
    normalSecondForm F n (frameCenter g) (frameY g) (frameY g) =
      -(graphYY c p * originalNormalPhase F (n+1) (frameCenter g)) := by
  intro g
  let u := coordinatePair.symm p
  let c' := c ∘ coordinatePair
  have hu : coordinatePair u = p := coordinatePair.apply_symm_apply _
  have ht : Tendsto coordinatePair (𝓝 u) (𝓝 p) := by
    simpa only [hu] using (coordinatePair.continuous.continuousAt (x:=u)).tendsto
  have hc' : ContDiffAt ℝ 2 c' u :=
    (hu.symm ▸ hc : ContDiffAt ℝ 2 c (coordinatePair u)).comp u coordinatePair.contDiff.contDiffAt
  have hroot : ∀ᶠ v in 𝓝 u, originalNormalPhase F n (originalNormalLift c' v) = 0 :=
    ht.eventually hr
  have hx : originalNormalLift c' u = frameCenter g := by
    change (![c (coordinatePair u),u 0,u 1] : PhysicalSpace) = _
    rw [hu]
    rfl
  let y : Plane := (1,0)
  have hy : originalNormalLiftLinear c' u (coordinatePair.symm y) = frameY g := by
    rw [originalNormalLiftLinear_apply]
    have h := coordinatePair_graph_first c p y (hc.differentiableAt (by norm_num))
    change (![fderiv ℝ (c ∘ coordinatePair) (coordinatePair.symm p) (coordinatePair.symm y),
        (coordinatePair.symm y) 0,(coordinatePair.symm y) 1] : PhysicalSpace) = _
    rw [h]
    rfl
  have hh : fderiv ℝ (fderiv ℝ c) p y y = graphYY c p := by
    symm
    change fderiv ℝ (fun v => fderiv ℝ c v y) p y = _
    simpa using originalNormal_clm_apply_fderiv (fderiv ℝ c) (fun _ => y) p y
      ((hc.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)) (differentiableAt_const _)
  have h := originalNormal_root_second_identity (originalNormalPhase F n) c' u
    (coordinatePair.symm y) (coordinatePair.symm y) (originalNormalPhase_contDiff F n 2).contDiffAt hc' hroot
  have he : fderiv ℝ (fderiv ℝ c') u (coordinatePair.symm y) (coordinatePair.symm y) =
      graphYY c p := (coordinatePair_graph_second c p y y hc).trans hh
  rw [hx,hy,originalNormalPhase_dx,← normalSecondForm_eq_fderiv,he] at h
  exact eq_neg_of_add_eq_zero_left h

#print axioms sheet_origin
#print axioms sheet_normal
#print axioms sheet_smooth
#print axioms sheet_rows
#print axioms sheet_yy
end PaperI.Incidence
