import PaperILean.GaussAtlasBranches
import PaperILean.GaussAtlasModelConnection
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Derive the actual affine comparison germs from the original quadratic
profile and the selected local implicit functions. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

def physicalQuadratic (r b d : ℝ) (v : Tangent) : ℝ :=
  r/2*(v 0)^2+b*(v 0)*(v 1)+d/2*(v 1)^2

def affineGaussSeed (r b : ℝ) (G : Tangent ≃L[ℝ] Tangent) (u : Tangent) : Tangent :=
  ![r*(G u 0)+b*(G u 1),G u 1]

theorem affineGaussSeed_contDiff (r b : ℝ) (G : Tangent ≃L[ℝ] Tangent) (N : WithTop ℕ∞) :
    ContDiff ℝ N (affineGaussSeed r b G) := by
  have h0 : ContDiff ℝ N (fun u : Tangent => G u 0) :=
    (contDiff_apply ℝ ℝ 0).comp (G : Tangent →L[ℝ] Tangent).contDiff
  have h1 : ContDiff ℝ N (fun u : Tangent => G u 1) :=
    (contDiff_apply ℝ ℝ 1).comp (G : Tangent →L[ℝ] Tangent).contDiff
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_const.mul h0).add (contDiff_const.mul h1)
  · exact h1

theorem physicalQuadratic_continuous (r b d : ℝ) : Continuous (physicalQuadratic r b d) := by
  unfold physicalQuadratic
  fun_prop

theorem physicalQuadratic_dy (r b d : ℝ) (v : Tangent) :
    fderiv ℝ (physicalQuadratic r b d) v yDirection = r*(v 0)+b*(v 1) := by
  have h0 : HasFDerivAt (𝕜 := ℝ) (fun w : Tangent => w 0) (ContinuousLinearMap.proj (0 : Fin 2)) v :=
    hasFDerivAt_apply 0 v
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun w : Tangent => w 1) (ContinuousLinearMap.proj (1 : Fin 2)) v :=
    hasFDerivAt_apply 1 v
  have h := (((h0.mul h0).const_mul (r/2)).add ((h0.const_mul b).mul h1)).add ((h1.mul h1).const_mul (d/2))
  unfold physicalQuadratic
  simp only [pow_two]
  rw [h.fderiv]
  simp [yDirection]
  ring

theorem physicalQuadratic_dyy (r b : ℝ) (v : Tangent) :
    fderiv ℝ (fun w : Tangent => r*(w 0)+b*(w 1)) v yDirection = r := by
  have h0 : HasFDerivAt (𝕜 := ℝ) (fun w : Tangent => w 0) (ContinuousLinearMap.proj (0 : Fin 2)) v :=
    hasFDerivAt_apply 0 v
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun w : Tangent => w 1) (ContinuousLinearMap.proj (1 : Fin 2)) v :=
    hasFDerivAt_apply 1 v
  rw [((h0.const_mul r).add (h1.const_mul b)).fderiv]
  simp [yDirection]

def profilePolynomial (n : ℕ) (f : Polynomial ℝ) : Polynomial ℝ :=
  Nat.rec f (fun _ previous => previous.derivative) n

private theorem profilePolynomial_zero (f : Polynomial ℝ) : profilePolynomial 0 f = f := rfl

def profileValue (f : Polynomial ℝ) (K : ℝ) (j : ℕ) : ℝ :=
  (profilePolynomial j f).eval 0 + if j = 0 then K else 0

theorem quadraticProfile_normal {k : ℕ} (F : FullCoefficients k) (f : Polynomial ℝ)
    (r b d ℓ ℓz K : ℝ)
    (hF : ∀ x : ℝ, ∀ v : Tangent, normalValue k F 0 ![x,v 0,v 1] =
      f.eval (x-physicalQuadratic r b d v)+ℓ*v 0+ℓz*v 1+K)
    (j : ℕ) (x : ℝ) (v : Tangent) :
    normalValue k F j ![x,v 0,v 1] = (profilePolynomial j f).eval (x-physicalQuadratic r b d v) +
      if j = 0 then ℓ*v 0+ℓz*v 1+K else 0 := by
  induction j generalizing x with
  | zero => simpa [profilePolynomial,add_assoc] using hF x v
  | succ j hj =>
    have hn := normalValue_hasDerivAt_x k F j v x
    have hline := (hasDerivAt_id x).sub_const (physicalQuadratic r b d v)
    have hP := ((profilePolynomial j f).hasDerivAt (x-physicalQuadratic r b d v)).comp x hline
    have hd : HasDerivAt (fun t => (profilePolynomial j f).eval (t-physicalQuadratic r b d v) +
          if j = 0 then ℓ*v 0+ℓz*v 1+K else 0)
        (profilePolynomial (j+1) f |>.eval (x-physicalQuadratic r b d v)) x := by
      simpa only [Function.comp_apply,id_eq,mul_one,profilePolynomial] using
        hP.add_const (if j = 0 then ℓ*v 0+ℓz*v 1+K else 0)
    have hv := (funext hj) ▸ hn
    simpa only [Nat.succ_ne_zero,if_false,add_zero] using hv.deriv.symm.trans hd.deriv

theorem actualQuadraticGaussModel {k : ℕ} (n N : ℕ) (hn : 1 ≤ n) (hN : 2 ≤ N)
    (F : FullCoefficients k) (f : Polynomial ℝ) (r b d ℓ ℓz K A B C' : ℝ)
    (G : Tangent ≃L[ℝ] Tangent)
    (hF : ∀ x : ℝ, ∀ v : Tangent, normalValue k F 0 ![x,v 0,v 1] =
      f.eval (x-physicalQuadratic r b d v)+ℓ*v 0+ℓz*v 1+K)
    (hQ : ∀ u : Tangent, physicalQuadratic r b d (G u) = eval u (quadraticGraph A B C'))
    (hnz : profileValue f K n = 0) (hκ : profileValue f K (n+1) ≠ 0) (hr : r ≠ 0) :
    ∃ C Y : FullCoefficients k × Tangent → ℝ,
      C (F,0) = 0 ∧ Y (F,0) = 0 ∧ ContDiffAt ℝ (N+1 : ℕ) C (F,0) ∧ ContDiffAt ℝ (N : ℕ) Y (F,0) ∧
      (∀ᶠ q in 𝓝 (F,(0 : Tangent)), physicalScalar n C q = 0) ∧
      (∀ᶠ q in 𝓝 (F,(0 : Tangent)), graphDy C q.1 (sectionGaussY Y q.1 q.2) = q.2 0) ∧
      (∀ᶠ u in 𝓝 ((F,(0 : Tangent)),(0 : ℝ)), normalEquation k n u = 0 → u.2 = C u.1) ∧
      (∀ᶠ u in 𝓝 ((F,(0 : Tangent)),(0 : ℝ)), gaussEquation C u = 0 → u.2 = Y u.1) ∧
      AffineGaussModelGerms C Y F (affineGaussSeed r b G) G A B C' ℓ ℓz r (profileValue f K) := by
  have hP := quadraticProfile_normal F f r b d ℓ ℓz K hF
  have hEq (j : ℕ) (hj : 1 ≤ j) (v : Tangent) :
      normalEquation k j ((F,v),physicalQuadratic r b d v) = profileValue f K j := by
    unfold normalEquation
    rw [hP,sub_self]
    simp [profileValue,show j ≠ 0 by omega]
  have hQ0 : physicalQuadratic r b d 0 = 0 := by simp [physicalQuadratic]
  have hz : normalEquation k n ((F,0),0) = 0 := by simpa only [hQ0] using (hEq n hn (0 : Tangent)).trans hnz
  have hp : normalEquation k (n+1) ((F,0),0) ≠ 0 := by
    have he := hEq (n+1) (by omega : 1 ≤ n+1) (0 : Tangent)
    rw [hQ0] at he
    rwa [he]
  obtain ⟨C,hC,hCs,hCroot,_,hCunique⟩ := actualPhysicalGraph_local k n (N+1 : ℕ)
    (by exact_mod_cast (show 1 ≤ N+1 by omega)) F 0 0 hz hp
  have hcPhys : (fun v => C (F,v)) =ᶠ[𝓝 (0 : Tangent)] physicalQuadratic r b d := by
    have hA : ContinuousAt (fun v : Tangent => ((F,v),physicalQuadratic r b d v)) 0 :=
      (continuousAt_const.prodMk continuousAt_id).prodMk (physicalQuadratic_continuous r b d).continuousAt
    have hB : Tendsto (fun v : Tangent => ((F,v),physicalQuadratic r b d v)) (𝓝 0) (𝓝 ((F,0),0)) := by
      simpa only [ContinuousAt,hQ0] using hA
    filter_upwards [hB.eventually hCunique] with v hv
    exact (hv ((hEq n hn v).trans hnz)).symm
  have hCy : graphDy C F =ᶠ[𝓝 (0 : Tangent)] fun v => r*v 0+b*v 1 := by
    filter_upwards [hcPhys.eventually_nhds] with v hv
    have hd : fderiv ℝ (fun w => C (F,w)) v = fderiv ℝ (physicalQuadratic r b d) v :=
      (show (fun w => C (F,w)) =ᶠ[𝓝 v] physicalQuadratic r b d from hv).fderiv_eq
    rw [graphDy,hd,physicalQuadratic_dy]
  have hCyy : ∀ᶠ v in 𝓝 (0 : Tangent), fderiv ℝ (graphDy C F) v yDirection = r := by
    filter_upwards [hCy.eventually_nhds] with v hv
    have hd : fderiv ℝ (graphDy C F) v = fderiv ℝ (fun w : Tangent => r*w 0+b*w 1) v :=
      (show graphDy C F =ᶠ[𝓝 v] fun w => r*w 0+b*w 1 from hv).fderiv_eq
    rw [hd,physicalQuadratic_dyy]
  have h0 : (![0, (0 : Tangent) 1] : Tangent) = 0 := by ext j; fin_cases j <;> rfl
  have hCs0 : ContDiffAt ℝ (N+1 : ℕ) C (F,(![0,(0 : Tangent) 1] : Tangent)) := by rwa [h0]
  have hCy0 : graphDy C F ![0,(0 : Tangent) 1] = (0 : Tangent) 0 := by
    rw [h0,hCy.eq_of_nhds]
    simp
  have hCyy0 : fderiv ℝ (graphDy C F) ![0,(0 : Tangent) 1] yDirection ≠ 0 := by
    rw [h0,hCyy.self_of_nhds]
    exact hr
  obtain ⟨Y,hY,hYs,hYroot,hYunique⟩ := actualGaussInverse_local N (by omega) C F 0 0 hCs0 hCy0 hCyy0
  have hseed0 : affineGaussSeed r b G 0 = 0 := by ext j; fin_cases j <;> simp [affineGaussSeed]
  have hseedCont := (affineGaussSeed_contDiff r b G 0).continuous
  have hRq : Tendsto (fun u : Tangent => ((F,affineGaussSeed r b G u),G u 0)) (𝓝 0) (𝓝 ((F,0),0)) := by
    have hConst : Continuous (fun _ : Tangent => F) := continuous_const
    have h := (hConst.prodMk hseedCont).prodMk ((continuous_apply 0).comp G.continuous)
    simpa only [ContinuousAt,Function.comp_apply,hseed0,G.map_zero,Pi.zero_apply] using
      h.continuousAt (x := (0 : Tangent))
  have hG : Tendsto G (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,G.map_zero] using G.continuous.continuousAt (x := (0 : Tangent))
  have hYref : ∀ᶠ u in 𝓝 (0 : Tangent), sectionGaussY Y F (affineGaussSeed r b G u) = G u := by
    filter_upwards [hRq.eventually hYunique,hG.eventually hCy] with u hu hcy
    have hv : (![G u 0, G u 1] : Tangent) = G u := by ext i; fin_cases i <;> rfl
    have hzero : gaussEquation C ((F,affineGaussSeed r b G u),G u 0) = 0 := by
      change graphDy C F ![G u 0,G u 1] - (r*G u 0+b*G u 1) = 0
      rw [hv,hcy,sub_self]
    have hy := hu hzero
    change G u 0 = Y (F,affineGaussSeed r b G u) at hy
    rw [sectionGaussY,← hy]
    exact hv
  refine ⟨C,Y,hC,hY,hCs,hYs,hCroot,hYroot,hCunique,hYunique,?_,hYref,hCyy,?_,?_⟩
  · exact (hG.eventually hcPhys).mono fun u hu => hu.trans (hQ u)
  · filter_upwards [hcPhys] with v hv
    change normalValue k F 0 ![C (F,v),v 0,v 1] = _
    rw [hv,hF,sub_self]
    simp only [profileValue,profilePolynomial_zero,if_true]
    ring
  · intro j hj
    filter_upwards [hcPhys] with v hv
    change normalEquation k j ((F,v),C (F,v)) = _
    rw [hv,hEq j hj v]

end PaperI.GaussAtlas
