import PaperILean.Nov17GaussStripWidthClosure
import PaperILean.OriginalGaussRQOrbit
import PaperILean.OriginalGaussLiftRootRegularity

/-! Transfer the original normalized parent window and pivots to the
actual positive scalars and first derivatives of the parent. -/

noncomputable section
namespace PaperI.GaussWidths
open Set Filter Preparation
open scoped Topology ContDiff

def actualGaussScalar {k : ℕ} (F : CoefficientSpace k)
    (b : OriginalGaussPlane → OriginalGaussPlane) (r : ℕ) (a : OriginalGaussPlane) : ℝ :=
  originalNormalPhase F r (gaussRootPhysicalPoint a (b a))

private theorem actualGaussScalar_contDiffAt {k n : ℕ} (F : CoefficientSpace k)
    (V : Set OriginalGaussPlane) (hV : IsOpen V)
    (b : OriginalGaussPlane → OriginalGaussPlane) (hb : ContinuousOn b V)
    (hreg : ∀ a∈V, b a∈originalGaussRegularRootSet F n (a 0) (a 1))
    {a : OriginalGaussPlane} (ha : a∈V) (r : ℕ) :
    ContDiffAt ℝ ∞ (actualGaussScalar F b r) a := by
  have h := (retained_root_contDiffOn F n V hV b hb hreg a ha).contDiffAt (hV.mem_nhds ha)
  change ContDiffAt ℝ ∞ (originalNormalPhase F r ∘ (fun u => gaussRootPhysicalPoint u (b u))) a
  apply (originalNormalPhase_contDiff F r ∞).contDiffAt.comp a
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_pi.mp h 0
  · exact contDiffAt_pi.mp h 1
  · exact (contDiff_apply ℝ ℝ 1).contDiffAt

private theorem actualGaussScalar_local_normal {k n : ℕ} (F : CoefficientSpace k)
    (V : Set OriginalGaussPlane) (hV : IsOpen V)
    (b : OriginalGaussPlane → OriginalGaussPlane) (hb : ContinuousOn b V)
    (hreg : ∀ a∈V, b a∈originalGaussRegularRootSet F n (a 0) (a 1))
    {a : OriginalGaussPlane} (ha : a∈V) (hκ : gaussRootNormalPivot F n a (b a) ≠ 0) :
    let Y := fun q => b q 1
    let v := gaussBasePoint Y a
    ∃ c : OriginalGaussPlane → ℝ,
      c v=b a 0 ∧ ContDiffAt ℝ 2 c v ∧
      (∀ᶠ z in 𝓝 v, originalNormalPhase F n (originalNormalLift c z)=0) ∧
      (∀ᶠ q in 𝓝 a, originalGaussCy c (gaussBasePoint Y q)=q 0) ∧
      (∀ r, actualGaussScalar F b r =ᶠ[𝓝 a] originalGaussScalar F c Y r) := by
  intro Y v
  let X := gaussRootPhysicalPoint a (b a)
  let G := originalNormalPhase F n
  have hG : ContDiffAt ℝ ∞ G X := (originalNormalPhase_contDiff F n ∞).contDiffAt
  have hκ' : fderiv ℝ G X ![1,0,0]≠0 := by
    change fderiv ℝ (originalNormalPhase F n) X ![1,0,0]≠0
    rw [originalNormalPhase_dx]
    exact hκ
  obtain ⟨c,hc0,hc,hcRoot,huniq⟩ :=
    originalNormal_local_graph_of_order G (b a 0) v ∞ (by simp) hG (hreg a ha).1 hκ'
  have hw : ContinuousAt b a := (hb a ha).continuousAt (hV.mem_nhds ha)
  have hX : ContinuousAt (fun q => gaussRootPhysicalPoint q (b q)) a := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact continuousAt_pi.mp hw 0
    · exact continuousAt_pi.mp hw 1
    · exact (continuous_apply 1).continuousAt
  have hv : ContinuousAt (gaussBasePoint Y) a := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact (continuous_apply 1).continuousAt.comp hw
    · exact (continuous_apply 1).continuousAt
  have hloc : ∀ᶠ q in 𝓝 a, q∈V := hV.mem_nhds ha
  have hRootEq : ∀ᶠ q in 𝓝 a, c (gaussBasePoint Y q)=b q 0 := by
    filter_upwards [hX.tendsto.eventually huniq,hloc] with q hu hq
    exact (hu (hreg q hq).1).symm
  have hPtEq : ∀ᶠ q in 𝓝 a, originalNormalLift c (gaussBasePoint Y q)=gaussRootPhysicalPoint q (b q) := by
    filter_upwards [hRootEq] with q hq
    change ![c (gaussBasePoint Y q),b q 1,q 1]=![b q 0,b q 1,q 1]
    rw [hq]
  have hc2 := hc.of_le (by decide : (2:WithTop ℕ∞)≤∞)
  have hdc : ∀ᶠ z in 𝓝 v, ContDiffAt ℝ 1 c z :=
    (hc.of_le (by decide : (1:WithTop ℕ∞)≤∞)).eventually (by decide)
  have hK : ∀ᶠ q in 𝓝 a, fderiv ℝ G (gaussRootPhysicalPoint q (b q)) ![1,0,0]≠0 := by
    have hgD := ((originalNormalPhase_contDiff F n 2).fderiv_right (m:=1) (by norm_num)).continuous
    have hGc : Continuous (fun z => fderiv ℝ G z ![1,0,0]) :=
      hgD.clm_apply continuous_const
    exact hX.tendsto.eventually (hGc.continuousAt.eventually_ne hκ')
  have hRootAt : ∀ᶠ z in 𝓝 v, ∀ᶠ w in 𝓝 z, G (originalNormalLift c w)=0 :=
    eventually_eventually_nhds.mpr hcRoot
  refine ⟨c,hc0,hc2,hcRoot,?_,?_⟩
  · filter_upwards [hPtEq,hK,hloc,hv.tendsto.eventually hdc,hv.tendsto.eventually hRootAt] with
      q hq hKq hVq hcq hR
    have hg := originalGaussNormalGradient_eq G c (gaussBasePoint Y q) ![1,0]
      ((originalNormalPhase_contDiff F n 1).differentiable (by simp)).differentiableAt
      (hcq.differentiableAt (by simp)) hR (hq.symm ▸ hKq)
    change (fderiv ℝ c (gaussBasePoint Y q)) ![1,0]=q 0
    rw [← hg,hq]
    change -fderiv ℝ G (gaussRootPhysicalPoint q (b q)) ![0,1,0] /
      fderiv ℝ G (gaussRootPhysicalPoint q (b q)) ![1,0,0] = q 0
    apply (div_eq_iff hKq).2
    have he := (hreg q hVq).2.1
    change fderiv ℝ G (gaussRootPhysicalPoint q (b q)) ![0,1,0] +
      q 0 * fderiv ℝ G (gaussRootPhysicalPoint q (b q)) ![1,0,0]=0 at he
    linarith only [he]
  · intro r
    filter_upwards [hPtEq] with q hq
    exact congrArg (originalNormalPhase F r) hq.symm

theorem actualGaussScalar_amplitudes {k n : ℕ} (hk : 1≤k) (F : CoefficientSpace k)
    (V : Set OriginalGaussPlane) (hV : IsOpen V)
    (b : OriginalGaussPlane → OriginalGaussPlane) (hb : ContinuousOn b V)
    (hreg : ∀ a∈V, b a∈originalGaussRegularRootSet F n (a 0) (a 1))
    {a : OriginalGaussPlane} (ha : a∈V)
    (hκ : gaussRootNormalPivot F n a (b a) ≠ 0)
    (hr : gaussRootFirstCurvature F n a (b a) ≠ 0)
    {B K : ℝ} (hB : 0≤B) (hK : 1≤K)
    (hInv : |(gaussRootFirstCurvature F n a (b a))⁻¹|≤K)
    (hN : coefficientEuclideanNorm (originalUpperCoefficientPullback F
      (originalGaussLiftFrame (n:=n) F a (b a)))≤B) :
    (∀ i : Fin k, |actualGaussScalar F b (i.val+1) a|≤CommonNullAssignment.nullOriginalNormalBudget k*B) ∧
    |fderiv ℝ (actualGaussScalar F b 0) a tanY|≤B*K ∧
    |fderiv ℝ (actualGaussScalar F b 0) a tanZ|≤B*K := by
  let Y := fun q => b q 1
  let v := gaussBasePoint Y a
  obtain ⟨c,hc0,hc,hcRoot,hInverse,hSame⟩ := actualGaussScalar_local_normal F V hV b hb hreg ha hκ
  have hrActual : gaussRootFirstCurvature F n a (b a)=originalGaussR c v :=
    gaussRootFirstCurvature_eq F a (b a) c hc0 hc hcRoot hκ
  have hrootP : (![c v,Y a] : OriginalGaussPlane)=b a := by
    ext i; fin_cases i
    · exact hc0
    · rfl
  have hκc : originalNormalPhase F (n+1) (originalNormalLift c v)≠0 := by
    change originalNormalPhase F (n+1) ![c v,b a 1,a 1]≠0
    rw [hc0]
    exact hκ
  have hfr := originalGaussLiftFrame_eq F c Y a hc hcRoot hκc
  change originalGaussLiftFrame (n:=n) F a ![c v,Y a] = _ at hfr
  rw [hrootP] at hfr
  have hNF : coefficientEuclideanNorm
      (originalUpperCoefficientPullback F (originalGaussFrameField c Y a))≤B := by
    rwa [← hfr]
  have hY : DifferentiableAt ℝ Y a := by
    have h := (retained_root_contDiffOn F n V hV b hb hreg a ha).contDiffAt (hV.mem_nhds ha)
    exact (contDiffAt_pi.mp h 1).differentiableAt (by simp)
  obtain ⟨hp,hz⟩ := gauss_parent_derivative_bound hk F c Y a hY hc hInverse (hrActual ▸ hr)
    hB (hrActual ▸ hInv) hNF
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [(hSame (i.val+1)).eq_of_nhds]
    exact gauss_positive_scalar_bound F c Y a i hB hNF
  · rw [(hSame 0).fderiv_eq]
    exact hp
  · rw [(hSame 0).fderiv_eq]
    exact hz.trans (le_mul_of_one_le_right hB hK)

theorem signed_actual_gauss_strip_amplitudes {k n : ℕ} (hk : 1≤k) (F : CoefficientSpace k)
    (V : Set OriginalGaussPlane) (hV : IsOpen V)
    (b : OriginalGaussPlane → OriginalGaussPlane) (hb : ContinuousOn b V)
    (hreg : ∀ a∈V, b a∈originalGaussRegularRootSet F n (a 0) (a 1))
    (dir : Fin 4) (Γ : ℝ→ℝ) (u : ℝ × ℝ)
    (a₁ B K T : ℝ) (hB : 0≤B) (hK : 1≤K)
    (hΓ : HasDerivAt Γ a₁ u.2) (hT : |a₁|≤T) :
    let a := signedGaussStripReadout dir Γ u
    a∈V →
    gaussRootNormalPivot F n a (b a) ≠ 0 →
    gaussRootFirstCurvature F n a (b a) ≠ 0 →
    |(gaussRootFirstCurvature F n a (b a))⁻¹|≤K →
    coefficientEuclideanNorm (originalUpperCoefficientPullback F
      (originalGaussLiftFrame (n:=n) F a (b a)))≤B →
    (∀ i : Fin k, |gaussStripNormalReadout F b Γ dir (i.val+1) u|≤
      CommonNullAssignment.nullOriginalNormalBudget k*B) ∧
    |derivX (gaussStripNormalReadout F b Γ dir 0) u|≤B*K ∧
    |derivY (gaussStripNormalReadout F b Γ dir 0) u|≤(1+T)*(B*K) := by
  intro a ha hκ hr hInv hNF
  obtain ⟨hpositive,hshort,hlong⟩ := actualGaussScalar_amplitudes hk F V hV b hb hreg ha hκ hr hB hK hInv hNF
  have hC := actualGaussScalar_contDiffAt F V hV b hb hreg ha 0
  obtain ⟨hx,hy⟩ := signedGaussStrip_parent_derivatives dir Γ u
    hΓ (actualGaussScalar F b 0) (hC.differentiableAt (by simp)) hshort hlong
  exact ⟨hpositive,hx,hy.trans (mul_le_mul_of_nonneg_right (add_le_add_left hT 1)
    (mul_nonneg hB (by linarith)))⟩

end PaperI.GaussWidths
