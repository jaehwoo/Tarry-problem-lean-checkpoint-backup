import PaperILean.GaussAtlasFiniteJacobian
import PaperILean.GaussAtlasConstraintSpace

/-! On the actual normalized coefficient slice, the two chosen roots keep
their centers along a small convex complete-coefficient comparison. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Set Metric CollarNet StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology ContDiff

private theorem curvature_continuousAt {k : ℕ} (C : FullCoefficients k × Tangent → ℝ)
    (F : FullCoefficients k) (hC : ContDiffAt ℝ 3 C (F,0)) :
    ContinuousAt (fun P => fderiv ℝ (graphDy C P) 0 yDirection) F := by
  let D : FullCoefficients k × Tangent → ℝ := fun q => graphDy C q.1 q.2
  have hD : ContDiffAt ℝ 2 D (F,0) := graphDy_contDiffAt_finite 2 C F 0 hC
  let H : FullCoefficients k × Tangent → ℝ := fun q => fderiv ℝ D q (0,yDirection)
  have hH : ContDiffAt ℝ 1 H (F,0) :=
    (hD.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hI : ContinuousAt (fun P : FullCoefficients k => (P,(0:Tangent))) F :=
    continuousAt_id.prodMk continuousAt_const
  have hS : ContinuousAt (fun P : FullCoefficients k => H (P,0)) F :=
    hH.continuousAt.comp (f := fun P : FullCoefficients k => (P,(0:Tangent))) hI
  apply hS.congr_of_eventuallyEq
  filter_upwards [hI.eventually (hD.eventually (by norm_num))] with P hDP
  exact joint_spatialDirection_eq (FullCoefficients k) D P 0 yDirection
    (hDP.differentiableAt (by norm_num))

private theorem continuous_nonzero_inverse {E : Type} [TopologicalSpace E]
    (f : E → ℝ) (F : E) (H : ℝ) (hF : ContinuousAt f F)
    (hn : f F ≠ 0) (hH : |(f F)⁻¹| < H) :
    ∀ᶠ P in 𝓝 F, f P ≠ 0 ∧ |(f P)⁻¹| ≤ H := by
  have h := (hF.inv₀ hn).abs
  exact (hF.eventually_ne hn).and ((h.eventually_lt continuousAt_const hH).mono (fun _ h' => h'.le))

private theorem normalEquation_center_eq {k n : ℕ} (F : FullCoefficients k) :
    normalEquation k n ((F,0),0)=normalValue k F n 0 := by
  have hz : (![0,0,0] : Fin 3 → ℝ)=0 := by ext i; fin_cases i <;> rfl
  exact congrArg (normalValue k F n) hz

/-- Normalization and the exact selected nearby roots produce the comparison
set required for the full quantified Jacobian estimate. External data can
range over any convex, centered finite jet box. -/
theorem normalized_comparison_window {k n : ℕ} (F₀ : FullCoefficients k)
    (C Y : FullCoefficients k × Tangent → ℝ) (H : ℝ) (hH : 1 ≤ H) (hF : ‖F₀‖ < H)
    (hC : ContDiffAt ℝ (2*k+3 : ℕ) C (F₀,0)) (hY : ContDiffAt ℝ (2*k+2 : ℕ) Y (F₀,0))
    (hRoot : ∀ᶠ q in 𝓝 (F₀,(0:Tangent)), physicalScalar n C q=0)
    (hGauss : ∀ᶠ q in 𝓝 (F₀,(0:Tangent)), graphDy C q.1 (sectionGaussY Y q.1 q.2)=q.2 0)
    (hCu : ∀ᶠ u in 𝓝 ((F₀,(0:Tangent)),(0:ℝ)), normalEquation k n u=0 → u.2=C u.1)
    (hYu : ∀ᶠ u in 𝓝 ((F₀,(0:Tangent)),(0:ℝ)), gaussEquation C u=0 → u.2=Y u.1)
    (hκ : normalEquation k (n+1) ((F₀,0),0)≠0)
    (hκinv : |(normalEquation k (n+1) ((F₀,0),0))⁻¹| < H)
    (hr : fderiv ℝ (graphDy C F₀) 0 yDirection ≠ 0)
    (hrinv : |(fderiv ℝ (graphDy C F₀) 0 yDirection)⁻¹| < H) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (A : Set (GaussData (2*k))), Convex ℝ A →
      (∀ a ∈ A, ‖a‖ ≤ H) → (∀ a ∈ A, fixedGaussSeed k (2*k) a 0 = 0) →
      NormalizedGaussComparison k n C Y H
        ((ball F₀ ρ ∩ (physicalGaussSlice k n : Set (FullCoefficients k))) ×ˢ A) := by
  let I : FullCoefficients k → FullCoefficients k × Tangent := fun P => (P,0)
  let J : FullCoefficients k → (FullCoefficients k × Tangent) × ℝ := fun P => ((P,0),0)
  have hI : ContinuousAt I F₀ := continuousAt_id.prodMk continuousAt_const
  have hJ : ContinuousAt J F₀ := hI.prodMk continuousAt_const
  have hNκ : ContinuousAt (fun P => normalEquation k (n+1) (J P)) F₀ :=
    (normalEquation_contDiff k (n+1) 0).continuous.continuousAt.comp (f := J) hJ
  have hnr := curvature_continuousAt C F₀ (hC.of_le (coe_order_le (show 3 ≤ 2*k+3 by omega)))
  have hκgood := continuous_nonzero_inverse (fun P => normalEquation k (n+1) (J P)) F₀ H hNκ hκ hκinv
  have hrgood := continuous_nonzero_inverse (fun P => fderiv ℝ (graphDy C P) 0 yDirection) F₀ H hnr hr hrinv
  have hNC : ((2*k+3 : ℕ) : WithTop ℕ∞) ≠ (∞ : WithTop ℕ∞) := by
    intro he
    exact ENat.coe_ne_top _ (WithTop.coe_inj.mp he)
  have hNY : ((2*k+2 : ℕ) : WithTop ℕ∞) ≠ (∞ : WithTop ℕ∞) := by
    intro he
    exact ENat.coe_ne_top _ (WithTop.coe_inj.mp he)
  have hbound : ∀ᶠ P in 𝓝 F₀, ‖P‖ ≤ H := (continuous_norm.continuousAt.eventually_lt
    continuousAt_const hF).mono (fun _ hx => hx.le)
  have hAll := hbound.and ((hI.eventually (hC.eventually hNC)).and
    ((hI.eventually (hY.eventually hNY)).and ((hI.eventually hRoot.eventually_nhds).and
      ((hI.eventually hGauss.eventually_nhds).and ((hJ.eventually hCu).and
        ((hJ.eventually hYu).and (hκgood.and hrgood)))))))
  obtain ⟨ρ,hρ,hρall⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨ρ,hρ,fun A hA hAn hAz => ?_⟩
  let K := (ball F₀ ρ ∩ (physicalGaussSlice k n : Set (FullCoefficients k))) ×ˢ A
  have hgood (q : GaussParameters k (GaussData (2*k))) (hq : q ∈ K) := hρall hq.1.1
  have hCzero (q : GaussParameters k (GaussData (2*k))) (hq : q ∈ K) : C (q.1,0)=0 :=
    ((hgood q hq).2.2.2.2.2.1 (physicalGaussSlice_root q.1 hq.1.2)).symm
  have hYzero (q : GaussParameters k (GaussData (2*k))) (hq : q ∈ K) : Y (q.1,0)=0 := by
    obtain ⟨_,hc,_,hR,_,_,hyu,hp,_⟩ := hgood q hq
    have hC2 := hc.of_le (coe_order_le (show 2 ≤ 2*k+3 by omega))
    have hp' : normalValue k q.1 (n+1) 0 ≠ 0 := by
      rw [← normalEquation_center_eq]
      exact hp.1
    have hN := (physicalGaussSlice_mem q.1).mp hq.1.2
    have hrows := (actual_physicalGauss_four_rows q.1 0 hC2 (hCzero q hq) hR hp' hN).1
    have hCy : graphDy C q.1 0=0 := congrFun hrows (1 : Fin 4)
    have hxy : (![0,0] : Tangent)=0 := by ext i; fin_cases i <;> rfl
    have hz : gaussEquation C ((q.1,0),0)=0 := by
      change graphDy C q.1 ![0,0] - 0=0
      rw [hxy,hCy,sub_zero]
    exact (hyu hz).symm
  have hconv : Convex ℝ K := ((convex_ball F₀ ρ).inter (physicalGaussSlice k n).convex).prod hA
  refine ⟨hconv,hH,?_,?_,hCzero,hYzero,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q hq
    rw [Prod.norm_def,max_le_iff,norm_zero,Prod.norm_def,max_le_iff]
    exact ⟨⟨(hgood q hq).1,hAn q.2 hq.2⟩,zero_le_one.trans hH⟩
  · intro q hq
    exact (fixedGaussSeed_applies k (2*k) q.1 q.2 0).symm.trans (hAz q.2 hq.2)
  · exact fun q hq => (hgood q hq).2.1
  · exact fun q hq => (hgood q hq).2.2.1
  · exact fun q hq => (hgood q hq).2.2.2.1
  · exact fun q hq => (hgood q hq).2.2.2.2.1
  · exact fun q hq => (hgood q hq).2.2.2.2.2.2.2.1.1
  · exact fun q hq => (hgood q hq).2.2.2.2.2.2.2.1.2
  · exact fun q hq => (hgood q hq).2.2.2.2.2.2.2.2.1
  · exact fun q hq => (hgood q hq).2.2.2.2.2.2.2.2.2

end PaperI.GaussAtlas
