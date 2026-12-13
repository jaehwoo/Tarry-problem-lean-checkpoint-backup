import PaperILean.GaussAtlasNormalizedWindow

/-! A common actual graph and Gauss branch on every centered regular
normalized coefficient, without inserting an unquantified IFT radius into
coefficient comparisons. Each nearest root agrees with the selected smooth
germ through zero by local uniqueness. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Metric Set CollarNet StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

private def rootMinimum {E : Type} (g : E × ℝ → ℝ) (p : E) (x : ℝ) : Prop :=
  g (p,x) = 0 ∧ ∀ y : ℝ, g (p,y)=0 → |x| ≤ |y|

def nearestZeroRoot {E : Type} (g : E × ℝ → ℝ) (p : E) : ℝ := by
  classical
  exact if h : ∃ x : ℝ, rootMinimum g p x then h.choose else 0

theorem nearestZeroRoot_agrees {E : Type} [TopologicalSpace E]
    (g : E × ℝ → ℝ) (p : E) (u : E → ℝ) (hu : u p=0) (hUc : ContinuousAt u p)
    (hR : ∀ᶠ q in 𝓝 p, g (q,u q)=0)
    (hU : ∀ᶠ v in 𝓝 (p,(0:ℝ)), g v=0 → v.2=u v.1) :
    nearestZeroRoot g =ᶠ[𝓝 p] u := by
  classical
  rw [nhds_prod_eq] at hU
  obtain ⟨pa,hpa,pb,hpb,hrect⟩ := eventually_prod_iff.mp hU
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp hpb
  have hsmall : ∀ᶠ q in 𝓝 p, |u q| < ρ := by
    exact hUc.abs.eventually_lt continuousAt_const (by rwa [hu,abs_zero])
  filter_upwards [hR,hsmall,hpa] with q hq hs ha
  have he (y : ℝ) (hy : g (q,y)=0) (hyρ : |y| < ρ) : y=u q :=
    hrect ha (hb (by simpa [mem_ball,dist_zero_right,Real.norm_eq_abs] using hyρ)) hy
  have hmin : rootMinimum g q (u q) := ⟨hq,fun y hy => by
    by_cases hyρ : |y| < ρ
    · rw [he y hy hyρ]
    · exact hs.le.trans (le_of_not_gt hyρ)⟩
  have hm : ∃ x : ℝ, rootMinimum g q x := ⟨u q,hmin⟩
  rw [nearestZeroRoot,dif_pos hm]
  obtain ⟨hroot,hminimal⟩ := hm.choose_spec
  exact he _ hroot ((hminimal _ hq).trans_lt hs)

private theorem nearestZeroRoot_unique {E : Type} [TopologicalSpace E]
    (g : E × ℝ → ℝ) (p : E) (u : E → ℝ) (hu : u p=0) (hUc : ContinuousAt u p)
    (hR : ∀ᶠ q in 𝓝 p, g (q,u q)=0)
    (hU : ∀ᶠ v in 𝓝 (p,(0:ℝ)), g v=0 → v.2=u v.1) :
    (∀ᶠ v in 𝓝 (p,(0:ℝ)), g v=0 → v.2=nearestZeroRoot g v.1) := by
  have hC := nearestZeroRoot_agrees g p u hu hUc hR hU
  have ht : Tendsto Prod.fst (𝓝 (p,(0:ℝ))) (𝓝 p) := continuousAt_fst
  filter_upwards [hU,ht.eventually hC] with v hv he hz
  exact (hv hz).trans he.symm

def selectedPhysicalGraph (k n : ℕ) : FullCoefficients k × Tangent → ℝ :=
  nearestZeroRoot (normalEquation k n)

def selectedGaussInverse (k n : ℕ) : FullCoefficients k × Tangent → ℝ :=
  nearestZeroRoot (gaussEquation (selectedPhysicalGraph k n))

theorem selectedPhysicalGraph_at_normalized (k n N : ℕ) (hN : 1 ≤ N)
    (F : FullCoefficients k) (h0 : normalEquation k n ((F,0),0)=0)
    (hκ : normalEquation k (n+1) ((F,0),0)≠0) :
    let C := selectedPhysicalGraph k n
    C (F,0)=0 ∧ ContDiffAt ℝ (N : ℕ) C (F,0) ∧
      (∀ᶠ q in 𝓝 (F,(0:Tangent)), physicalScalar n C q=0) ∧
      (∀ᶠ u in 𝓝 ((F,(0:Tangent)),(0:ℝ)), normalEquation k n u=0 → u.2=C u.1) := by
  obtain ⟨C,hC,hCs,hR,_,hU⟩ := actualPhysicalGraph_local k n (N : ℕ) (coe_order_le hN) F 0 0 h0 hκ
  have he := nearestZeroRoot_agrees (normalEquation k n) (F,(0:Tangent)) C hC hCs.continuousAt hR hU
  change selectedPhysicalGraph k n =ᶠ[𝓝 (F,(0:Tangent))] C at he
  refine ⟨he.eq_of_nhds.trans hC,hCs.congr_of_eventuallyEq he,?_,
    nearestZeroRoot_unique (normalEquation k n) (F,(0:Tangent)) C hC hCs.continuousAt hR hU⟩
  filter_upwards [he,hR] with q hq hroot
  change normalEquation k n (q,selectedPhysicalGraph k n q)=0
  rwa [hq]

theorem gaussEquation_branch_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C C' : E × Tangent → ℝ) (F : E)
    (he : C =ᶠ[𝓝 (F,(0:Tangent))] C') :
    gaussEquation C =ᶠ[𝓝 ((F,(0:Tangent)),(0:ℝ))] gaussEquation C' := by
  let L : (E × Tangent) × ℝ → E × Tangent := fun q => (q.1.1,![q.2,q.1.2 1])
  have hL : Continuous L := by
    apply continuous_fst.fst.prodMk
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd
    · change Continuous (fun q : (E × Tangent) × ℝ => q.1.2 1)
      exact (continuous_apply 1).comp continuous_fst.snd
  have h0 : L ((F,(0:Tangent)),(0:ℝ))=(F,0) := by
    apply Prod.ext
    · rfl
    · ext i
      fin_cases i <;> rfl
  have hT : Tendsto L (𝓝 ((F,(0:Tangent)),(0:ℝ))) (𝓝 (F,0)) := by
    rw [← h0]
    exact hL.continuousAt
  filter_upwards [hT.eventually he.eventuallyEq_nhds] with q hq
  let v : Tangent := ![q.2,q.1.2 1]
  have ht : Tendsto (fun w : Tangent => (q.1.1,w)) (𝓝 v) (𝓝 (L q)) :=
    continuousAt_const.prodMk continuousAt_id
  have h := (hq.comp_tendsto ht).fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fun w => C (q.1.1,w)) v = fderiv ℝ (fun w => C' (q.1.1,w)) v at h
  change fderiv ℝ (fun w => C (q.1.1,w)) v yDirection-q.1.2 0 =
    fderiv ℝ (fun w => C' (q.1.1,w)) v yDirection-q.1.2 0
  rw [h]

theorem selectedGaussInverse_at_normalized (k n N : ℕ) (hN : 1 ≤ N)
    (F : FullCoefficients k)
    (hC : ContDiffAt ℝ (N+1 : ℕ) (selectedPhysicalGraph k n) (F,0))
    (hCy : graphDy (selectedPhysicalGraph k n) F 0=0)
    (hr : fderiv ℝ (graphDy (selectedPhysicalGraph k n) F) 0 yDirection≠0) :
    let Y := selectedGaussInverse k n
    Y (F,0)=0 ∧ ContDiffAt ℝ (N : ℕ) Y (F,0) ∧
      (∀ᶠ q in 𝓝 (F,(0:Tangent)),
        graphDy (selectedPhysicalGraph k n) q.1 (sectionGaussY Y q.1 q.2)=q.2 0) ∧
      (∀ᶠ u in 𝓝 ((F,(0:Tangent)),(0:ℝ)),
        gaussEquation (selectedPhysicalGraph k n) u=0 → u.2=Y u.1) := by
  let C := selectedPhysicalGraph k n
  have h0 : (![0,(0:Tangent) 1] : Tangent)=0 := by ext i; fin_cases i <;> rfl
  obtain ⟨U,hU,hus,hR,hu⟩ := actualGaussInverse_local N hN C F 0 0
    (by rwa [h0]) (by rwa [h0]) (by rwa [h0])
  have hG : ∀ᶠ q in 𝓝 (F,(0:Tangent)), gaussEquation C (q,U q)=0 :=
    hR.mono (fun _ hq => sub_eq_zero.mpr hq)
  have he := nearestZeroRoot_agrees (gaussEquation C) (F,(0:Tangent)) U hU hus.continuousAt hG hu
  change selectedGaussInverse k n =ᶠ[𝓝 (F,(0:Tangent))] U at he
  refine ⟨he.eq_of_nhds.trans hU,hus.congr_of_eventuallyEq he,?_,
    nearestZeroRoot_unique (gaussEquation C) (F,(0:Tangent)) U hU hus.continuousAt hG hu⟩
  filter_upwards [he,hR] with q hq hroot
  simpa only [sectionGaussY,hq] using hroot

end PaperI.GaussAtlas

namespace PaperI.GaussAtlas

open Filter StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

theorem selectedRoots_agree {k n : ℕ} (F : FullCoefficients k)
    (C Y : FullCoefficients k × Tangent → ℝ)
    (hC0 : C (F,0)=0) (hY0 : Y (F,0)=0) (hC : ContinuousAt C (F,0)) (hY : ContinuousAt Y (F,0))
    (hCR : ∀ᶠ q in 𝓝 (F,(0:Tangent)), physicalScalar n C q=0)
    (hYR : ∀ᶠ q in 𝓝 (F,(0:Tangent)), graphDy C q.1 (sectionGaussY Y q.1 q.2)=q.2 0)
    (hCU : ∀ᶠ v in 𝓝 ((F,(0:Tangent)),(0:ℝ)), normalEquation k n v=0 → v.2=C v.1)
    (hYU : ∀ᶠ v in 𝓝 ((F,(0:Tangent)),(0:ℝ)), gaussEquation C v=0 → v.2=Y v.1) :
    selectedPhysicalGraph k n =ᶠ[𝓝 (F,(0:Tangent))] C ∧
      selectedGaussInverse k n =ᶠ[𝓝 (F,(0:Tangent))] Y := by
  have he : selectedPhysicalGraph k n =ᶠ[𝓝 (F,(0:Tangent))] C :=
    nearestZeroRoot_agrees (normalEquation k n) (F,(0:Tangent)) C hC0 hC hCR hCU
  refine ⟨he,?_⟩
  have hG := gaussEquation_branch_congr (selectedPhysicalGraph k n) C F he
  have hP : Tendsto (fun q : FullCoefficients k × Tangent => (q,Y q)) (𝓝 (F,(0:Tangent)))
      (𝓝 ((F,(0:Tangent)),(0:ℝ))) := by
    have h := continuousAt_id.prodMk hY
    exact hY0 ▸ h
  have hRoot : ∀ᶠ q in 𝓝 (F,(0:Tangent)), gaussEquation (selectedPhysicalGraph k n) (q,Y q)=0 := by
    filter_upwards [hYR,hP.eventually hG] with q hr hq
    exact hq.trans (sub_eq_zero.mpr hr)
  have hUnique : ∀ᶠ v in 𝓝 ((F,(0:Tangent)),(0:ℝ)),
      gaussEquation (selectedPhysicalGraph k n) v=0 → v.2=Y v.1 := by
    filter_upwards [hYU,hG] with v hv he hz
    exact hv (he.symm.trans hz)
  exact nearestZeroRoot_agrees _ _ Y hY0 hY hRoot hUnique

end PaperI.GaussAtlas
