import SignedSheets
import ActualTangents
import ThinTheorem
import ThinNullCore

/-! Transport from the glued chart to the actual fields on the open physical slice.
All derivative equalities are taken locally. The buffer is transferred along
the entire candidate path, before the first-exit argument is used. -/
noncomputable section
namespace PaperI.Incidence
open Set Filter FullParentCore FullParentCore.Planar BoundedCharacteristic GaussNull OriginalNets
open CommonNullAssignment ThinSource CollarH3
open PaperII.QuarticConnection (nullRate graphYY graphYZ graphZZ mixedCurvature tangentFrame)
open PaperII.EndpointRangesWhole (endpointFrame)
open scoped Classical ContDiff Topology
variable {k m e b D B t N : ℕ} (S : SheetPlan k m)

structure SheetPlan.Regular (c : S.Color) (hQE : PublishedRealSemialgebraicity)
    (F : CoefficientSpace k) (p : Params k) (P δ : ℝ) : Prop where
  data : NullSheetData m F ((S.family c hQE).E p) ((S.family c hQE).root p)
    ((S.family c hQE).slope p) P S.bound S.bound
  slope : ContDiffOn ℝ ∞ ((S.family c hQE).slope p) ((S.family c hQE).E p)
  rate : ContDiffOn ℝ ∞ ((S.family c hQE).rate p) ((S.family c hQE).E p)
  buffer : ∀ q ∈ closure ((S.family c hQE).A p), q ∈ (S.family c hQE).E p ∧
    HasACBuffer ((S.family c hQE).E p) ((S.family c hQE).slope p) q (P^5)
  rates : ∀ q ∈ (S.family c hQE).E p, Rates ((S.family c hQE).slope p) q
    (P^(S.K+4)*δ) (P^(S.L+8))

open MeasureTheory in
theorem buffer_eqOn {E : Set Plane} {d f : Plane → ℝ} {q : Plane} {M : ℝ}
    (he : EqOn d f E) (h : HasACBuffer E f q M) : HasACBuffer E d q M := by
  intro T γ hex
  refine (h T γ hex).trans (le_of_eq ?_)
  unfold acLength
  apply setLIntegral_congr_fun measurableSet_Ioc
  filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ T from ae_iff.mpr (by simp)] with t ht ht'
  have he' := he (hex.2.2.2.1 t ⟨ht'.1.le,lt_of_le_of_ne ht'.2 ht⟩)
  unfold coframeSpeed
  rw [he']

theorem rates_germ {f d : Plane → ℝ} {q : Plane} {L V : ℝ}
    (he : d =ᶠ[𝓝 q] f) (h : Rates f q L V) : Rates d q L V := by
  have hv : actualZ d d =ᶠ[𝓝 q] actualZ f f := by
    filter_upwards [he.eventuallyEq_nhds] with x hx
    unfold actualZ
    rw [hx.fderiv_eq,hx.eq_of_nhds]
  unfold Rates
  dsimp only
  unfold originalNullRealDs
  have hz : actualZ d (actualZ d d) q = actualZ f (actualZ f f) q := by
    change fderiv ℝ (actualZ d d) q (d q,1) = fderiv ℝ (actualZ f f) q (f q,1)
    rw [hv.fderiv_eq,he.eq_of_nhds]
  rw [he.fderiv_eq,hv.fderiv_eq,hz,hv.eq_of_nhds]
  exact h

open PaperII.QuarticConnection (graphY graphZ graphPartial) in
theorem sheet_germ {c d f g : Plane → ℝ} {q : Plane}
    (he : c =ᶠ[𝓝 q] f) (hd : d q = g q) :
    tangentFrame c d q = tangentFrame f g q ∧ graphYY c q = graphYY f q ∧
    graphYZ c q = graphYZ f q ∧ graphZZ c q = graphZZ f q ∧
    mixedCurvature c d q = mixedCurvature f g q := by
  have hy : graphY c =ᶠ[𝓝 q] graphY f := by
    filter_upwards [he.eventuallyEq_nhds] with x hx
    unfold graphY graphPartial
    rw [hx.fderiv_eq]
  have hz : graphZ c =ᶠ[𝓝 q] graphZ f := by
    filter_upwards [he.eventuallyEq_nhds] with x hx
    unfold graphZ graphPartial
    rw [hx.fderiv_eq]
  have hyy : graphYY c q = graphYY f q :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L (1,0)) hy.fderiv_eq
  have hyz : graphYZ c q = graphYZ f q :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L (0,1)) hy.fderiv_eq
  refine ⟨?_,hyy,hyz,congrArg (fun L : Plane →L[ℝ] ℝ => L (0,1)) hz.fderiv_eq,?_⟩
  · unfold tangentFrame
    rw [hy.eq_of_nhds,hz.eq_of_nhds,hd,he.eq_of_nhds]
  · unfold mixedCurvature
    rw [hyz,hyy,hd]

#print axioms sheet_germ

theorem sheet_eqOn {c d f g : Plane → ℝ} {E : Set Plane}
    {F : CoefficientSpace k} {P : ℝ} {a : ℕ}
    (hc : EqOn c f E) (hd : EqOn d g E) (h : NullSheetData m F E f g P a a) :
    NullSheetData m F E c d P a a := by
  have H (q) (hq : q ∈ E) :=
    sheet_germ (hc.eventuallyEq_of_mem (h.openE.mem_nhds hq)) (hd hq)
  refine ⟨h.openE,h.smooth.congr hc,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q hq
    rw [hc hq]
    exact h.root _ hq
  · intro q hq
    obtain ⟨_,hyy,hyz,hzz,_⟩ := H q hq
    rw [hyy,hyz,hzz,hd hq]
    exact h.null _ hq
  · intro q hq
    rw [hc hq]
    exact h.pivot_lower _ hq
  · intro q hq
    rw [hc hq]
    exact h.pivot_upper _ hq
  · intro q hq
    unfold endpointFrame
    rw [(H q hq).1]
    exact h.coeff _ hq
  · intro q hq
    obtain ⟨_,hyy,_,_,hm⟩ := H q hq
    rw [hyy,hm]
    exact h.curvature_upper _ hq
  · intro q hq
    rw [(H q hq).2.2.2.2]
    exact h.mixed_lower _ hq

theorem SheetPlan.capRegular (h : S.Full e b D B t N)
    (c : S.Color) (hQE : PublishedRealSemialgebraicity)
    {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
    (X : BinDomain d ℓ labels P Λ fixed) (F : CoefficientSpace k) :
    S.Regular c hQE F (S.specialize t d ℓ P F) P (P^(S.K+(t+11)))⁻¹ := by
  let p := S.specialize t d ℓ P F
  let A := S.family c hQE
  obtain ⟨_,_,_,_,go⟩ := h.2.2 (C:=0) X
  obtain ⟨Z,_,_,hc⟩ := (go F).2
  obtain ⟨ha,ho,ht,hdata,hs,hr,hbuf,hRates⟩ := hc c
  have hdom : A.E p = outer Z c := (S.family_read c hQE p).2.trans ho
  have hcore : A.A p = core Z c := (S.family_read c hQE p).1.trans ha
  have htag : EqOn (tagFrame (S.colors.data F) c) (glued Z c) (outer Z c) :=
    fun _ hq => ht (ho.symm.subset hq)
  have hroot : EqOn (A.root p) (fun x => glued Z c x 2) (outer Z c) :=
    fun _ hq => congrFun (htag hq) 2
  have hd : EqOn (A.slope p) (slope Z c) (outer Z c) :=
    fun _ hq => congrFun (htag hq) 3
  have hg (q) (hq : q ∈ outer Z c) := hd.eventuallyEq_of_mem (hdata.openE.mem_nhds hq)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hdom]
    exact sheet_eqOn hroot hd hdata
  · rw [hdom]
    exact hs.congr hd
  · rw [hdom]
    apply hr.congr
    intro q hq
    change nullRate (A.slope p) q = _
    unfold nullRate
    rw [(hg q hq).fderiv_eq,hd hq]
  · rw [hcore,hdom]
    intro q hq
    exact ⟨(hbuf q hq).1,buffer_eqOn hd (hbuf q hq).2⟩
  · rw [hdom]
    intro q hq
    exact rates_germ (hg q hq) (hRates q hq)

#print axioms SheetPlan.capRegular
end PaperI.Incidence
