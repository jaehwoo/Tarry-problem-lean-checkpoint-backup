import PaperILean.OriginalWideRibbonSampledWidths
import PaperILean.OriginalWideRibbonPhaseCovariance
import PaperILean.OriginalWideRibbonAxisReadout
import PaperILean.CommonNullFinalTypes

/-! The original jointly prepared ribbon in the centered endpoint coordinates. -/
noncomputable section
namespace PaperI.WideRibbon

open Set Filter MeasureTheory FirstOrder Preparation CollarNet CommonNullAssignment ModerateCorridor CorridorBands
open scoped Topology ContDiff Matrix
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- Recenter the long-first parameter from the moderate certificate, putting
its short displacement first in the endpoint coordinate system. -/
def wideLongFirstAt (q u : Plane) : Plane := (q.1 + u.2, q.2 + u.1)

private theorem wide_nat_le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private theorem wide_iteratedDeriv_zero (j : ℕ) :
    iteratedDeriv j (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iteratedDeriv_succ,ih,deriv_const']

private def wideSwap : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ

private theorem wideLongFirstAt_smooth (q : Plane) (N : WithTop ℕ∞) :
    ContDiff ℝ N (wideLongFirstAt q) :=
  (contDiff_const.add contDiff_snd).prodMk (contDiff_const.add contDiff_fst)

private theorem wideLongFirstAt_zero (q : Plane) : wideLongFirstAt q 0 = q := by
  simp [wideLongFirstAt]

private theorem wide_mixedJet_center_swap {f : Plane → ℝ} {q : Plane} {i j : ℕ}
    (hf : ContDiffAt ℝ (i+j:ℕ) f q) :
    mixedJet (f ∘ wideLongFirstAt q) i j 0 = mixedJet f j i q := by
  let ft := fun u : Plane => f (q+u)
  have hft : ContDiffAt ℝ (i+j:ℕ) ft 0 := by
    exact (show ContDiffAt ℝ (i+j:ℕ) f (q+(0:Plane)) by simpa only [add_zero] using hf).comp 0
      (contDiffAt_const.add contDiffAt_id)
  have hf' : ContDiffAt ℝ (i+j:ℕ) (ft ∘ wideSwap) 0 := by
    apply ContDiffAt.comp 0 _ wideSwap.contDiff.contDiffAt
    simpa only [map_zero] using hft
  have he : f ∘ wideLongFirstAt q = ft ∘ wideSwap := rfl
  let v := mixedAxisWord i j
  let w := fun l => !(v l)
  have hswap : iteratedFDeriv ℝ (i+j) (ft ∘ wideSwap) 0 =
      (iteratedFDeriv ℝ (i+j) ft 0).compContinuousLinearMap (fun _ => wideSwap.toContinuousLinearMap) := by
    simpa only [preimage_univ,iteratedFDerivWithin_univ,map_zero,ContinuousLinearEquiv.coe_coe] using
      wideSwap.iteratedFDerivWithin_comp_right (s := univ) ft uniqueDiffOn_univ (mem_univ _) (i+j)
  have hword : (fun l => wideSwap (axis (v l))) = axis ∘ w := by
    funext l
    cases hv : v l <;> simp [w, hv, wideSwap, axis]
  obtain ⟨hvi,hvj⟩ := mixedAxisWord_counts i j
  have hwj : horizontalCount w = j := by simpa [w,horizontalCount,verticalCount] using hvj
  have hwi : verticalCount w = i := by simpa [w,horizontalCount,verticalCount] using hvi
  have hj : ContDiffAt ℝ (j+i:ℕ) ft 0 := by simpa only [Nat.add_comm j i] using hft
  have hq : ContDiffAt ℝ (j+i:ℕ) f q := by simpa only [Nat.add_comm j i] using hf
  calc
    _ = axisJet ft (i+j) w := by
      rw [he,mixedJet_eq_axisTensor _ i j _ hf',hswap]
      exact congrArg (iteratedFDeriv ℝ (i+j) ft 0) hword
    _ = mixedJet ft j i 0 := axisJet_eq_mixedJet_of_counts (Nat.add_comm i j) hft w hwj hwi
    _ = _ := by
      rw [mixedJet_eq_axisTensor _ j i _ hj,mixedJet_eq_axisTensor _ j i _ hq]
      have hh := iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=f) (j+i) q (0:Plane)
      rw [add_zero] at hh
      exact congrArg (fun x : Plane [×(j+i)]→L[ℝ] ℝ => x (axis ∘ mixedAxisWord j i)) hh

private theorem wide_mixedJet_germ {f g : Plane → ℝ} {q : Plane}
    (h : f =ᶠ[𝓝 q] g) (i j : ℕ) : mixedJet f i j q = mixedJet g i j q := by
  have hlocal : ∀ᶠ u in 𝓝 q, ∀ᶠ v in 𝓝 u, f v = g v := h.eventually_nhds
  have hH (i : ℕ) : horizontalJet f i =ᶠ[𝓝 q] horizontalJet g i := by
    filter_upwards [hlocal] with u hu
    rw [horizontalJet_eq_iteratedDeriv,horizontalJet_eq_iteratedDeriv]
    have hh : f =ᶠ[𝓝 u] g := hu
    exact (hh.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto).iteratedDeriv_eq i
  rw [mixedJet_eq_iteratedDeriv,mixedJet_eq_iteratedDeriv]
  exact ((hH i).comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto).iteratedDeriv_eq j

private theorem wide_mixedJet_first (f : Plane → ℝ) (i j : ℕ) :
    mixedJet f (i+1) j = mixedJet (derivX f) i j := by
  unfold mixedJet horizontalJet
  rw [Function.iterate_succ_apply]

private theorem wide_mixedJet_second_only (f : Plane → ℝ) (j : ℕ) :
    mixedJet f 0 (j+1) = mixedJet (derivY f) 0 j := by
  unfold mixedJet horizontalJet
  rw [Function.iterate_zero_apply,Function.iterate_zero_apply,Function.iterate_succ_apply]

private theorem wide_derivX_center (f : Plane → ℝ) (q : Plane) (b : ℝ) :
    derivX (fun u => f (wideLongFirstAt q u)-b) = derivY f ∘ wideLongFirstAt q := by
  funext u
  change deriv (fun x => f (q.1+u.2,q.2+x)-b) u.1 =
    deriv (fun z => f (q.1+u.2,z)) (q.2+u.1)
  rw [deriv_sub_const]
  exact deriv_comp_const_add (fun z : ℝ => f (q.1+u.2,z)) q.2 u.1

private theorem wide_derivY_center (f : Plane → ℝ) (q : Plane) (b : ℝ) :
    derivY (fun u => f (wideLongFirstAt q u)-b) = derivX f ∘ wideLongFirstAt q := by
  funext u
  change deriv (fun y => f (q.1+y,q.2+u.1)-b) u.2 =
    deriv (fun z => f (z,q.2+u.1)) (q.1+u.2)
  rw [deriv_sub_const]
  exact deriv_comp_const_add (fun z : ℝ => f (z,q.2+u.1)) q.1 u.2

private theorem wide_centeredSeed_higher (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (j : ℕ)
    (hΓ : ContDiffAt ℝ (j+2:ℕ) Γ (g 5)) :
    iteratedDeriv (j+2) (centeredSeed Γ g) 0 = iteratedDeriv (j+2) Γ (g 5) := by
  let shifted := fun t : ℝ => Γ (g 5+t)-Γ (g 5)
  have hd : ContDiffAt ℝ (j+2:ℕ) shifted 0 :=
    ((show ContDiffAt ℝ (j+2:ℕ) Γ (g 5+0) by simpa only [add_zero] using hΓ).comp 0
      (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
  have hlin : ContDiffAt ℝ (j+2:ℕ) (fun t : ℝ => g 3*t) 0 := contDiffAt_const.mul contDiffAt_id
  have hlin0 : iteratedDeriv (j+2) (fun t : ℝ => g 3*t) 0 = 0 := by
    rw [iteratedDeriv_succ']
    have hh : deriv (fun t : ℝ => g 3*t) = fun _ => g 3 := by
      funext x
      simpa using ((hasDerivAt_id x).const_mul (g 3)).deriv
    rw [hh,iteratedDeriv_succ',deriv_const']
    rw [wide_iteratedDeriv_zero]
  change iteratedDeriv (j+2) (shifted - (fun t : ℝ => g 3*t)) 0 = _
  rw [iteratedDeriv_sub hd hlin,hlin0,sub_zero,iteratedDeriv_succ']
  have hh : deriv shifted = deriv (fun t : ℝ => Γ (g 5+t)) := funext (fun _ => deriv_sub_const _)
  rw [hh,← iteratedDeriv_succ']
  exact (congrFun (iteratedDeriv_comp_const_add (j+2) Γ (g 5)) 0).trans (by rw [add_zero])

/-- Graph of the same phase in the selected endpoint frame. -/
def widePreparedGraph (g : Fin 6 → ℝ) (c : Plane → ℝ) : (Fin 2 → ℝ) → ℝ :=
  originalGaussGraphPullback g (fun u => c (u 0,u 1))

private theorem wide_point_center (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (q : Plane)
    (hy : g 4=q.2+Γ q.1) (hz : g 5=q.1) (u : Plane) :
    originalGaussGraphBaseChange g (tangentOfPlane (shear (centeredSeed Γ g) u)) =
      tangentOfPlane (point Γ (wideLongFirstAt q u)) := by
  have h := physicalRibbonCoordinates_normalized Γ g hy hz (tangentOfPlane u)
  have hL : tangentOfPlane (shear (centeredSeed Γ g) u) = normalizedRibbonCoordinates Γ g (tangentOfPlane u) := by
    simp [normalizedRibbonCoordinates,shear]
  rw [hL,h]
  funext i
  fin_cases i
  · simp [physicalRibbonCoordinates,point,wideLongFirstAt]
    ring
  · simp [physicalRibbonCoordinates,point,wideLongFirstAt]

private theorem wide_positive_readout {k : ℕ} (F : CoefficientSpace k) (c : Plane → ℝ)
    (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (q : Plane) (hy : g 4=q.2+Γ q.1) (hz : g 5=q.1)
    (n : ℕ) (hn : 1≤n) :
    (graphRestriction (originalUpperCoefficientPullback F g) (widePreparedGraph g c) n ∘
      tangentOfPlane) ∘ shear (centeredSeed Γ g) =
      (nullNormalScalar F c n ∘ point Γ) ∘ wideLongFirstAt q := by
  funext u
  simp only [Function.comp_apply,graphRestriction,widePreparedGraph]
  rw [originalUpperCoefficientPullback_graph_root F g n hn,wide_point_center Γ g q hy hz]
  simp [nullNormalScalar]

private theorem wide_parent_readout {k : ℕ} (F : CoefficientSpace k) (c : Plane → ℝ)
    (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (q : Plane) (hy : g 4=q.2+Γ q.1) (hz : g 5=q.1)
    (hx : g 2=c (point Γ q)) :
    (graphRestriction (originalUpperCoefficientPullback F g) (widePreparedGraph g c) 0 ∘
      tangentOfPlane) ∘ shear (centeredSeed Γ g) =
      fun u => nullNormalScalar F c 0 (point Γ (wideLongFirstAt q u))-
        nullNormalScalar F c 0 (point Γ q) := by
  have hx' : g 2 = (fun v : Fin 2 → ℝ => c (v 0,v 1)) ![g 4,g 5] := by
    simpa [hy,hz,point,add_comm] using hx
  have h := normalizedRibbonGraphValue F (fun v : Fin 2 → ℝ => c (v 0,v 1)) Γ g hy hz hx'
  funext u
  have hh := congrFun h (tangentOfPlane u)
  simpa [graphRestriction,graphValue,originalNormalPhase,widePreparedGraph,normalizedRibbonCoordinates,
    physicalRibbonCoordinates,tangentOfPlane_apply,shear,wideLongFirstAt,point,add_comm,add_left_comm,
    add_assoc] using hh

private theorem wide_affine_second_zero (a b x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => a*t+b) x = 0 := by
  change iteratedDeriv (1+1) (fun t : ℝ => a*t+b) x = 0
  rw [iteratedDeriv_succ']
  have hf : deriv (fun t : ℝ => a*t+b) = fun _ => a := by
    funext t
    simpa using (((hasDerivAt_id t).const_mul a).add_const b).deriv
  rw [hf,iteratedDeriv_one,deriv_const']

private theorem wide_graph_base_center (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (q : Plane)
    (hy : g 4=q.2+Γ q.1) (hz : g 5=q.1) :
    (fun u : Plane => (u.1+g 3*u.2+g 4,u.2+g 5)) 0 = point Γ q := by
  simp [point,hy,hz,add_comm]

private theorem wide_curvature_readout (c : Plane → ℝ) (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (q : Plane)
    {E : Set Plane} (hE : IsOpen E) (hc : ContDiffOn ℝ ∞ c E) (hq : point Γ q ∈ E)
    (hΓ : ContDiffAt ℝ ∞ Γ q.1) (hy : g 4=q.2+Γ q.1) (hz : g 5=q.1) :
    (horizontalJet (widePreparedGraph g c ∘ tangentOfPlane) 2 ∘ shear (centeredSeed Γ g))
      =ᶠ[𝓝 0] ((derivX (derivX c) ∘ point Γ) ∘ wideLongFirstAt q) := by
  let b := fun u : Plane => (u.1+g 3*u.2+g 4,u.2+g 5)
  let old := centeredSeed Γ g
  have hb0 : b 0 = point Γ q := wide_graph_base_center Γ g q hy hz
  have hb : Continuous b := ((continuous_fst.add (continuous_const.mul continuous_snd)).add
    continuous_const).prodMk (continuous_snd.add continuous_const)
  have hΓ0 : ContDiffAt ℝ ∞ Γ (g 5+0) := by simpa only [add_zero,hz] using hΓ
  have hOld : ContDiffAt ℝ ∞ old 0 :=
    ((hΓ0.comp 0 (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const).sub
      (contDiffAt_const.mul contDiffAt_id)
  have hs : ContinuousAt (shear old) 0 :=
    ((contDiffAt_fst.add (hOld.comp 0 contDiffAt_snd)).prodMk contDiffAt_snd).continuousAt
  have hs0 : shear old 0=0 := by simp [shear,old,centeredSeed_at_zero]
  have hDom : ∀ᶠ u in 𝓝 (0:Plane), b (shear old u) ∈ E := by
    apply ((hb.continuousAt.comp hs).tendsto)
    simpa only [Function.comp_apply,hs0,hb0] using (hE.mem_nhds hq)
  filter_upwards [hDom] with u hu
  let v := shear old u
  have hv : b v ∈ E := hu
  have hLoc : ContDiffAt ℝ (2:ℕ) (fun t : ℝ => c (t+g 3*v.2+g 4,v.2+g 5)) v.1 :=
    ((hc.contDiffAt (hE.mem_nhds hv)).of_le (wide_nat_le_smooth 2)).comp v.1
      (((contDiffAt_id.add contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_const)
  have haff : ContDiffAt ℝ (2:ℕ) (fun t : ℝ => g 0*t+(g 1*v.2+g 2)) v.1 :=
    (contDiffAt_const.mul contDiffAt_id).add contDiffAt_const
  have hrep : (fun t : ℝ => widePreparedGraph g c (tangentOfPlane (t,v.2))) =
      (fun t : ℝ => c (t+g 3*v.2+g 4,v.2+g 5)) - (fun t : ℝ => g 0*t+(g 1*v.2+g 2)) := by
    funext t
    simp [widePreparedGraph,originalGaussGraphPullback,originalGaussGraphBaseChange]
    ring
  have hx : horizontalJet (widePreparedGraph g c ∘ tangentOfPlane) 2 v =
      horizontalJet c 2 (b v) := by
    rw [horizontalJet_eq_iteratedDeriv,horizontalJet_eq_iteratedDeriv]
    change iteratedDeriv 2 (fun t : ℝ => widePreparedGraph g c (tangentOfPlane (t,v.2))) v.1 = _
    rw [hrep,iteratedDeriv_sub hLoc haff,wide_affine_second_zero,sub_zero]
    have he : (fun t : ℝ => c (t+g 3*v.2+g 4,v.2+g 5)) =
        fun t : ℝ => c (t+(g 3*v.2+g 4),v.2+g 5) := by
      funext t
      rw [add_assoc]
    rw [he]
    simpa [b,add_assoc] using congrFun
      (iteratedDeriv_comp_add_const 2 (fun t : ℝ => c (t,v.2+g 5)) (g 3*v.2+g 4)) v.1
  have hbEq : b v = point Γ (wideLongFirstAt q u) := by
    have hh := wide_point_center Γ g q hy hz u
    exact Prod.ext (by simpa [b,v,originalGaussGraphBaseChange,add_assoc] using congrFun hh 0)
      (by simpa [b,v,originalGaussGraphBaseChange] using congrFun hh 1)
  exact hx.trans (by rw [hbEq]; rfl)

/-- Actual jointly prepared short-first widths from the same point in the
long-first original roster. The parent constant is removed in its own frame. -/
theorem prepared_wide_widths_from_joint_roster {k : ℕ}
    (F : CoefficientSpace k) (c d : Plane → ℝ) (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (q : Plane)
    {E : Set Plane} (hE : IsOpen E) (hc : ContDiffOn ℝ ∞ c E) (hq : point Γ q ∈ E)
    (hΓ : ContDiffAt ℝ ∞ Γ q.1) (hy : g 4=q.2+Γ q.1) (hz : g 5=q.1) (hx : g 2=c (point Γ q))
    {ref M A B w H : ℝ} (hw : 0<w) (hH : 0<H) (hA : 0≤A)
    (bounds : RibbonReadoutIndex k → ℝ)
    (hJets : ∀ n i j, i+j≤2*k →
      |mixedJet (ribbonScalarRoster F c d Γ ref n ∘ point Γ) i j q| * (H^i*w^j)≤bounds n)
    (hPositive : ∀ n : Fin k, bounds (.inl (.inl n))≤B)
    (hCurv : bounds (.inl (.inr 2))≤B)
    (hShort : bounds (.inl (.inr 1))*w≤A) (hLong : bounds (.inr ())≤A)
    (hSeed : ∀ i : SeedOrder k, |iteratedDeriv (derivativeOrder i) (centeredSeed Γ g) 0| *H^derivativeOrder i ≤
      M*w*H^countOrder i) :
    PreparedWideWidths (originalUpperCoefficientPullback F g) (widePreparedGraph g c)
      (centeredSeed Γ g) w H M A B := by
  let f := nullNormalScalar F c 0
  let fL := f ∘ point Γ
  let J := originalUpperCoefficientPullback F g
  let C := widePreparedGraph g c
  let old := centeredSeed Γ g
  have hΓ0 : ContDiffAt ℝ ∞ Γ (g 5+0) := by simpa only [add_zero,hz] using hΓ
  have hOld : ContDiffAt ℝ ∞ old 0 :=
    ((hΓ0.comp 0 (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const).sub
      (contDiffAt_const.mul contDiffAt_id)
  have hPoint : ContDiffAt ℝ ∞ (point Γ) q :=
    ((hΓ.comp q contDiffAt_fst).add contDiffAt_snd).prodMk contDiffAt_fst
  have hRoster (n : NullReadoutIndex k) : ContDiffAt ℝ ∞ (nullScalarRoster F c ref n ∘ point Γ) q :=
    ((nullScalarRoster_contDiffOn F hE hc ref n).contDiffAt (hE.mem_nhds hq)).comp q hPoint
  have hF : ContDiffAt ℝ ∞ fL q :=
    ((nullNormalScalar_contDiffOn F hc 0).contDiffAt (hE.mem_nhds hq)).comp q hPoint
  have hX : derivY fL = (derivX f) ∘ point Γ := by
    funext v
    change deriv (fun s => f (Γ v.1+s,v.1)) v.2 = deriv (fun s => f (s,v.1)) (Γ v.1+v.2)
    exact deriv_comp_const_add (fun s : ℝ => f (s,v.1)) (Γ v.1) v.2
  have hV : derivX fL =ᶠ[𝓝 q] (ribbonParentVertical f d Γ ∘ point Γ) := by
    have hE' : ∀ᶠ v in 𝓝 q, point Γ v ∈ E := hPoint.continuousAt.tendsto (hE.mem_nhds hq)
    have hΓ' : ∀ᶠ v in 𝓝 q, DifferentiableAt ℝ Γ v.1 := by
      have hΓ1 : ContDiffAt ℝ (1:ℕ) Γ q.1 := hΓ.of_le (wide_nat_le_smooth 1)
      have hh := (hΓ1.eventually (by norm_num)).mono (fun _ h => h.differentiableAt le_rfl)
      exact continuous_fst.continuousAt.tendsto hh
    filter_upwards [hE',hΓ'] with v hv hg
    exact ribbonParentVertical_eq (d:=d)
      (((nullNormalScalar_contDiffOn F hc 0).contDiffAt (hE.mem_nhds hv)).differentiableAt (by simp)) hg
  have hVsm : ContDiffAt ℝ ∞ (ribbonParentVertical f d Γ ∘ point Γ) q :=
    (contDiffAt_derivX hF).congr_of_eventuallyEq hV.symm
  have hCs : ContDiffAt ℝ ∞ (C ∘ tangentOfPlane) 0 := by
    let base := fun u : Plane => (u.1+g 3*u.2+g 4,u.2+g 5)
    have hb : ContDiffAt ℝ ∞ base 0 :=
      ((contDiffAt_fst.add (contDiffAt_const.mul contDiffAt_snd)).add contDiffAt_const).prodMk
        (contDiffAt_snd.add contDiffAt_const)
    have hb0 : base 0=point Γ q := wide_graph_base_center Γ g q hy hz
    have hf : ContDiffAt ℝ ∞ (c ∘ base) 0 :=
      (hb0.symm ▸ hc.contDiffAt (hE.mem_nhds hq)).comp 0 hb
    have hEq : C ∘ tangentOfPlane = fun u : Plane => c (base u)-g 0*u.1-g 1*u.2-g 2 := by
      funext u
      simp [C,widePreparedGraph,originalGaussGraphPullback,originalGaussGraphBaseChange,base]
    rw [hEq]
    exact ((hf.sub (contDiffAt_const.mul contDiffAt_fst)).sub
      (contDiffAt_const.mul contDiffAt_snd)).sub contDiffAt_const
  have hParent : (graphRestriction J C 0 ∘ tangentOfPlane) ∘ shear old =
      fun u => fL (wideLongFirstAt q u)-f (point Γ q) := wide_parent_readout F c Γ g q hy hz hx
  refine ⟨hOld.of_le (wide_nat_le_smooth _),
    centeredSeed_at_zero _ _,hSeed,?_,?_,?_,?_,?_⟩
  · intro n hn hnk i j hij
    let a : Fin k := ⟨n-1,by omega⟩
    have ha : a.val+1=n := by dsimp [a]; omega
    have hs := hRoster (.inl a)
    have hj := hJets (.inl (.inl a)) j i (by omega)
    rw [wide_positive_readout F c Γ g q hy hz n hn]
    have h1 := wide_mixedJet_center_swap (i:=i) (j:=j)
      (hs.of_le (wide_nat_le_smooth _))
    simp only [nullScalarRoster,ha] at h1
    rw [h1,mul_comm (w^i)]
    have hb : |mixedJet (nullNormalScalar F c n ∘ point Γ) j i q| * (H^j*w^i)≤bounds (.inl (.inl a)) := by
      simpa only [ribbonScalarRoster,Sum.elim_inl,nullScalarRoster,ha] using hj
    exact hb.trans (hPositive a)
  · have ht : horizontalJet (C ∘ tangentOfPlane) 2 = derivX (derivX (C ∘ tangentOfPlane)) := rfl
    rw [ht]
    exact (contDiffAt_derivX (contDiffAt_derivX hCs)).of_le
      (wide_nat_le_smooth _)
  · intro i j hij
    rw [wide_mixedJet_germ (wide_curvature_readout c Γ g q hE hc hq hΓ hy hz) i j]
    have hs := hRoster (.inr 2)
    have ht := wide_mixedJet_center_swap (i:=i) (j:=j)
      (hs.of_le (wide_nat_le_smooth _))
    change mixedJet (((derivX (derivX c)) ∘ point Γ) ∘ wideLongFirstAt q) i j 0 = _ at ht
    rw [ht,mul_comm (w^i)]
    have hb := hJets (.inl (.inr 2)) j i (by omega)
    exact hb.trans hCurv
  · intro j hj
    rw [hParent]
    cases j with
    | zero => simp [fL,wideLongFirstAt_zero,mul_nonneg hA hH.le]
    | succ j =>
      rw [wide_mixedJet_second_only, wide_derivY_center fL q (f (point Γ q))]
      have he := wide_mixedJet_germ (hV.comp_tendsto
        ((wideLongFirstAt_smooth q 0).continuous.continuousAt.tendsto.trans (by rw [wideLongFirstAt_zero]))) 0 j
      rw [he]
      rw [wide_mixedJet_center_swap (i:=0) (j:=j)
        (hVsm.of_le (wide_nat_le_smooth _))]
      have hb := (hJets (.inr ()) j 0 (by omega)).trans hLong
      simp only [ribbonScalarRoster,Sum.elim_inr,pow_zero,mul_one] at hb
      rw [pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb hH.le
  · intro i j hi hij
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [hParent,wide_mixedJet_first,wide_derivX_center fL q (f (point Γ q)),hX]
    have hs := hRoster (.inr 1)
    change ContDiffAt ℝ ∞ (derivX f ∘ point Γ) q at hs
    rw [wide_mixedJet_center_swap (i:=i) (j:=j)
      (hs.of_le (wide_nat_le_smooth _))]
    have hb := hJets (.inl (.inr 1)) j i (by omega)
    change |mixedJet (derivX f ∘ point Γ) j i q| *(H^j*w^i)≤bounds (.inl (.inr 1)) at hb
    rw [pow_succ,show (w^i*w)*H^j=(H^j*w^i)*w by ring,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb hw.le).trans hShort

private theorem original_wide_prepared_weight {P w H R B : ℝ} {e widthPow N i j : ℕ}
    (hP : 1≤P) (hw : 0<w) (hH : 0<H) (hR : 0<R) (hB : 0≤B)
    (hwidth : w≤P^widthPow*R) (hij : i+j≤N) {z : ℝ}
    (hz : |z|≤P^e*B/(H^i*R^j)) : |z| * (H^i*w^j)≤P^(e+widthPow*N)*B := by
  have hRpow : 0<H^i*R^j := by positivity
  have hWj : w^j≤(P^widthPow)^j*R^j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hw.le hwidth j
  have hE : e+widthPow*j≤e+widthPow*N := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  calc
    _ ≤ |z| * (H^i*((P^widthPow)^j*R^j)) := by gcongr
    _ = (|z| *(H^i*R^j))*(P^widthPow)^j := by ring
    _ ≤ (P^e*B)*(P^widthPow)^j := mul_le_mul_of_nonneg_right ((le_div_iff₀ hRpow).mp hz) (by positivity)
    _ = P^(e+widthPow*j)*B := by rw [pow_add,pow_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP hE) hB

private theorem original_wide_seed_weight {k e A₀ : ℕ} {P w H : ℝ}
    (hP : 2≤P) (hw : 1≤w) (hH : 1≤H)
    (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (hΓ : ContDiffAt ℝ ∞ Γ (g 5))
    (hFirst : |deriv Γ (g 5)-g 3|≤P^e*w)
    (hHigher : ∀ j : ℕ, 2≤j → j≤k →
      |iteratedDeriv j Γ (g 5)|≤P^e*wideSeedBound (P^A₀) w H*H^(1-(j:ℤ))) :
    ∀ i : SeedOrder k, |iteratedDeriv (derivativeOrder i) (centeredSeed Γ g) 0| *H^derivativeOrder i ≤
      P^(e+A₀+4)*w*H^countOrder i := by
  have hp : 1≤P := by linarith
  have hw0 : 0≤w := le_trans zero_le_one hw
  have hH0 : 0<H := lt_of_lt_of_le zero_lt_one hH
  rintro (_ | i)
  · simp only [derivativeOrder,countOrder,iteratedDeriv_one,pow_one]
    rw [centeredSeed_first Γ g (hΓ.differentiableAt (wide_nat_le_smooth 1))]
    exact mul_le_mul_of_nonneg_right (hFirst.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (by omega)) hw0)) hH0.le
  · let j := i.val+2
    have hj : j≤k := by dsimp [j]; have := i.isLt; omega
    change |iteratedDeriv (i.val+2) (centeredSeed Γ g) 0| * H^j≤P^(e+A₀+4)*w*H^2
    rw [wide_centeredSeed_higher Γ g i.val (hΓ.of_le (wide_nat_le_smooth _))]
    have hPow : H^(1-(j:ℤ))*H^j=H := by
      rw [← zpow_natCast H j,← zpow_add₀ hH0.ne',sub_add_cancel,zpow_one]
    have h15 : (15:ℝ)≤P^4 := (show (15:ℝ)≤2^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hP 4)
    calc
      _ ≤ (P^e*wideSeedBound (P^A₀) w H*H^(1-(j:ℤ)))*H^j :=
        mul_le_mul_of_nonneg_right (hHigher j (by dsimp [j]; omega) hj) (by positivity)
      _ = P^(e+A₀)*15*w*H^2 := by rw [mul_assoc,hPow,pow_add]; unfold wideSeedBound; ring
      _ ≤ P^(e+A₀)*P^4*w*H^2 := by gcongr
      _ = _ := by simp only [pow_add]

private theorem original_wide_roster_amplitudes {k u nPow rPow : ℕ} {P w U L C : ℝ}
    (hP : 2≤P) (hw : 1≤w) (hU0 : 0≤U) (hU : U≤P^u) (hC : C≤P^u)
    (hN : nullOriginalNormalBudget k≤P^nPow) :
    let Q := P^(u+max nPow (rPow+2))
    (∀ n : Fin k, ribbonScalarBudgets k rPow P w U L C (.inl (.inl n))≤Q) ∧
    ribbonScalarBudgets k rPow P w U L C (.inl (.inr 2))≤Q ∧
    ribbonScalarBudgets k rPow P w U L C (.inl (.inr 1))≤Q ∧
    ribbonScalarBudgets k rPow P w U L C (.inr ())≤Q*w := by
  intro Q
  have hP1 : 1≤P := by linarith
  have hw₀ := zero_le_one.trans hw
  have hQ (s : ℕ) (hs : s≤max nPow (rPow+2)) : P^(u+s)≤Q :=
    pow_le_pow_right₀ hP1 (Nat.add_le_add_left hs _)
  refine ⟨?_,hC.trans (pow_le_pow_right₀ hP1 (Nat.le_add_right _ _)),
    hU.trans (pow_le_pow_right₀ hP1 (Nat.le_add_right _ _)),?_⟩
  · intro n
    change nullOriginalNormalBudget k*U≤Q
    calc
      _ ≤ P^nPow*P^u := mul_le_mul hN hU hU0 (by positivity)
      _ = P^(u+nPow) := by rw [pow_add,mul_comm]
      _ ≤ Q := hQ _ (le_max_left ..)
  · have hr : 1≤P^rPow := one_le_pow₀ hP1
    have hrw : 1≤P^rPow*w := by nlinarith only [mul_le_mul hr hw (zero_le_one) (by positivity : 0≤P^rPow)]
    have h4 : (4:ℝ)≤P^2 := (show (4:ℝ)≤2^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hP 2)
    change U*(1+3*P^rPow*w)≤Q*w
    calc
      _ ≤ U*(4*(P^rPow*w)) := mul_le_mul_of_nonneg_left (by linarith) hU0
      _ ≤ P^u*(P^2*(P^rPow*w)) := by gcongr
      _ = P^(u+(rPow+2))*w := by rw [pow_add,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hQ _ (le_max_right ..)) hw₀

/-- Exact width handoff at one good point of the source ribbon certificate.
The prepared widths and local seed regularity are explicit because the
existential certificate type erases those construction facts. -/
theorem prepared_wide_widths_from_moderate_certificate {ι : Type} [DecidableEq ι]
    {k e ratePow comparePow widthPow u nPow : ℕ}
    {P Λ a b w h cP U B : ℝ} {l r : ℝ → ℝ} {E core : Set Plane}
    {c d v : Plane → ℝ} {retain : Plane → Prop} {labels : Finset ι}
    {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ}
    (F : CoefficientSpace k) (ref : ℝ)
    (X : JointRibbonCertificate P Λ (P^(max ratePow comparePow)) e (2*k) (a:=a) (b:=b)
      (w:=w) (h:=h) (cP:=cP) l r E core c d v retain labels rep fixed
      (ribbonScalarRoster F c d (corridorMid l r) ref)
      (ribbonScalarBudgets k ratePow P w U (geomLength w (b-a) h) B))
    (hP : 2≤P) (hw : 1≤w) (hH : 1≤b-a) (hWide : b-a≤w)
    (hE : IsOpen E) (hc : ContDiffOn ℝ ∞ c E) (hU0 : 0≤U) (hB0 : 0≤B)
    (hU : U≤P^u) (hB : B≤P^u) (hN : nullOriginalNormalBudget k≤P^nPow)
    (hL : X.prepared.longitudinal=b-a) (hW : w≤P^widthPow*X.prepared.transverse)
    (q : Plane) (hq : q∈X.prepared.goodParam)
    (hΓ : ContDiffAt ℝ ∞ (corridorMid l r) q.1)
    (g : Fin 6 → ℝ) (hy : g 4=q.2+corridorMid l r q.1) (hz : g 5=q.1)
    (hx : g 2=c (point (corridorMid l r) q)) (hd : g 3=d (point (corridorMid l r) q)) :
    let E₀ := e+max ratePow comparePow+4
    let E₁ := e+widthPow*(2*k)+(u+max nPow (ratePow+2))
    PreparedWideWidths (originalUpperCoefficientPullback F g) (widePreparedGraph g c)
      (centeredSeed (corridorMid l r) g) w (b-a) (P^E₀) (P^E₁*w) (P^E₁) := by
  intro E₀ E₁
  let Γ := corridorMid l r
  let H := b-a
  let amp := ribbonScalarBudgets k ratePow P w U (geomLength w H h) B
  let a₀ : ℕ := e+widthPow*(2*k)
  let Q := P^(u+max nPow (ratePow+2))
  have hp : 1≤P := by linarith
  have hw' : 0<w := lt_of_lt_of_le zero_lt_one hw
  have hH' : 0<H := lt_of_lt_of_le zero_lt_one hH
  have hpoint : point Γ q ∈ E := by
    apply X.prepared.inside
    have hsub := X.prepared.goodParam_subset hq
    rw [X.actual_patch] at hsub ⊢
    exact ⟨q,hsub,rfl⟩
  have hAmp : ∀ i, 0≤amp i := by
    rintro (i | _)
    · apply parabolicScalarBudgets_nonnegative hU0 _ hB0
      exact hw'.le.trans (le_max_left ..)
    · change 0≤U*(1+3*P^ratePow*w)
      positivity
  have hj (n : RibbonReadoutIndex k) (i j : ℕ) (hij : i+j≤2*k) :
      |mixedJet (ribbonScalarRoster F c d Γ ref n ∘ point Γ) i j q| * (H^i*w^j)≤P^a₀*amp n := by
    have hb := X.prepared.scalar_jets q hq n i j hij
    rw [X.actual_patch,hL] at hb
    exact original_wide_prepared_weight hp hw' hH' X.prepared.pos_short (hAmp n) hW hij hb
  obtain ⟨hPositive,hCurv,hShort,hLong⟩ := original_wide_roster_amplitudes (k:=k) (rPow:=ratePow)
    (L:=geomLength w H h) hP hw hU0 hU hB hN
  have hM : P^a₀*Q=P^E₁ := (pow_add _ _ _).symm
  have hSeed := X.seed_wide hWide q hq
  apply prepared_wide_widths_from_joint_roster F c d Γ g q hE hc hpoint hΓ hy hz hx (ref:=ref)
    hw' hH' (by positivity) (fun n => P^a₀*amp n) hj
  · intro n
    rw [← hM]
    exact mul_le_mul_of_nonneg_left (hPositive n) (by positivity)
  · rw [← hM]
    exact mul_le_mul_of_nonneg_left hCurv (by positivity)
  · rw [← hM,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hShort hw'.le) (by positivity)
  · rw [← hM,mul_assoc]
    exact mul_le_mul_of_nonneg_left hLong (by positivity)
  · apply original_wide_seed_weight hP hw hH Γ g (by rwa [hz])
    · rw [hz,hd]
      exact hSeed.2
    · intro j hj₂ hjk
      rw [hz]
      exact hSeed.1 j hj₂ (by omega)

/-- Local smoothness of the actual midpoint holds outside the finite cuts
of its saved analytic subdivision, including when the side graphs were capped. -/
theorem wide_moderate_seed_analytic_off_cuts {a b w T : ℝ} {l r : ℝ → ℝ} {K : ℕ}
    (X : CappedCell a b w T l r K) :
    ∃ cuts : Set ℝ, cuts.Finite ∧ ∀ z∈Ioo a b, z∉cuts → AnalyticAt ℝ (corridorMid l r) z := by
  let S := X.subdivision
  let cuts := Set.range (fun j : Fin (S.n+1) => S.cut j.val)
  refine ⟨cuts,Set.finite_range _,?_⟩
  intro z hz hzCut
  rcases S.cover hz with ⟨j,hj,hzj⟩ | ⟨j,hj,he⟩
  · have hm : AnalyticAt ℝ (corridorMid X.left X.right) z := by
      unfold corridorMid
      exact ((S.left_analytic j hj z hzj).add (S.right_analytic j hj z hzj)).div
        analyticAt_const (by norm_num)
    have hNear : ∀ᶠ t in 𝓝 z, t∈Ioo a b := isOpen_Ioo.mem_nhds hz
    exact hm.congr (hNear.mono (fun _ ht => X.midpoint_eq ht))
  · exact (hzCut ⟨⟨j,by omega⟩,he.symm⟩).elim

/-- Removing just the actual cuts preserves the physical Lebesgue measure
of the very same prepared good set. -/
theorem wide_moderate_good_analytic_subset {a b w T R : ℝ} {l r : ℝ → ℝ} {K : ℕ}
    (X : CappedCell a b w T l r K) {G : Set Plane}
    (hG : MeasurableSet G) (hSub : G ⊆ ribbonParams a b R)
    (hPhys : MeasurableSet (point (corridorMid l r) '' G)) :
    ∃ G' : Set Plane, MeasurableSet G' ∧ G'⊆G ∧
      MeasurableSet (point (corridorMid l r) '' G') ∧
      volume (point (corridorMid l r) '' G')=volume (point (corridorMid l r) '' G) ∧
      ∀ q∈G', ContDiffAt ℝ ∞ (corridorMid l r) q.1 := by
  obtain ⟨cuts,hCuts,hAnalytic⟩ := wide_moderate_seed_analytic_off_cuts X
  let G' := G \ (Prod.fst ⁻¹' cuts)
  let Bad : Set Plane := (univ : Set ℝ) ×ˢ cuts
  have hEq : point (corridorMid l r) '' G' = point (corridorMid l r) '' G \ Bad := by
    ext p
    constructor
    · rintro ⟨q,⟨hGq,hBad⟩,rfl⟩
      exact ⟨⟨q,hGq,rfl⟩,fun h => hBad h.2⟩
    · rintro ⟨⟨q,hGq,rfl⟩,hBad⟩
      exact ⟨q,⟨hGq,fun h => hBad ⟨mem_univ _,h⟩⟩,rfl⟩
  have hBad : volume Bad=0 := by
    change (volume.prod volume) ((univ : Set ℝ) ×ˢ cuts)=0
    rw [Measure.prod_prod,hCuts.countable.measure_zero volume,mul_zero]
  refine ⟨G',hG.diff (measurable_fst hCuts.measurableSet),diff_subset,?_,?_,?_⟩
  · rw [hEq]
    exact hPhys.diff (MeasurableSet.univ.prod hCuts.measurableSet)
  · rw [hEq,measure_diff_null hBad]
  · intro q hq
    exact (hAnalytic q.1 (hSub hq.1).1 hq.2).contDiffAt

/-- The literal width of the original prepared parameter rectangle gives
the comparison used by the native ribbon width handoff. -/
theorem wide_moderate_literal_width {P cP w R : ℝ} {b : ℕ}
    (hw : 0≤w) (hcP : 0<cP) (hi : cP⁻¹≤P^b) (hR : R=2*(cP*w)) : w≤P^b*R := by
  rw [hR]
  have hw' : w≤2*w := by linarith
  have h1 := mul_le_mul_of_nonneg_right hi (show 0≤2*(cP*w) by positivity)
  calc
    w ≤ 2*w := hw'
    _ = cP⁻¹*(2*(cP*w)) := by field_simp; ring
    _ ≤ _ := h1

/-- At the actual original ribbon result, the saved area comparison
supplies the transverse scale bound, and the exported literal identities
fix both derivative scales. -/
theorem prepared_wide_widths_from_original_ribbon_result {ι : Type} [DecidableEq ι]
    {k e ratePow comparePow fmtSize fmtDegree u nPow : ℕ}
    {F : CoefficientSpace k} {P Λ U B : ℝ} {E : Set Plane}
    {c d v : Plane → ℝ} {retain : Plane → Prop} {labels : Finset ι}
    {rep : ι → Plane} {fixed : ι → Fin 6 → ℝ} {tag : ℝ × ℝ}
    (Q : OriginalRibbonBandResult F P Λ U B (2*k) e ratePow comparePow fmtSize fmtDegree
      E c d v retain labels rep fixed .moderateRibbon tag)
    (hP : 2≤P) (hw : 1≤Q.w) (hH : 1≤Q.b-Q.a) (hWide : Q.b-Q.a≤Q.w)
    (hE : IsOpen E) (hc : ContDiffOn ℝ ∞ c E) (hU0 : 0≤U) (hB0 : 0≤B)
    (hU : U≤P^u) (hB : B≤P^u) (hN : nullOriginalNormalBudget k≤P^nPow)
    (q : Plane) (hq : q∈Q.certificate.prepared.goodParam)
    (hΓ : ContDiffAt ℝ ∞ (corridorMid Q.l Q.r) q.1)
    (g : Fin 6 → ℝ) (hy : g 4=q.2+corridorMid Q.l Q.r q.1) (hz : g 5=q.1)
    (hx : g 2=c (point (corridorMid Q.l Q.r) q)) (hd : g 3=d (point (corridorMid Q.l Q.r) q)) :
    let E₀ := e+max ratePow comparePow+4
    let E₁ := e+e*(2*k)+(u+max nPow (ratePow+2))
    PreparedWideWidths (originalUpperCoefficientPullback F g) (widePreparedGraph g c)
      (centeredSeed (corridorMid Q.l Q.r) g) Q.w (Q.b-Q.a) (P^E₀) (P^E₁*Q.w) (P^E₁) := by
  have hS : 0<Q.w*(Q.b-Q.a) := mul_pos (zero_lt_one.trans_le hw) (zero_lt_one.trans_le hH)
  have hC : 0<Q.cR := by
    apply pos_of_mul_pos_left _ (le_of_lt hS)
    nlinarith only [Q.certificate.original.area_lower_pos]
  have hArea := Q.certificate.original.area_comparison.1
  rw [measureReal_def,Q.certificate.original.area,ENNReal.toReal_ofReal (by positivity)] at hArea
  have hh : (P^e)⁻¹≤2*Q.cR := by
    apply le_of_mul_le_mul_right _ hS
    convert hArea using 1
    ring
  have hEp : 0<P^e := pow_pos (by linarith) _
  have hWidth : Q.w≤P^e*Q.certificate.prepared.transverse := by
    rw [Q.transverse_eq]
    have h := mul_le_mul_of_nonneg_left hh hEp.le
    rw [mul_inv_cancel₀ hEp.ne'] at h
    have h' := mul_le_mul_of_nonneg_right h (zero_le_one.trans hw)
    nlinarith only [h']
  exact prepared_wide_widths_from_moderate_certificate F _ Q.certificate hP hw hH hWide hE hc hU0 hB0
    hU hB hN Q.longitudinal_eq hWidth q hq hΓ g hy hz hx hd

/-- Recover the original local analyticity on a full-area subset using
the actual fixed-format side graphs, without a separate regularity premise. -/
theorem wide_moderate_good_regularization
    (hCell : PublishedFiniteConnectedCover) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) {σ : Type} [Finite σ]
    {L R : SideGraph σ}
    (hL : (univ : Set ℝ).Definable Language.ring L) (hR : (univ : Set ℝ).Definable Language.ring R)
    {P τ a b w h cP T W : ℝ} {scalePow ratePow widthPow : ℕ} {l r : ℝ → ℝ}
    {core E : Set Plane} {d : Plane → ℝ}
    (X : CellData P τ a b w h cP T scalePow ratePow widthPow l r core E d)
    (p : σ → ℝ) (hl : SideReadout L p l a b) (hr : SideReadout R p r a b)
    {G : Set Plane} (hG : MeasurableSet G) (hSub : G⊆ribbonParams a b W)
    (hPhys : MeasurableSet (point (corridorMid l r) '' G)) :
    ∃ G' : Set Plane, MeasurableSet G' ∧ G'⊆G ∧
      MeasurableSet (point (corridorMid l r) '' G') ∧
      volume (point (corridorMid l r) '' G')=volume (point (corridorMid l r) '' G) ∧
      ∀ q∈G', ContDiffAt ℝ ∞ (corridorMid l r) q.1 := by
  obtain ⟨K,hK⟩ := capped_cell_subdivision hCell hHardt hQE hNash hPiece L R hL hR
  have hab : a<b := by linarith [X.unit_scales.2.1]
  obtain ⟨C⟩ := hK p hab X.left_cont X.right_cont X.sides_bounded X.halfwidth hl hr
  exact wide_moderate_good_analytic_subset C hG hSub hPhys

end PaperI.WideRibbon
