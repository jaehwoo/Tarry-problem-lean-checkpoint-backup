import PaperILean.CommonNullCanonicalBandReadout
import PaperILean.CommonNullBorelRoutes

/-! Jointly measurable route and band scale read from the actual midpoint. -/

noncomputable section

namespace PaperI.CommonNullAssignment
open Set MeasureTheory FirstOrder
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private abbrev RD {α : Type} (G : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring G

local instance : MeasurableSpace CertificateRoute := ⊤
local instance : MeasurableSingletonClass CertificateRoute := ⟨fun _ => trivial⟩

private def routeWidth (ws w : ℝ) : ℝ :=
  if w ≤ ws then ws else ws * lowerDyadicScale (w/ws)

private def routeOf (ws CP τ H w f : ℝ) : CertificateRoute :=
  if H < τ then .cap else
    if w ≤ ws then (if |f| ≤ 1 then .verticalRibbon else .transverseCollar)
    else if residualHigh CP (routeWidth ws w) τ ≤ |f| then .transverseCollar else .moderateRibbon

private def scaleOf (ws : ℝ) (i : WidthResidualIndex) : ℝ :=
  match i with
  | .small _ => ws
  | .large n _ => ws*2^n

private theorem routeWidth_from_actual {ws c CP τ T w f : ℝ} (hws : 0 < ws) {i : WidthResidualIndex}
    (h : widthResidual ws c CP τ T w f i) :
    routeWidth ws w = scaleOf ws i := by
  cases i with
  | small => simp only [scaleOf,routeWidth, if_pos h.1]
  | large n j =>
    have hd₁ := (le_div_iff₀ hws).mpr (by simpa [mul_comm] using h.2.1.1)
    have hd₂ := (div_lt_iff₀ hws).mpr (by simpa [mul_comm] using h.2.1.2)
    have hd : dyadicWindow 1 (w/ws) n :=
      ⟨by simpa [one_mul] using hd₁,by simpa [one_mul] using hd₂⟩
    rw [routeWidth,if_neg (not_le_of_gt h.1), lowerDyadicScale_of_window hd]
    rfl

private theorem routeOf_from_actual {ws c CP τ T w f H : ℝ}
    (hws : 0 < ws) (hc : 0 < c) (hc' : c ≤ 1/4) (hT : 2 ≤ T) (hw : w ≤ T)
    {i : WidthResidualIndex} (hi : widthResidual ws c CP τ T w f i) :
    routeOf ws CP τ H w f = corridorRoute τ H i := by
  have hW := routeWidth_from_actual hws hi
  by_cases h : H < τ
  · cases i with
    | small j => cases j <;> simp [routeOf,corridorRoute,h]
    | large n j => cases j <;> simp [routeOf,corridorRoute,h]
  rw [routeOf, if_neg h]
  cases i with
  | small j =>
    rw [if_pos hi.1]
    cases j with
    | low =>
      have h₀ : |f| ≤ 1 := hi.2
      simp [h₀,corridorRoute,h]
    | medium s j => exact False.elim hi.2
    | high s =>
      have h₀ : 1 < |f| := hi.2.1
      simp [not_le_of_gt h₀,corridorRoute,h]
  | large n j =>
    rw [if_neg (not_le_of_gt hi.1), hW]
    simp only [scaleOf]
    have hlo : residualLow c (ws*2^n) T ≤ c := by
      apply (div_le_iff₀ (by linarith : 0 < T)).mpr
      exact mul_le_mul_of_nonneg_left (hi.2.1.1.trans hw) hc.le
    have hsep : residualLow c (ws*2^n) T < residualHigh CP (ws*2^n) τ :=
      (hlo.trans hc').trans_lt ((show (1:ℝ)/4 < 2 by norm_num).trans_le (le_max_left _ _))
    cases j with
    | low =>
      have h₀ := not_le_of_gt ((show |f| ≤ residualLow c (ws*2^n) T from hi.2.2).trans_lt hsep)
      simp [h₀,corridorRoute,h]
    | medium s j =>
      have h₀ : |f| < residualHigh CP (ws*2^n) τ := hi.2.2.2.1
      simp [not_le_of_gt h₀,corridorRoute,h]
    | high s =>
      have h₀ : residualHigh CP (ws*2^n) τ ≤ |f| := hi.2.2.1
      simp [h₀,corridorRoute,h]

theorem canonical_actual_band_route
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    {α : Type} [Fintype α] {G : SideGraph α} (hG : RD G) {d : (α → ℝ) → Plane → ℝ}
    (hd : RD (fieldGraph d)) (E : (α → ℝ) → Set Plane)
    {ws c CP τ T U : ℝ} (hws : 0 < ws) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hT : 2 ≤ T)
    (hBound : ∀ p,∀ q ∈ planeFiber G p, |q.2| ≤ T) :
    ∃ route : (α → ℝ) → CertificateRoute, ∃ width : (α → ℝ) → ℝ,
      ∃ f : (α → ℝ) × ℝ → ℝ,
        (∀ r, MeasurableSet {p | route p = r}) ∧ Measurable width ∧ Measurable f ∧
        (∀ p (W : ActualBandedCorridor (planeFiber G p) (E p) (d p) ws c CP τ T U),
          route p = corridorRoute τ (W.b-W.a) W.index ∧ width p = W.w₀ ∧
          ∀ z ∈ Ioo W.a W.b, f (p,z) = corridorResidual (d p) W.left W.right z) ∧
        (∀ p a b (Γ : ℝ → ℝ) (k : ResidualIndex), a < b → planeFiber G p = graphArc a b Γ →
          DifferentiableOn ℝ Γ (Ioo a b) →
          (∀ z ∈ Ioo a b, smallResidual (transverseResidual Γ (d p) z) k) →
          route p = corridorRoute τ (b-a) (.small k) ∧ width p = 0 ∧
          ∀ z ∈ Ioo a b, f (p,z) = transverseResidual Γ (d p) z) ∧
        (∀ p, (ShortProjectionCaps.heights (planeFiber G p)).Nonempty →
          ShortProjectionCaps.heightSpan (planeFiber G p) < τ → route p = .cap) := by
  obtain ⟨w,f,hw,hf,hcorr,harc⟩ := canonical_actual_band_width_residual hQE hHardt hG hd
  obtain ⟨lo,hi,hLo,hHi,hHeights⟩ := measurable_height_pair_for_actual_cell hQE hHardt hG
    (fun p => ⟨T, hBound p⟩)
  let mid (p : α → ℝ) := (lo p+hi p)/2
  let u (p : α → ℝ) := w (p,mid p)
  let v (p : α → ℝ) := f (p,mid p)
  let h (p : α → ℝ) := hi p-lo p
  let K (p : α → ℝ) := routeWidth ws (u p)
  let width (p : α → ℝ) := if u p ≤ 0 then 0 else K p
  let route (p : α → ℝ) := routeOf ws CP τ (h p) (u p) (v p)
  have hpair : Measurable (fun p : α → ℝ => (p,mid p)) :=
    measurable_id.prodMk ((hLo.add hHi).div_const 2)
  have hu : Measurable u := hw.comp hpair
  have hv : Measurable v := hf.comp hpair
  have hh : Measurable h := hHi.sub hLo
  have hK : Measurable K := measurable_const.ite (measurableSet_le hu measurable_const)
    (measurable_const.mul (lowerDyadicScale_measurable.comp (hu.div_const ws)))
  have hw' : Measurable width := measurable_const.ite (measurableSet_le hu measurable_const) hK
  have hroute : Measurable route := by
    change Measurable (fun p => routeOf ws CP τ (h p) (u p) (v p))
    unfold routeOf
    have hhi : Measurable (fun p => residualHigh CP (K p) τ) :=
      measurable_const.max ((measurable_const.mul hK).div_const _)
    have hvAbs : Measurable (fun p => |v p|) := continuous_abs.measurable.comp hv
    exact measurable_const.ite (measurableSet_lt hh measurable_const)
      ((measurable_const.ite (measurableSet_le hvAbs measurable_const) measurable_const).ite
        (measurableSet_le hu measurable_const)
        (measurable_const.ite (measurableSet_le hhi hvAbs) measurable_const))
  have mid_heights (p : α → ℝ) (a b : ℝ) (hab : a < b)
      (he : ShortProjectionCaps.heights (planeFiber G p) = Ioo a b) :
      mid p ∈ Ioo a b ∧ h p = b-a := by
    have hp : (ShortProjectionCaps.heights (planeFiber G p)).Nonempty := he ▸ nonempty_Ioo.mpr hab
    obtain ⟨hx,hy⟩ := hHeights p hp
    change lo p = sInf (ShortProjectionCaps.heights (planeFiber G p)) at hx
    change hi p = sSup (ShortProjectionCaps.heights (planeFiber G p)) at hy
    rw [he, csInf_Ioo hab] at hx
    rw [he, csSup_Ioo hab] at hy
    dsimp [mid,h]
    rw [hx,hy]
    exact ⟨⟨by linarith,by linarith⟩,rfl⟩
  refine ⟨route,width,f,fun r => (measurableSet_singleton r).preimage hroute,hw',hf,?_,?_,?_⟩
  · intro p W
    have hL : DifferentiableOn ℝ W.left (Ioo W.a W.b) := fun z hz =>
      (W.geometry.left_deriv z hz).differentiableAt.differentiableWithinAt
    have hR : DifferentiableOn ℝ W.right (Ioo W.a W.b) := fun z hz =>
      (W.geometry.right_deriv z hz).differentiableAt.differentiableWithinAt
    have hheight : ShortProjectionCaps.heights (planeFiber G p) = Ioo W.a W.b := by
      exact (congrArg ShortProjectionCaps.heights W.represented).trans
        (graph_corridor_heights W.geometry.sides_lt)
    obtain ⟨hz,hH⟩ := mid_heights p W.a W.b W.geometry.hab hheight
    obtain ⟨hmW,hmF⟩ := hcorr p _ _ _ _ W.represented W.geometry.sides_lt hL hR _ hz
    change u p = corridorWidth W.left W.right (mid p) at hmW
    change v p = corridorResidual (d p) W.left W.right (mid p) at hmF
    have hwpos : 0 < corridorWidth W.left W.right (mid p) := by
      unfold corridorWidth
      linarith [W.geometry.sides_lt _ hz]
    have hwT : corridorWidth W.left W.right (mid p) ≤ T := by
      obtain ⟨hl,hr⟩ := W.geometry.sides_bound _ (Ioo_subset_Icc_self hz)
      unfold corridorWidth
      linarith [(abs_le.mp hl).1,(abs_le.mp hr).2]
    have hband := W.exact_band _ hz
    refine ⟨?_,?_,fun z hz => (hcorr p _ _ _ _ W.represented W.geometry.sides_lt hL hR z hz).2⟩
    · dsimp only [route]
      rw [hH,hmW,hmF]
      exact routeOf_from_actual hws hc hc' hT hwT hband
    · dsimp only [width,K]
      rw [hmW,if_neg (not_le_of_gt hwpos),routeWidth_from_actual hws hband]
      exact W.width_scale.symm
  · intro p a b Γ k hab hG hΓ hB
    obtain ⟨hz,hH⟩ := mid_heights p a b hab (hG ▸ graph_arc_heights)
    obtain ⟨hmW,hmF⟩ := harc p a b Γ hG hΓ _ hz
    change u p = 0 at hmW
    change v p = transverseResidual Γ (d p) (mid p) at hmF
    refine ⟨?_,by simp [width,hmW],fun z hz => (harc p a b Γ hG hΓ z hz).2⟩
    dsimp only [route]
    rw [hH,hmW,hmF]
    exact routeOf_from_actual hws hc hc' hT (by linarith) ⟨hws.le,hB _ hz⟩
  · intro p hne hshort
    obtain ⟨hx,hy⟩ := hHeights p hne
    have hsmall : h p < τ := by simpa [h,hx,hy,ShortProjectionCaps.heightSpan] using hshort
    simp [route,routeOf,hsmall]

end PaperI.CommonNullAssignment
