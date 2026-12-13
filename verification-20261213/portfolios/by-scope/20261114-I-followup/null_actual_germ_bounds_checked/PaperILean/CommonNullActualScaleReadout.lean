import PaperILean.CommonNullScaleTags
import PaperILean.CommonNullPartition

/-! One jointly Borel scale readout on the actual coefficient fibers. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

theorem actual_band_borel_scales
    (hQE : PublishedRealSemialgebraicity) (hHardt : PublishedSemialgebraicHardtTriviality)
    {α : Type} [Fintype α] {G : SideGraph α} (hG : RD G) {d : (α → ℝ) → Plane → ℝ}
    (hd : RD (fieldGraph d)) (E : (α → ℝ) → Set Plane)
    {ws c CP τ T U : ℝ} (hws : 0 < ws) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hT : 2 ≤ T) (hBound : ∀ p,∀ q ∈ planeFiber G p, |q.2| ≤ T)
    (m narrowW : ℝ) (cap : (α → ℝ) → CapTuple) (hCap : Measurable cap) :
    ∃ route : (α → ℝ) → CertificateRoute, ∃ scale : (α → ℝ) → ℝ × ℝ,
      (∀ r, MeasurableSet {p | route p = r}) ∧ Measurable scale ∧
      (∀ p (W : ActualBandedCorridor (planeFiber G p) (E p) (d p) ws c CP τ T U),
        route p = corridorRoute τ (W.b-W.a) W.index ∧
        scale p = certifiedScaleTag (corridorRoute τ (W.b-W.a) W.index)
          (W.b-W.a) W.w₀ m (flux (corridorResidual (d p) W.left W.right) W.a W.b)
          (residualHigh CP W.w₀ τ/2) narrowW (cap p)) ∧
      (∀ p a b (Γ : ℝ → ℝ) (k : ResidualIndex), a < b → planeFiber G p = graphArc a b Γ →
        DifferentiableOn ℝ Γ (Ioo a b) →
        (∀ z ∈ Ioo a b, smallResidual (transverseResidual Γ (d p) z) k) →
        route p = corridorRoute τ (b-a) (.small k) ∧
        scale p = certifiedScaleTag (corridorRoute τ (b-a) (.small k)) (b-a) 0 m
          (flux (transverseResidual Γ (d p)) a b) (residualHigh CP 0 τ/2) narrowW (cap p)) ∧
      (∀ p, (ShortProjectionCaps.heights (planeFiber G p)).Nonempty →
        ShortProjectionCaps.heightSpan (planeFiber G p) < τ →
        route p = .cap ∧ scale p = (capTagLong (cap p),capTagWide (cap p))) := by
  obtain ⟨route,w,f,hr,hw,hf,hW,hArc,hShort⟩ :=
    canonical_actual_band_route hQE hHardt hG hd E (U:=U) hws hc hc' hT hBound
  obtain ⟨lo,hi,hLo,hHi,hBounds⟩ := measurable_height_pair_for_actual_cell hQE hHardt hG
    (fun p => ⟨T,hBound p⟩)
  let a (p : α → ℝ) := min (lo p) (hi p)
  let b (p : α → ℝ) := max (lo p) (hi p)
  let H (p : α → ℝ) := b p-a p
  let ell (p : α → ℝ) := flux (fun z => f (p,z)) (a p) (b p)
  let h (p : α → ℝ) := residualHigh CP (w p) τ/2
  let scale (p : α → ℝ) := certifiedScaleTag (route p) (H p) (w p) m (ell p) (h p) narrowW (cap p)
  have ha : Measurable a := hLo.min hHi
  have hb : Measurable b := hLo.max hHi
  have he : Measurable ell := flux_borel a b ha hb (fun p z => f (p,z)) hf
    (fun _ => (min_le_left _ _).trans (le_max_left _ _))
  have hh : Measurable h :=
    (measurable_const.max ((measurable_const.mul hw).div_const _)).div_const _
  have hscale : Measurable scale := certifiedScaleTag_borel route hr H w ell h (hb.sub ha) hw he hh m narrowW cap hCap
  have endpoints (p : α → ℝ) {x y : ℝ} (hxy : x < y)
      (hp : ShortProjectionCaps.heights (planeFiber G p) = Ioo x y) : a p = x ∧ b p = y := by
    have hne : (ShortProjectionCaps.heights (planeFiber G p)).Nonempty :=
      hp ▸ nonempty_Ioo.mpr hxy
    obtain ⟨h₀,h₁⟩ := hBounds p hne
    change lo p = sInf (ShortProjectionCaps.heights (planeFiber G p)) at h₀
    change hi p = sSup (ShortProjectionCaps.heights (planeFiber G p)) at h₁
    rw [hp,csInf_Ioo hxy] at h₀
    rw [hp,csSup_Ioo hxy] at h₁
    simp [a,b,h₀,h₁,min_eq_left hxy.le,max_eq_right hxy.le]
  refine ⟨route,scale,hr,hscale,?_,?_,?_⟩
  · intro p W
    obtain ⟨hroute,hw',hf'⟩ := hW p W
    have hp := (congrArg ShortProjectionCaps.heights W.represented).trans
      (graph_corridor_heights W.geometry.sides_lt)
    obtain ⟨ha',hb'⟩ := endpoints p W.geometry.hab hp
    have e : ell p = flux (corridorResidual (d p) W.left W.right) W.a W.b := by
      dsimp only [ell]
      rw [ha',hb']
      exact exact_signed_flux_of_borel_residual W.geometry.hab.le (fun _ hz => hf' _ hz)
    exact ⟨hroute,by simp only [scale,hroute,H,h,ha',hb',hw',e]⟩
  · intro p x y Γ k hxy hG hΓ hk
    obtain ⟨hroute,hw',hf'⟩ := hArc p x y Γ k hxy hG hΓ hk
    obtain ⟨ha',hb'⟩ := endpoints p hxy (hG ▸ graph_arc_heights)
    have e : ell p = flux (transverseResidual Γ (d p)) x y := by
      dsimp only [ell]
      rw [ha',hb']
      exact exact_signed_flux_of_borel_residual hxy.le (fun _ hz => hf' _ hz)
    exact ⟨hroute,by simp only [scale,hroute,H,h,ha',hb',hw',e]⟩
  · intro p hne hτ
    have hr' := hShort p hne hτ
    exact ⟨hr',by simp [scale,hr',certifiedScaleTag]⟩

theorem actual_cap_scale_tag (m : ℝ) (G : Set Plane) (F : Plane → ℝ → ℝ) :
    (capTagLong (ShortProjectionCaps.capTag m G F),
      capTagWide (ShortProjectionCaps.capTag m G F)) =
    (ShortProjectionCaps.capLength (ShortProjectionCaps.project G F '' G) m,
      ShortProjectionCaps.capWidth m) := rfl

end

end PaperI.CommonNullAssignment
