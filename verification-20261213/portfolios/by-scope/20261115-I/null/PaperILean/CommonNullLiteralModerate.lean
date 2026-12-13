import PaperILean.CommonNullActualScaleReadout
import PaperILean.CommonNullModerate

/-! Exact source choice of the moderate aspect for the merged low band.
The same jointly Borel scalar is used in the tag and in the ribbon. -/

namespace PaperI.CommonNullAssignment

open Set FirstOrder MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

private abbrev RD {σ : Type} (G : Set (σ → ℝ)) := (univ : Set ℝ).Definable Language.ring G

def literalModerateH (c CP w τ T : ℝ) (index : WidthResidualIndex) : ℝ :=
  match index with
  | .large _ .low => residualLow c w T
  | _ => residualHigh CP w τ / 2

theorem actual_band_borel_literal_scales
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
          (literalModerateH c CP W.w₀ τ T W.index) narrowW (cap p)) ∧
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
  let loResidual (p : α → ℝ) := residualLow c (w p) T
  let hiResidual (p : α → ℝ) := residualHigh CP (w p) τ/2
  let middle (p : α → ℝ) := f (p,(a p+b p)/2)
  let h (p : α → ℝ) := if |middle p|≤loResidual p then loResidual p else hiResidual p
  let scale (p : α → ℝ) := certifiedScaleTag (route p) (H p) (w p) m (ell p) (h p) narrowW (cap p)
  have ha : Measurable a := hLo.min hHi
  have hb : Measurable b := hLo.max hHi
  have he : Measurable ell := flux_borel a b ha hb (fun p z => f (p,z)) hf
    (fun _ => (min_le_left _ _).trans (le_max_left _ _))
  have hLoResidual : Measurable loResidual := (measurable_const.mul hw).div_const _
  have hHiResidual : Measurable hiResidual :=
    (measurable_const.max ((measurable_const.mul hw).div_const _)).div_const _
  have hMiddle : Measurable middle := hf.comp (measurable_id.prodMk ((ha.add hb).div_const 2))
  have hh : Measurable h := hLoResidual.ite
    (measurableSet_le (continuous_abs.measurable.comp hMiddle) hLoResidual) hHiResidual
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
    have hbase : certifiedScaleTag (route p) (H p) (w p) m (ell p) (h p) narrowW (cap p) =
        certifiedScaleTag (corridorRoute τ (W.b-W.a) W.index) (W.b-W.a) W.w₀ m
          (flux (corridorResidual (d p) W.left W.right) W.a W.b) (h p) narrowW (cap p) := by
      rw [hroute,hw',e]
      simp only [H,ha',hb']
    refine ⟨hroute,hbase.trans ?_⟩
    have hz : (W.a+W.b)/2∈Ioo W.a W.b :=
      ⟨by linarith [W.geometry.hab],by linarith [W.geometry.hab]⟩
    have hm : middle p = corridorResidual (d p) W.left W.right ((W.a+W.b)/2) := by
      simp only [middle,ha',hb',hf' _ hz]
    have ht := W.exact_band _ hz
    generalize hidx : W.index = idx
    rw [hidx] at ht
    cases idx with
    | small r =>
      cases r <;> by_cases hshort : W.b-W.a < τ <;>
        simp [corridorRoute,hshort,certifiedScaleTag]
    | large n r =>
      have hw₀ : W.w₀ = ws*2^n := by rw [W.width_scale,hidx]
      cases r with
      | low =>
        have hp : |middle p|≤loResidual p := by
          rw [hm]
          simpa only [loResidual,hw',hw₀] using ht.2.2
        simp only [h,if_pos hp,literalModerateH,loResidual,hw']
      | medium p' j =>
        have hp : ¬ |middle p|≤loResidual p := by
          rw [hm]
          exact not_le_of_gt (by simpa only [loResidual,hw',hw₀] using ht.2.2.1)
        simp only [h,if_neg hp,literalModerateH,hiResidual,hw']
      | high p' =>
        by_cases hshort : W.b-W.a < τ <;> simp [corridorRoute,hshort,certifiedScaleTag]
  · intro p x y Γ k hxy hG hΓ hk
    obtain ⟨hroute,hw',hf'⟩ := hArc p x y Γ k hxy hG hΓ hk
    obtain ⟨ha',hb'⟩ := endpoints p hxy (hG ▸ graph_arc_heights)
    have e : ell p = flux (transverseResidual Γ (d p)) x y := by
      dsimp only [ell]
      rw [ha',hb']
      exact exact_signed_flux_of_borel_residual hxy.le (fun _ hz => hf' _ hz)
    refine ⟨hroute,?_⟩
    simp only [scale,hroute,H,ha',hb',hw',e]
    cases k <;> by_cases hshort : y-x < τ <;> simp [corridorRoute,hshort,certifiedScaleTag]
  · intro p hne hτ
    have hr' := hShort p hne hτ
    exact ⟨hr',by simp [scale,hr',certifiedScaleTag]⟩

theorem moderate_data_of_literal_band {C E A : Set Plane} {d : Plane → ℝ}
    {P τ ws c CP T cR : ℝ} {scalePow ratePow widthPow n : ℕ} {idx : ResidualIndex}
    (W : ActualBandedCorridor C E d ws c CP τ T (P^ratePow))
    (hidx : W.index = .large n idx) (hn : ∀ p, idx ≠ .high p)
    (hP : 2≤P) (hτ : 1≤τ) (hH : τ≤W.b-W.a) (hws : 0<ws)
    (hc : 0<c) (hc₁ : c≤1/4)
    (hScale : P^scalePow≤τ) (hWscale : τ/ws ≤ P^scalePow) (hCP : CP/2≤P^scalePow)
    (hcR : 0<cR) (hcR₁ : cR≤1/4) (hcRInv : cR⁻¹≤P^widthPow)
    (hCore : C ⊆ A) (hBuf : ∀ p∈closure A, HasACBuffer E d p 1)
    (hBound : ∀ p∈A, |p.1|+|p.2|+|d p|≤T)
    (hDiff : ∀ p∈C, DifferentiableAt ℝ d p)
    (hUR : ∀ p∈C, |uRate d p|≤P^ratePow) (hVR : ∀ p∈C, |vRate d p|≤P^ratePow) :
    CellData P τ W.a W.b W.w₀ (literalModerateH c CP W.w₀ τ T W.index) cR T scalePow ratePow widthPow W.left W.right A E d := by
  have hτ₀ : 0 < τ := by linarith
  have hPow : 1≤P^scalePow := one_le_pow₀ (by linarith)
  have hPos : 0<P^scalePow := by linarith
  have hGeo := W.geometry
  have hEq : W.w₀ = ws*2^n := by rw [W.width_scale,hidx]
  have hWidth (z : ℝ) (hz : z∈Ioo W.a W.b) :
      ws≤W.w₀ ∧ W.w₀≤corridorWidth W.left W.right z ∧ corridorWidth W.left W.right z≤2*W.w₀ := by
    have hB := W.exact_band z hz
    rw [hidx] at hB
    have hh := widthResidual_band_endpoints hws.le hB
    rw [hEq]
    exact hh
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hGeo.hab
  have hwsW : ws≤W.w₀ := (hWidth x hx).1
  have hwT : W.w₀ ≤ T := by
    apply (hWidth x hx).2.1.trans
    obtain ⟨hl,hr⟩ := hGeo.sides_bound x (Ioo_subset_Icc_self hx)
    unfold corridorWidth
    linarith only [(abs_le.mp hl).1,(abs_le.mp hr).2]
  have hres (z : ℝ) (hz : z∈Ioo W.a W.b) :
      largeResidual (residualLow c W.w₀ T) (residualHigh CP W.w₀ τ)
        (corridorResidual d W.left W.right z) idx := by
    have hh := W.exact_band z hz
    rw [hidx] at hh
    rw [hEq]
    exact hh.2.2
  have ⟨_,hResidue,hα⟩ := large_nonhigh_residual hτ₀ hws hwsW hc.le hc₁ hGeo.hT hwT idx hn hres
  have hRupper : residualHigh CP W.w₀ τ / 2 ≤ P^scalePow*W.w₀/τ :=
    hResidue.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (max_le hWscale hCP) hGeo.hw₀) hτ₀.le)
  have hChoice : literalModerateH c CP W.w₀ τ T W.index ≤ P^scalePow*W.w₀/τ := by
    rw [hidx]
    cases idx with
    | low =>
      change residualLow c W.w₀ T ≤ P^scalePow*W.w₀/τ
      have hlo : residualLow c W.w₀ T ≤ c := by
        exact (div_le_iff₀ (by linarith : 0<T)).mpr
          (mul_le_mul_of_nonneg_left hwT hc.le)
      have hhi : 1 ≤ residualHigh CP W.w₀ τ/2 := by
        exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
          (by simpa only [residualHigh,one_mul] using (le_max_left (2:ℝ) (CP*W.w₀/τ)))
      exact (hlo.trans (by linarith : c≤1)).trans (hhi.trans hRupper)
    | medium => exact hRupper
    | high s => exact (hn s rfl).elim
  have hChoiceResidual (z : ℝ) (hz : z∈Ioo W.a W.b) :
      |corridorResidual d W.left W.right z| ≤ 2*literalModerateH c CP W.w₀ τ T W.index := by
    rw [hidx]
    cases idx with
    | low =>
      have hr : |corridorResidual d W.left W.right z| ≤ residualLow c W.w₀ T := hres z hz
      have hp : 0≤residualLow c W.w₀ T :=
        div_nonneg (mul_nonneg hc.le hGeo.hw₀) (by linarith [hGeo.hT])
      change _ ≤ 2*residualLow c W.w₀ T
      linarith
    | medium =>
      simpa only [literalModerateH,mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] using hα z hz
    | high s => exact (hn s rfl).elim
  have hLoW : τ/P^scalePow ≤ W.w₀ := by
    have h := (div_le_iff₀ hws).mp hWscale
    exact (div_le_iff₀ hPos).mpr (h.trans ((mul_le_mul_of_nonneg_left hwsW hPos.le).trans_eq (mul_comm ..)))
  have hLoH : τ/P^scalePow ≤ W.b-W.a := (div_le_self (show 0≤τ by linarith) hPow).trans hH
  have hAC : graphCorridor W.a W.b W.left W.right ⊆ A := W.represented ▸ hCore
  refine ⟨hP,hScale,hLoW,hLoH,hChoice,hcR,hcR₁,hcRInv,hGeo.hT,hAC,hBuf,
    hGeo.left_cont.mono Ioo_subset_Icc_self,hGeo.right_cont.mono Ioo_subset_Icc_self,
    fun z hz => (hWidth z hz).2,fun p hp => hBound p (hAC hp),hGeo.field_cont,
    ?_,?_,?_,?_,hChoiceResidual⟩
  · exact W.represented ▸ hDiff
  · exact W.represented ▸ hUR
  · exact W.represented ▸ hVR
  · intro z hz
    exact (((hGeo.left_deriv z hz).add (hGeo.right_deriv z hz)).div_const 2).differentiableAt

end

end PaperI.CommonNullAssignment
