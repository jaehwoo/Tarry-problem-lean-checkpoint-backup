import PaperILean.OriginalFullParentCoreBuffer

/-! First exit on the lifted root sheet. The path may hit a weak outer
boundary and remain there, so the exit is its infimum. A different regular
root above the same planar coordinates is not in the local sheet. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
open PaperI.BoundedCharacteristic

def tangentPoint (g : Fin 6 → ℝ) : Plane := (g 4,g 5)

def liftedCoframeSpeed (v : ℝ → (Fin 6 → ℝ)) (t : ℝ) : ℝ :=
  |(deriv (tangentPoint ∘ v) t).1-v t 3*(deriv (tangentPoint ∘ v) t).2|+
    |(deriv (tangentPoint ∘ v) t).2|

def liftedCoframeLength (v : ℝ → (Fin 6 → ℝ)) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0:ℝ) u, ENNReal.ofReal (liftedCoframeSpeed v t)

def liftedExitTime (E : Set (Fin 6 → ℝ)) (T : ℝ) (v : ℝ → (Fin 6 → ℝ)) : ℝ :=
  sInf (Icc (0:ℝ) T ∩ v ⁻¹' Eᶜ)

def HasLiftedACBuffer (S E : Set (Fin 6 → ℝ)) (p : Fin 6 → ℝ) (M : ℝ) : Prop :=
  ∀ T (v : ℝ → (Fin 6 → ℝ)), 0 ≤ T → v 0 = p → ContinuousOn v (Icc 0 T) →
    ACPath (tangentPoint ∘ v) T → (∀ t ∈ Icc 0 T, v t ∈ S) → v T ∉ E →
    ENNReal.ofReal M ≤ liftedCoframeLength v (liftedExitTime E T v)

theorem lift_agrees_on_interval {S : Set (Fin 6 → ℝ)} {D : Set Plane}
    {c : Plane → (Fin 6 → ℝ)} {v : ℝ → (Fin 6 → ℝ)} {T : ℝ}
    (hT : 0 ≤ T) (hV : ContinuousOn v (Icc 0 T))
    (hD : MapsTo (tangentPoint ∘ v) (Icc 0 T) D) (hC : ContinuousOn c D)
    (ha : ∀ t ∈ Icc 0 T, v t ∈ S)
    (hLoc : ∀ q ∈ D, ∀ᶠ g in 𝓝 (c q), g ∈ S → tangentPoint g ∈ D → g = c (tangentPoint g))
    (h0 : v 0 = c (tangentPoint (v 0))) :
    ∀ t ∈ Icc 0 T, v t = c (tangentPoint (v t)) := by
  let U := Icc (0:ℝ) T
  have hProj : Continuous tangentPoint := (continuous_apply 4).prodMk (continuous_apply 5)
  have hc' : ContinuousOn (c ∘ tangentPoint ∘ v) U := hC.comp (hProj.comp_continuousOn hV) hD
  let C : Set U := {t | v (t : ℝ) = c (tangentPoint (v t))}
  have hClosed : IsClosed C := isClosed_eq (continuousOn_iff_continuous_restrict.mp hV)
    (continuousOn_iff_continuous_restrict.mp hc')
  have hOpen : IsOpen C := isOpen_iff_mem_nhds.mpr fun t ht => by
    change v (t : ℝ) = c (tangentPoint (v t)) at ht
    have hlocal := hLoc (tangentPoint (v t)) (hD t.property)
    rw [← ht] at hlocal
    have htend : Tendsto (fun x : U => v x) (𝓝 t) (𝓝 (v t)) :=
      (continuousOn_iff_continuous_restrict.mp hV).continuousAt
    filter_upwards [htend.eventually hlocal] with s hs
    exact hs (ha _ s.property) (hD s.property)
  haveI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Icc : IsPreconnected U)
  have hnon : C.Nonempty := ⟨⟨0,⟨le_rfl,hT⟩⟩,h0⟩
  have he := (show IsClopen C from ⟨hClosed,hOpen⟩).eq_univ hnon
  intro t ht
  have hm : (⟨t,ht⟩ : U) ∈ C := he ▸ mem_univ _
  exact hm

theorem lifted_model_chart_buffer {S E : Set (Fin 6 → ℝ)} {p : Fin 6 → ℝ}
    (γ R M a : ℝ) (hM : 0 ≤ M) (η : Plane → ℝ) (he : ∀ q ∈ ball (0 : Plane) R, |η q| ≤ 1)
    (p₀ : Plane) (c : Plane → (Fin 6 → ℝ))
    (hC : ContinuousOn c ((modelCenterChart a p₀) ⁻¹' modelCarrier γ R))
    (hE : MapsTo c ((modelCenterChart a p₀) ⁻¹' modelCarrier γ R) E)
    (hLoc : ∀ q ∈ (modelCenterChart a p₀) ⁻¹' modelCarrier γ R, ∀ᶠ g in 𝓝 (c q),
      g ∈ S → tangentPoint g ∈ (modelCenterChart a p₀) ⁻¹' modelCarrier γ R → g = c (tangentPoint g))
    (hd : ∀ q ∈ (modelCenterChart a p₀) ⁻¹' modelCarrier γ R,
      c q 3 = a+actualSlope γ η (modelCenterChart a p₀ q))
    (hp' : p = c (tangentPoint p))
    (hq : ‖originalNullCartesianParameters γ (modelCenterChart a p₀ (tangentPoint p))‖+M ≤ R) :
    HasLiftedACBuffer S E p M := by
  intro T v hT hzero hV hAC hS hOut
  let D := (modelCenterChart a p₀) ⁻¹' modelCarrier γ R
  let w := tangentPoint ∘ v
  let d := fun q => a+actualSlope γ η (modelCenterChart a p₀ q)
  have hOpen : IsOpen D := (modelCarrier_isOpen γ R).preimage
    (continuous_iff_continuousAt.mpr fun z => (modelCenterChart_hasFDerivAt a p₀ z).continuousAt)
  have hbuf : HasACBuffer D d (tangentPoint p) M :=
    original_model_chart_has_local_buffer γ R M a hM η he d p₀ (fun _ _ => rfl) (tangentPoint p) hq
  have hMeet {s : ℝ} (hs : s ∈ Icc 0 T) (hStay : ∀ t ∈ Icc (0:ℝ) s, w t ∈ D) :
      ∀ t ∈ Icc (0:ℝ) s, v t = c (w t) := by
    have hSub : Icc (0:ℝ) s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    exact lift_agrees_on_interval hs.1 (hV.mono hSub) hStay hC (fun u hu => hS u (hSub hu)) hLoc
      (by simpa only [hzero] using hp')
  have hBefore {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) (hx : v s ∉ E) :
      ∃ u ∈ Icc (0:ℝ) s, w u ∉ D := by
    by_contra hn
    have hAll : ∀ u ∈ Icc (0:ℝ) s, w u ∈ D := by
      intro u hu
      by_contra h
      exact hn ⟨u,hu,h⟩
    have hs' : s ∈ Icc (0:ℝ) s := ⟨hs.1,le_rfl⟩
    exact hx ((hMeet hs hAll s hs').symm ▸ hE (hAll s hs'))
  obtain ⟨t,ht,hout⟩ := hBefore ⟨hT,le_rfl⟩ hOut
  let Q := Icc (0:ℝ) T ∩ w ⁻¹' Dᶜ
  have hClosed : IsClosed Q := (acPath_continuousOn_original hT hAC).preimage_isClosed_of_isClosed
    isClosed_Icc hOpen.isClosed_compl
  obtain ⟨s,hs⟩ := (isCompact_Icc.of_isClosed_subset hClosed inter_subset_left).exists_isLeast
    (show Q.Nonempty from ⟨t,ht,hout⟩)
  have hsI : s ∈ Icc (0:ℝ) T := hs.1.1
  have hpre (u : ℝ) (hu : u ∈ Ico (0:ℝ) s) : w u ∈ D := by
    by_contra hn
    exact (not_le_of_gt hu.2) (hs.2 ⟨⟨hu.1,hu.2.le.trans hsI.2⟩,hn⟩)
  have htime : s ≤ liftedExitTime E T v := by
    unfold liftedExitTime
    apply le_csInf (show (Icc (0:ℝ) T ∩ v ⁻¹' Eᶜ).Nonempty from ⟨T,⟨⟨hT,le_rfl⟩,hOut⟩⟩)
    intro u hu
    obtain ⟨y,hy,hny⟩ := hBefore hu.1 hu.2
    exact (hs.2 ⟨⟨hy.1,hy.2.trans hu.1.2⟩,hny⟩).trans hy.2
  have hfirst := hbuf s w ⟨hsI.1,by simp [w,hzero],acPath_restrict_original hsI.1 hsI.2 hAC,hpre,hs.1.2⟩
  have hlen : acLength d w s = liftedCoframeLength v s := by
    unfold acLength liftedCoframeLength
    apply lintegral_congr_ae
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have huI : u ∈ Icc (0:ℝ) T := ⟨hu.1.le,hu.2.le.trans hsI.2⟩
    have hStay (t : ℝ) (ht : t ∈ Icc (0:ℝ) u) : w t ∈ D := hpre t ⟨ht.1,ht.2.trans_lt hu.2⟩
    have heq := hMeet huI hStay u ⟨hu.1.le,le_rfl⟩
    have hslope : v u 3 = d (w u) := by rw [heq,hd _ (hStay u ⟨hu.1.le,le_rfl⟩)]
    unfold coframeSpeed liftedCoframeSpeed
    simp only [w,hslope]
  exact (hfirst.trans_eq hlen).trans (lintegral_mono_set (Ioc_subset_Ioc_right htime))

theorem lifted_closure_buffer_from_open_witnesses {A S E : Set (Fin 6 → ℝ)} {M : ℝ}
    (hUniform : ∃ ρ > 0, ∀ g ∈ A, ∀ p ∈ ball g ρ ∩ closure A, p ∈ E ∧ HasLiftedACBuffer S E p M) :
    ∀ p ∈ closure A, p ∈ E ∧ HasLiftedACBuffer S E p M := by
  obtain ⟨ρ,hρ,hρ'⟩ := hUniform
  intro p hp
  obtain ⟨g,hg,hnear⟩ := Metric.mem_closure_iff.mp hp ρ hρ
  exact hρ' g hg p ⟨by simpa [Metric.mem_ball,dist_comm] using hnear,hp⟩

end PaperI.FullParentCore
