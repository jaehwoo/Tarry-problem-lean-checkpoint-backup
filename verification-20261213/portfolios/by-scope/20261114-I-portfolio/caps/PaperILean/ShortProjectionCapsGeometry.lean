import PaperILean.ParabolicCollarSource
import PaperILean.CorridorIntrinsicPaths

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace PaperI.ShortProjectionCaps

open BoundedCharacteristic CorridorBands

theorem interval_endpoints {S : Set ℝ} (hS : S.Nonempty)
    (hlo : BddBelow S) (hhi : BddAbove S) :
    sInf S ≤ sSup S ∧ S ⊆ Icc (sInf S) (sSup S) := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨(csInf_le hlo hx).trans (le_csSup hhi hx),
    fun _ hy => ⟨csInf_le hlo hy, le_csSup hhi hy⟩⟩

theorem midpoint_mem {S : Set ℝ} (hS : S.Nonempty) (hconn : OrdConnected S)
    (hlo : BddBelow S) (hhi : BddAbove S) :
    (sInf S + sSup S) / 2 ∈ S := by
  obtain ⟨hle, hsubset⟩ := interval_endpoints hS hlo hhi
  rcases lt_or_eq_of_le hle with hlt | heq
  · let c := (sInf S + sSup S) / 2
    obtain ⟨a, ha, hac⟩ := (csInf_lt_iff hlo hS).mp (show sInf S < c by dsimp [c]; linarith)
    obtain ⟨b, hb, hcb⟩ := (lt_csSup_iff hhi hS).mp (show c < sSup S by dsimp [c]; linarith)
    exact hconn.out ha hb ⟨hac.le, hcb.le⟩
  · obtain ⟨a, ha⟩ := hS
    have ha' := hsubset ha
    have he : (sInf S + sSup S) / 2 = a := by linarith [ha'.1, ha'.2]
    rwa [he]

theorem padded_interval {S : Set ℝ} (hS : S.Nonempty) (hconn : OrdConnected S)
    (hlo : BddBelow S) (hhi : BddAbove S) {m : ℝ} (hm : 0 < m) :
    let a := sInf S - m/2
    let b := sSup S + m/2
    let ell := sSup S - sInf S
    S ⊆ Ioo a b ∧ max m ell ≤ b-a ∧ b-a ≤ 2*max m ell ∧
      ∀ x ∈ Icc a b, ∃ y ∈ S, |x-y| < m := by
  dsimp only
  obtain ⟨hle, hsubset⟩ := interval_endpoints hS hlo hhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by linarith [(hsubset hx).1], by linarith [(hsubset hx).2]⟩
  · rw [max_le_iff]
    constructor <;> linarith
  · linarith [le_max_left m (sSup S - sInf S), le_max_right m (sSup S - sInf S)]
  · intro x hx
    by_cases hl : x ≤ sInf S
    · obtain ⟨y, hy, hy'⟩ := (csInf_lt_iff hlo hS).mp
        (show sInf S < x+m by linarith [hx.1])
      exact ⟨y, hy, abs_lt.mpr ⟨by linarith, by linarith [(hsubset hy).1]⟩⟩
    by_cases hr : sSup S ≤ x
    · obtain ⟨y, hy, hy'⟩ := (lt_csSup_iff hhi hS).mp
        (show x-m < sSup S by linarith [hx.2])
      exact ⟨y, hy, abs_lt.mpr ⟨by linarith [(hsubset hy).2], by linarith⟩⟩
    · obtain ⟨a, ha, ha'⟩ := (csInf_lt_iff hlo hS).mp (lt_of_not_ge hl)
      obtain ⟨b, hb, hb'⟩ := (lt_csSup_iff hhi hS).mp (lt_of_not_ge hr)
      exact ⟨x, hconn.out ha hb ⟨ha'.le, hb'.le⟩, by simpa using hm⟩

theorem reach_stays_in_box {D : Set Plane} {d : Plane → ℝ} {p q : Plane} {M : ℝ}
    (hD : IsOpen D) (hp : p ∈ D) (hb : HasACBuffer D d p M)
    (hreach : IntrinsicReach univ d p q M) : q ∈ D := by
  by_contra hq
  obtain ⟨T,hT,γ,hγ,hzero,hend,_,hlen⟩ := hreach
  let exits := Icc (0:ℝ) T ∩ γ ⁻¹' Dᶜ
  have hclosed : IsClosed exits := (acPath_continuousOn hT hγ).preimage_isClosed_of_isClosed
    isClosed_Icc hD.isClosed_compl
  obtain ⟨t, ht⟩ := (isCompact_Icc.of_isClosed_subset hclosed inter_subset_left).exists_isLeast
    ⟨T, ⟨⟨hT,le_rfl⟩,show γ T ∉ D by rwa [hend]⟩⟩
  have hin (s : ℝ) (hs : s ∈ Ico 0 t) : γ s ∈ D := by
    by_contra! hn
    exact (not_le_of_gt hs.2) (ht.2
      (show s ∈ exits from ⟨⟨hs.1,hs.2.le.trans ht.1.1.2⟩,hn⟩))
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.1.1.2
  have hγ' : ACPath γ t := by
    obtain ⟨g,hg,hg0,hh⟩ := hγ
    refine ⟨g,hg.mono_set ?_,hg0,fun a ha b hb hab => hh a (hsub ha) b (hsub hb) hab⟩
    simpa only [uIcc_of_le ht.1.1.1, uIcc_of_le hT] using hsub
  have hl := hb t γ ⟨ht.1.1.1,hzero,hγ',hin,ht.1.2⟩
  exact (not_lt_of_ge (hl.trans (lintegral_mono_set (Ioc_subset_Ioc_right ht.1.1.2)))) hlen

/-- The unused margin for every absolutely continuous exit decreases by
a strict reach radius after any admissible prefix. -/
theorem buffer_after_reach {D : Set Plane} {d : Plane → ℝ} {p q : Plane} {M r : ℝ}
    (hD : IsOpen D) (hp : p ∈ D) (hb : HasACBuffer D d p M)
    (hr : 0 ≤ r) (hrM : r ≤ M) (hreach : IntrinsicReach univ d p q r) :
    q ∈ D ∧ HasACBuffer D d q (M-r) := by
  refine ⟨reach_stays_in_box hD hp hb (hreach.mono hrM), ?_⟩
  intro T γ hγ
  by_contra! hs
  have hpref : IntrinsicReach univ d q (γ T) (M-r) :=
    ⟨T,hγ.1,γ,hγ.2.2.1,hγ.2.1,rfl,fun _ _ => mem_univ _,hs⟩
  have hpath := hreach.trans hr (sub_nonneg.mpr hrM) hpref
  rw [add_sub_cancel] at hpath
  exact hγ.2.2.2.2 (reach_stays_in_box hD hp hb hpath)

theorem horizontal_reach {d : Plane → ℝ} {p q : Plane} {r : ℝ}
    (hz : p.2=q.2) (hr : |q.1-p.1|<r) : IntrinsicReach univ d p q r := by
  let e := q.1-p.1
  let γ := ParabolicCollar.horizontal p e
  have hder (t : ℝ) : HasDerivAt γ (e,0) t := by
    simpa [γ, ParabolicCollar.horizontal] using
      (((hasDerivAt_id t).const_mul e).const_add p.1).prodMk (hasDerivAt_const t p.2)
  have hLip : LipschitzPath γ 1 := by
    refine ⟨⟨|e|,abs_nonneg e⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x _ y _
    simp only [γ,ParabolicCollar.horizontal,Prod.dist_eq,dist_self,Real.dist_eq]
    rw [show p.1+e*x-(p.1+e*y)=e*(x-y) by ring, abs_mul,
      max_eq_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    rfl
  have hspeed (t : ℝ) : coframeSpeed d γ t=|e| := by
    rw [coframeSpeed,(hder t).deriv]
    simp
  have hlen : acLength d γ 1 = ENNReal.ofReal |e| := by
    simp [acLength,hspeed,lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
  refine ⟨1,zero_le_one,γ,lipschitz_acPath hLip,?_,?_,fun _ _ => mem_univ _,?_⟩
  · simp [γ,ParabolicCollar.horizontal]
  · ext <;> simp [γ,ParabolicCollar.horizontal,e,hz]
  · rw [hlen, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg e)]
    exact hr

end PaperI.ShortProjectionCaps
