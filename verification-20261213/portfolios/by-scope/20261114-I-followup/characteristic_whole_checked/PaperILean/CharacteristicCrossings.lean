import PaperILean.BoundedCharacteristicContinuation
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section

namespace PaperI

open Filter Set BoundedCharacteristic
open scoped Topology

/-- A simple zero with positive derivative has the indicated signs on the
two sides in a neighborhood of the zero. -/
theorem eventually_signed_of_pos {f : ℝ → ℝ} {x c : ℝ}
    (h : HasDerivAt f c x) (hc : 0 < c) (hx : f x = 0) :
    (∀ᶠ t in 𝓝 x, t < x → f t < 0) ∧ (∀ᶠ t in 𝓝 x, x < t → 0 < f t) := by
  have hSlope := (hasDerivAt_iff_tendsto_slope.mp h).eventually (Ioi_mem_nhds hc)
  have hLeft := hSlope.filter_mono (nhdsLT_le_nhdsNE x)
  have hRight := hSlope.filter_mono (nhdsGT_le_nhdsNE x)
  constructor
  · apply eventually_nhdsWithin_iff.mp
    filter_upwards [hLeft, self_mem_nhdsWithin (s := Iio x)] with t ht htx
    have hq : 0 < f t / (t - x) := by
      simpa only [mem_Ioi, slope_def_field, hx, sub_zero] using ht
    exact lt_of_not_ge fun hft => not_lt_of_ge
      (div_nonpos_of_nonneg_of_nonpos hft (sub_nonpos.mpr (le_of_lt htx))) hq
  · apply eventually_nhdsWithin_iff.mp
    filter_upwards [hRight, self_mem_nhdsWithin (s := Ioi x)] with t ht htx
    have hq : 0 < f t / (t - x) := by
      simpa only [mem_Ioi, slope_def_field, hx, sub_zero] using ht
    exact lt_of_not_ge fun hft => not_lt_of_ge
      (div_nonpos_of_nonpos_of_nonneg hft (sub_nonneg.mpr (le_of_lt htx))) hq

/-- On one interval, each zero with a positive derivative can occur only
once, provided that every zero has a positive derivative. -/
theorem subsingleton_zeros_of_deriv_pos {J : Set ℝ} (hJ : OrdConnected J)
    {f : ℝ → ℝ} (hf : ContinuousOn f J)
    (hsimple : ∀ t ∈ J, f t = 0 → ∃ c > 0, HasDerivAt f c t) :
    ({t ∈ J | f t = 0} : Set ℝ).Subsingleton := by
  have hstrict : ∀ ⦃a b⦄, a ∈ J → b ∈ J → f a = 0 → f b = 0 → ¬a < b := by
    intro a b ha hb hfa hfb hab
    obtain ⟨ca, hca, hda⟩ := hsimple a ha hfa
    obtain ⟨cb, hcb, hdb⟩ := hsimple b hb hfb
    obtain ⟨la, ra, ⟨hla, hra⟩, hRa⟩ :=
      (eventually_signed_of_pos hda hca hfa).2.exists_Ioo_subset
    obtain ⟨lb, rb, ⟨hlb, hrb⟩, hLb⟩ :=
      (eventually_signed_of_pos hdb hcb hfb).1.exists_Ioo_subset
    let m := (a + b) / 2
    obtain ⟨u, hau, hur⟩ := exists_between (lt_min hra (show a < m by dsimp [m]; linarith))
    obtain ⟨v, hlv, hvb⟩ := exists_between (max_lt hlb (show m < b by dsimp [m]; linarith))
    have hfu : 0 < f u := hRa ⟨hla.trans hau, hur.trans_le (min_le_left _ _)⟩ hau
    have hfv : f v < 0 := hLb ⟨(le_max_left _ _).trans_lt hlv, hvb.trans hrb⟩ hvb
    have huv : u < v := (hur.trans_le (min_le_right _ _)).trans
      ((le_max_right _ _).trans_lt hlv)
    have huJ := hJ.out ha hb (show u ∈ Icc a b from ⟨hau.le, (huv.trans hvb).le⟩)
    have hvJ := hJ.out ha hb (show v ∈ Icc a b from ⟨(hau.trans huv).le, hvb.le⟩)
    have hI := hJ.out huJ hvJ
    have hC : Continuous (fun t : Icc u v => f t) := (hf.mono hI).restrict
    let Z : Set (Icc u v) := {t | f t = 0}
    have hZ : IsClosed Z := isClosed_eq hC continuous_const
    have hZ' : IsClosed (Subtype.val '' Z : Set ℝ) :=
      isClosed_Icc.isClosedMap_subtype_val _ hZ
    have hZc : IsCompact (Subtype.val '' Z : Set ℝ) := isCompact_Icc.of_isClosed_subset hZ'
      (by rintro _ ⟨t, _, rfl⟩; exact t.property)
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' huv.le (hf.mono hI)
      (show (0 : ℝ) ∈ Icc (f v) (f u) from ⟨hfv.le, hfu.le⟩)
    obtain ⟨z, hz⟩ := hZc.exists_isLeast ⟨x, ⟨⟨x, hx⟩, hfx, rfl⟩⟩
    obtain ⟨w, hw, rfl⟩ := hz.1
    have hfz : f w = 0 := hw
    have huw : u < (w : ℝ) := lt_of_le_of_ne w.property.1 (by
      intro h
      exact hfu.ne' (by simpa only [← h] using hfz))
    obtain ⟨c, hc, hd⟩ := hsimple w (hI w.property) hfz
    obtain ⟨l, r, ⟨hlw, hwr⟩, hL⟩ := (eventually_signed_of_pos hd hc hfz).1.exists_Ioo_subset
    obtain ⟨q, hlq, hqw⟩ := exists_between (max_lt hlw huw)
    have huq : u < q := (le_max_right _ _).trans_lt hlq
    have hfq : f q < 0 := hL ⟨(le_max_left _ _).trans_lt hlq, hqw.trans hwr⟩ hqw
    have hI' : Icc u q ⊆ Icc u v := Icc_subset_Icc le_rfl (hqw.le.trans w.property.2)
    obtain ⟨x', hx', hfx'⟩ := intermediate_value_Icc' huq.le ((hf.mono hI).mono hI')
      (show (0 : ℝ) ∈ Icc (f q) (f u) from ⟨hfq.le, hfu.le⟩)
    exact (not_le_of_gt (hx'.2.trans_lt hqw)) (hz.2 ⟨⟨x', hI' hx'⟩, hfx', rfl⟩)
  intro a ha b hb
  apply le_antisymm
  · exact le_of_not_gt (hstrict hb.1 ha.1 hb.2 ha.2)
  · exact le_of_not_gt (hstrict ha.1 hb.1 ha.2 hb.2)

/-- The corresponding bound for negative derivative at every zero. -/
theorem subsingleton_zeros_of_deriv_neg {J : Set ℝ} (hJ : OrdConnected J)
    {f : ℝ → ℝ} (hf : ContinuousOn f J)
    (hsimple : ∀ t ∈ J, f t = 0 → ∃ c < 0, HasDerivAt f c t) :
    ({t ∈ J | f t = 0} : Set ℝ).Subsingleton := by
  have h := subsingleton_zeros_of_deriv_pos hJ hf.neg (by
    intro t ht hz
    obtain ⟨c, hc, hd⟩ := hsimple t ht (neg_eq_zero.mp hz)
    exact ⟨-c, neg_pos.mpr hc, hd.neg⟩)
  simpa only [neg_eq_zero] using h

/-- The actual solution and a comparison graph can have at most one contact
on a time interval where the graph residual has a fixed nonzero sign. -/
theorem characteristic_transverse_contact {J : Set ℝ} (hJ : OrdConnected J)
    {d : Plane → ℝ} {y ψ : ℝ → ℝ}
    (hy : ∀ t ∈ J, HasDerivAt y (d (y t, t)) t)
    (hψ : DifferentiableOn ℝ ψ J) (hopen : IsOpen J)
    (hsgn : (∀ t ∈ J, 0 < d (ψ t, t) - deriv ψ t) ∨
      (∀ t ∈ J, d (ψ t, t) - deriv ψ t < 0)) :
    ({t ∈ J | y t = ψ t} : Set ℝ).Subsingleton := by
  have hder : ∀ t ∈ J, HasDerivAt (fun s => y s - ψ s)
      (d (y t, t) - deriv ψ t) t := by
    intro t ht
    exact (hy t ht).sub ((hψ.differentiableAt (hopen.mem_nhds ht)).hasDerivAt)
  have hcont : ContinuousOn (fun s => y s - ψ s) J :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  rcases hsgn with hpos | hneg
  · simpa only [sub_eq_zero] using subsingleton_zeros_of_deriv_pos hJ hcont (by
      intro t ht hz
      have he : y t = ψ t := sub_eq_zero.mp hz
      exact ⟨_, hpos t ht, by simpa only [he] using hder t ht⟩)
  · simpa only [sub_eq_zero] using subsingleton_zeros_of_deriv_neg hJ hcont (by
      intro t ht hz
      have he : y t = ψ t := sub_eq_zero.mp hz
      exact ⟨_, hneg t ht, by simpa only [he] using hder t ht⟩)

/-- Two genuine solutions agreeing at any time in an interval agree throughout
that interval. For points before the contact, apply uniqueness with reversed
time. -/
theorem characteristic_coincident_contact {D : Set Plane} {d : Plane → ℝ}
    (hd : ∀ p ∈ D, ContDiffAt ℝ 1 d p) {J : Set ℝ} (hJ : OrdConnected J)
    {y ψ : ℝ → ℝ}
    (hy : ∀ t ∈ J, (y t, t) ∈ D ∧ HasDerivAt y (d (y t, t)) t)
    (hψ : ∀ t ∈ J, (ψ t, t) ∈ D ∧ HasDerivAt ψ (d (ψ t, t)) t)
    {s : ℝ} (hs : s ∈ J) (hys : y s = ψ s) :
    EqOn y ψ J := by
  intro t ht
  rcases le_total s t with hst | hts
  · have hj := hJ.out hs ht
    have hy' : DirectedSolution D d 0 1 s t y := by
      intro q hq
      simpa only [directedPoint, one_mul, zero_add] using
        ⟨(hy q (hj hq)).1, (hy q (hj hq)).2.hasDerivWithinAt (s := Icc s t)⟩
    have hψ' : DirectedSolution D d 0 1 s t ψ := by
      intro q hq
      simpa only [directedPoint, one_mul, zero_add] using
        ⟨(hψ q (hj hq)).1, (hψ q (hj hq)).2.hasDerivWithinAt (s := Icc s t)⟩
    exact directed_solution_unique hd hst hy' hψ' hys (right_mem_Icc.mpr hst)
  · have hts' : -s ≤ -t := neg_le_neg hts
    have hr (w : ℝ → ℝ) (hw : ∀ q ∈ J, (w q, q) ∈ D ∧ HasDerivAt w (d (w q, q)) q) :
        DirectedSolution D d 0 (-1) (-s) (-t) (fun q => w (-q)) := by
      intro q hq
      have hqj := hJ.out ht hs (show -q ∈ Icc t s from ⟨by linarith [hq.2], by linarith [hq.1]⟩)
      have h := (hw (-q) hqj).2.comp q ((hasDerivAt_id q).neg)
      change (w (-q), 0 + (-1 : ℝ) * q) ∈ D ∧
        HasDerivWithinAt (fun q => w (-q)) ((-1) * d (w (-q), 0 + (-1 : ℝ) * q))
          (Icc (-s) (-t)) q
      rw [neg_one_mul, zero_add, neg_one_mul]
      refine ⟨(hw (-q) hqj).1, ?_⟩
      simpa only [Function.comp_apply, mul_neg, mul_one] using
        h.hasDerivWithinAt (s := Icc (-s) (-t))
    have h := directed_solution_unique hd hts' (hr y hy) (hr ψ hψ)
      (show y (-(-s)) = ψ (-(-s)) by simpa only [neg_neg] using hys) (right_mem_Icc.mpr hts')
    simpa only [neg_neg] using h

end PaperI
