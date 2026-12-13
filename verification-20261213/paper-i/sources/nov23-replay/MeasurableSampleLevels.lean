import OriginalLabelSampling
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Data.Int.Interval

/-! Fixed finite levels and Borel sample times on supplied prepared
intervals. Neither the grid nor its cardinality depends on the phase. -/

noncomputable section
namespace PaperI.OriginalLabelSampling
open Set MeasureTheory RegularOriginalSlice

def levelCodes (C η : ℝ) : Finset ℤ :=
  let K : ℕ := ⌈2*C/η⌉₊
  Finset.Icc (-(K : ℤ)) (K : ℤ)

theorem levelCodes_card (C η : ℝ) :
    (levelCodes C η).card = 2*⌈2*C/η⌉₊+1 := by
  rw [levelCodes, Int.card_Icc]
  omega

theorem floor_mem_levelCodes {C η S x : ℝ} (hC : 0 ≤ C) (hη : 0 < η) (hS : 1 ≤ S)
    (hx : |x| ≤ C*(1+S)) : ⌊x/(η*S)⌋ ∈ levelCodes C η := by
  let K : ℕ := ⌈2*C/η⌉₊
  have hs : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hmesh := mul_pos hη hs
  have hx' : |x| ≤ 2*C*S := hx.trans (by nlinarith [mul_nonneg hC (sub_nonneg.mpr hS)])
  have hratio : |x/(η*S)| ≤ 2*C/η := by
    rw [abs_div, abs_of_pos hmesh, div_le_iff₀ hmesh]
    rwa [show 2*C/η*(η*S)=2*C*S by field_simp; ring]
  have hk : |x/(η*S)| ≤ (K : ℝ) := hratio.trans (Nat.le_ceil _)
  change ⌊x/(η*S)⌋ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)
  rw [Finset.mem_Icc]
  constructor
  · apply Int.le_floor.mpr
    simpa using (abs_le.mp hk).1
  · have hbnd := (Int.floor_le (x/(η*S))).trans (abs_le.mp hk).2
    exact_mod_cast hbnd

private theorem locate_rounded_level {q : ℝ → ℝ} {I : Set ℝ} {t ε v mesh : ℝ}
    (hc : ContinuousOn q I) (hg : signedGrowth I q v) (hε : 0 ≤ ε) (hm : 0 < mesh)
    (hbudget : mesh ≤ v*ε) (hroom : Icc (t-ε) (t+ε) ⊆ I) :
    ∃ s ∈ Icc (t-ε) (t+ε), q s = gridFloor mesh (q t) := by
  let L := gridFloor mesh (q t)
  have herr := gridFloor_error (x := q t) hm
  have close : |L - q t| ≤ v*ε := by
    rw [abs_sub_comm, abs_of_nonneg herr.1]
    exact herr.2.le.trans hbudget
  rcases hg with hp | hn
  · exact RegularIntervalPreparation.round_original_level q hε (hc.mono hroom)
      (fun x hx y hy hxy => hp x (hroom hx) y (hroom hy) hxy) close
  · have close' : |-L - -q t| ≤ v*ε := by
      rw [show -L - -q t = -(L - q t) by ring, abs_neg]
      exact close
    obtain ⟨s, hs, hs'⟩ := RegularIntervalPreparation.round_original_level (fun w => -q w)
      hε (hc.neg.mono hroom) (fun x hx y hy hxy => hn x (hroom hx) y (hroom hy) hxy) close'
    exact ⟨s, hs, neg_injective hs'⟩

/-- On each parameter fiber the distance of q from its left endpoint value
is strictly increasing, including when q itself is decreasing. -/
private theorem distance_strictMonoOn {q : ℝ → ℝ} {l b v : ℝ} (hlb : l ≤ b)
    (hv : 0 < v) (hg : signedGrowth (Icc l b) q v) :
    StrictMonoOn (fun t => |q t - q l|) (Icc l b) := by
  have hl := left_mem_Icc.mpr hlb
  intro x hx y hy hxy
  change |q x - q l| < |q y - q l|
  have positive := mul_pos hv (sub_pos.mpr hxy)
  rcases hg with hp | hn
  · have left (z) (hz : z ∈ Icc l b) : 0 ≤ q z - q l :=
      (mul_nonneg hv.le (sub_nonneg.mpr hz.1)).trans (hp l hl z hz hz.1)
    rw [abs_of_nonneg (left x hx), abs_of_nonneg (left y hy)]
    linarith [hp x hx y hy hxy.le]
  · have left (z) (hz : z ∈ Icc l b) : q z - q l ≤ 0 := by
      have hneg : v*(z-l) ≤ -q z - -q l := hn l hl z hz hz.1
      linarith [mul_nonneg hv.le (sub_nonneg.mpr hz.1)]
    rw [abs_of_nonpos (left x hx), abs_of_nonpos (left y hy)]
    have hneg : v*(y-x) ≤ -q y - -q x := hn x hx y hy hxy.le
    linarith

/-- The selected inverse is measurable at either endpoint. The orientation of
the coordinate may depend on the parameter without a supplied sign partition. -/
theorem measurable_level_time {X : Type*} [MeasurableSpace X]
    (q : X × ℝ → ℝ) (l b L time v : X → ℝ)
    (hq : Measurable q) (hl : Measurable l) (hb : Measurable b) (hL : Measurable L)
    (hv : ∀ x, 0 < v x) (hg : ∀ x, signedGrowth (Icc (l x) (b x)) (fun t => q (x,t)) (v x))
    (ht : ∀ x, time x ∈ Icc (l x) (b x)) (hit : ∀ x, q (x,time x) = L x) :
    Measurable time := by
  apply measurable_of_Iio
  intro c
  have ql : Measurable (fun x => q (x,l x)) := hq.comp (measurable_id.prodMk hl)
  have qc : Measurable (fun x : X => q (x,c)) := hq.comp (measurable_id.prodMk measurable_const)
  have eqset : time ⁻¹' Iio c = {x | b x < c} ∪
      (({x | l x ≤ c} ∩ {x | c ≤ b x}) ∩
        {x | |L x-q (x,l x)| < |q (x,c)-q (x,l x)|}) := by
    ext x
    change time x < c ↔ b x < c ∨ ((l x ≤ c ∧ c ≤ b x) ∧ _)
    have mono := distance_strictMonoOn ((ht x).1.trans (ht x).2) (hv x) (hg x)
    constructor
    · intro h
      rcases lt_or_ge (b x) c with hend | hend
      · exact Or.inl hend
      · have hc : c ∈ Icc (l x) (b x) := ⟨(ht x).1.trans h.le,hend⟩
        exact Or.inr ⟨hc, by simpa only [hit x] using mono (ht x) hc h⟩
    · rintro (he | ⟨hc, h⟩)
      · exact (ht x).2.trans_lt he
      · exact (mono.lt_iff_lt (ht x) hc).mp (by simpa only [hit x] using h)
  rw [eqset]
  exact (measurableSet_lt hb measurable_const).union
    (((measurableSet_le hl measurable_const).inter (measurableSet_le measurable_const hb)).inter
      (measurableSet_lt (continuous_abs.measurable.comp (hL.sub ql))
        (continuous_abs.measurable.comp (qc.sub ql))))

/-- Fix the number of additional samples, range constant, mesh fraction and
scale before the phase. Round the actual values at the planned nodes. Each
sample time is measurable, lies in its assigned tolerance window and hits
that finite lattice exactly. Separated windows preserve the order in either
time direction. The original first block is separate. -/
theorem measurable_ordered_samples {X : Type*} [MeasurableSpace X]
    (n : ℕ) (C η S : ℝ) (hC : 0 ≤ C) (hη : 0 < η) (hS : 1 ≤ S)
    (q : X × ℝ → ℝ) (l b ε v : X → ℝ) (plan : X → Fin n → ℝ)
    (hq : Measurable q) (hl : Measurable l) (hb : Measurable b)
    (hp : ∀ i, Measurable (fun x => plan x i))
    (hv : ∀ x, 0 < v x) (he : ∀ x, 0 ≤ ε x) (mesh : ∀ x, η*S ≤ v x*ε x)
    (coordinate : ∀ x, ContinuousOn (fun t => q (x,t)) (Icc (l x) (b x)) ∧
      signedGrowth (Icc (l x) (b x)) (fun t => q (x,t)) (v x))
    (room : ∀ x i, Icc (plan x i-ε x) (plan x i+ε x) ⊆ Icc (l x) (b x))
    (range : ∀ x i, |q (x,plan x i)| ≤ C*(1+S)) :
    ∃ time : X → Fin n → ℝ,
      (∀ i, Measurable (fun x => time x i)) ∧
      (∀ x i, time x i ∈ Icc (plan x i-ε x) (plan x i+ε x) ∧
        ⌊q (x,plan x i)/(η*S)⌋ ∈ levelCodes C η ∧
        q (x,time x i) = gridFloor (η*S) (q (x,plan x i))) ∧
      (∀ x i j, plan x i+ε x < plan x j-ε x → time x i < time x j) := by
  have hmesh : 0 < η*S := mul_pos hη (lt_of_lt_of_le zero_lt_one hS)
  have ex (x) (i) := locate_rounded_level (coordinate x).1 (coordinate x).2
    (he x) hmesh (mesh x) (room x i)
  choose time ht hit using ex
  refine ⟨time, ?_, fun x i => ⟨ht x i, floor_mem_levelCodes hC hη hS (range x i), hit x i⟩,
    fun x i j hsep => ((ht x i).2.trans_lt hsep).trans_le (ht x j).1⟩
  intro i
  have qplan : Measurable (fun x => q (x,plan x i)) := hq.comp (measurable_id.prodMk (hp i))
  have rounded : Measurable (fun x => gridFloor (η*S) (q (x,plan x i))) := by
    unfold gridFloor
    fun_prop
  exact measurable_level_time q l b _ _ v hq hl hb rounded hv (fun x => (coordinate x).2)
    (fun x => room x i (ht x i)) (fun x => hit x i)

end PaperI.OriginalLabelSampling
