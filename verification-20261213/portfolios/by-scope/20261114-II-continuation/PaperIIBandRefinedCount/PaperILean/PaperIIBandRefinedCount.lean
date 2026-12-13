import PaperILean.PaperIIPreparedCurvedSeed
import PaperILean.MainStatement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set
open scoped ENNReal Topology

noncomputable section
namespace PaperII.BandRefinedCount

open VOutputBand PreparedCurvedSeed

private def signedBand (c₀ C₀ ν : ℝ) : Set ℝ :=
  {v | c₀ * ν ≤ |v| ∧ |v| ≤ C₀ * ν}

private theorem signedBand_measurable {c₀ C₀ ν : ℝ} :
    MeasurableSet (signedBand c₀ C₀ ν) :=
  (measurableSet_le measurable_const continuous_abs.measurable).inter
    (measurableSet_le continuous_abs.measurable measurable_const)

private theorem originalRow_band_volume {c₀ C₀ ν B D : ℝ}
    (hc₀ : 0 ≤ c₀) (hC₀ : c₀ ≤ C₀) (hν : 0 ≤ ν) (hB : B ≠ 0) :
    volume ((fun r : ℝ => (D - r) / (2 * B)) ⁻¹' signedBand c₀ C₀ ν) ≤
      ENNReal.ofReal (2 * |B|) * ENNReal.ofReal (2 * (C₀ - c₀) * ν) := by
  let U := signedBand c₀ C₀ ν
  have hb : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
  have hs : (fun r : ℝ => (D - r) / (2 * B)) ⁻¹' U =
      (fun r : ℝ => -D + r) ⁻¹' ((fun r : ℝ => (-(2 * B)⁻¹) * r) ⁻¹' U) := by
    ext x
    have heq : (D - x) / (2 * B) = (-(2 * B)⁻¹) * (-D + x) := by
      rw [div_eq_mul_inv]
      ring
    simp only [mem_preimage, heq]
  rw [hs, measure_preimage_add volume, Real.volume_preimage_mul_left (neg_ne_zero.mpr (inv_ne_zero hb)),
    inv_neg, inv_inv, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_left' (signed_band_volume c₀ C₀ ν hc₀ hC₀ hν) _

variable {W : Type*} [MeasurableSpace W]

private def conditionedRows (B D : W → ℝ) (L c₀ C₀ ν : ℝ) : Set (W × ℝ) :=
  {z | B z.1 ≠ 0 ∧ 2 * |B z.1| ≤ L ∧ (D z.1 - z.2) / (2 * B z.1) ∈ signedBand c₀ C₀ ν}

private theorem conditionedRows_measurable {B D : W → ℝ} (hB : Measurable B) (hD : Measurable D)
    {L c₀ C₀ ν : ℝ} : MeasurableSet (conditionedRows B D L c₀ C₀ ν) := by
  refine ((measurableSet_eq_fun (hB.comp measurable_fst) measurable_const).compl).inter
    ((measurableSet_le (measurable_const.mul (continuous_abs.measurable.comp
      (hB.comp measurable_fst))) measurable_const).inter ?_)
  exact ((hD.comp measurable_fst).sub measurable_snd |>.div
    (measurable_const.mul (hB.comp measurable_fst))) signedBand_measurable

omit [MeasurableSpace W] in
private theorem fiberEstimate {ρ : W × ℝ → ℝ≥0∞} {M : W → ℝ≥0∞} {B D : W → ℝ}
    {L c₀ C₀ ν : ℝ} (hc₀ : 0 ≤ c₀) (hC₀ : c₀ ≤ C₀) (hν : 0 ≤ ν)
    (hmajor : ∀ z, ρ z ≤ M z.1) (w : W) :
    (∫⁻ r : ℝ, (conditionedRows B D L c₀ C₀ ν).indicator ρ (w,r)) ≤
      ENNReal.ofReal L * ENNReal.ofReal (2 * (C₀ - c₀) * ν) * M w := by
  classical
  by_cases hw : B w ≠ 0 ∧ 2 * |B w| ≤ L
  · let S := (fun r : ℝ => (D w - r) / (2 * B w)) ⁻¹' signedBand c₀ C₀ ν
    have hS : MeasurableSet S :=
      ((measurable_const.sub measurable_id).div_const _) signedBand_measurable
    calc
      _ ≤ ∫⁻ r : ℝ, S.indicator (fun _ => M w) r := lintegral_mono fun r => by
        by_cases hr : r ∈ S
        · have hr' : (w,r) ∈ conditionedRows B D L c₀ C₀ ν := ⟨hw.1, hw.2, hr⟩
          simpa only [indicator_of_mem hr', indicator_of_mem hr] using hmajor (w,r)
        · have hr' : (w,r) ∉ conditionedRows B D L c₀ C₀ ν := fun h => hr h.2.2
          rw [indicator_of_not_mem hr', indicator_of_not_mem hr]
      _ = volume S * M w := by rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ _ := mul_le_mul_right' ((originalRow_band_volume hc₀ hC₀ hν hw.1).trans
        (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hw.2) _)) _
  · have hz : (fun r : ℝ => (conditionedRows B D L c₀ C₀ ν).indicator ρ (w,r)) = 0 := by
      funext r
      exact indicator_of_not_mem (fun h : (w,r) ∈ conditionedRows B D L c₀ C₀ ν => hw ⟨h.1,h.2.1⟩) _
    rw [hz]
    change (∫⁻ _ : ℝ, (0 : ℝ≥0∞)) ≤ _
    rw [lintegral_zero]
    exact zero_le _

private theorem jointEstimate (ωMeasure : Measure W) {ρ : W × ℝ → ℝ≥0∞} {M : W → ℝ≥0∞}
    {B D : W → ℝ} (hB : Measurable B) (hD : Measurable D)
    (hρ : Measurable ρ) (hM : Measurable M) (hmajor : ∀ z, ρ z ≤ M z.1)
    {L c₀ C₀ ν : ℝ} (hc₀ : 0 ≤ c₀) (hC₀ : c₀ ≤ C₀) (hν : 0 ≤ ν) :
    ((ωMeasure.prod volume).withDensity ρ) (conditionedRows B D L c₀ C₀ ν) ≤
      (ENNReal.ofReal L * ENNReal.ofReal (2 * (C₀ - c₀) * ν)) * ∫⁻ w, M w ∂ωMeasure := by
  have hs := conditionedRows_measurable (L := L) (c₀ := c₀) (C₀ := C₀) (ν := ν) hB hD
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (hρ.indicator hs).aemeasurable, ← lintegral_const_mul _ hM]
  exact lintegral_mono (fiberEstimate hc₀ hC₀ hν hmajor)

/-- The fixed-frame output law after the conditional fibers have been integrated.
It supplies the density on all measurable output sets. The net need not give a
partition of the original coefficient set. -/
def FixedFrameDisintegration {X Ω : Type*} [MeasurableSpace X] (μ : Ω → Measure X)
    (ωMeasure : Ω → Measure W) (U : Ω → Set X) (T : Ω → X → W × ℝ)
    (ρ : Ω → W × ℝ → ℝ≥0∞) : Prop :=
  ∀ ω, Measurable (T ω) ∧ Measure.map (T ω) ((μ ω).restrict (U ω)) = ((ωMeasure ω).prod volume).withDensity (ρ ω)

private theorem anchoredEstimate {X Ω : Type*} [MeasurableSpace X] (μ : Ω → Measure X)
    (ωMeasure : Ω → Measure W) (N : Finset Ω) (U : Ω → Set X) (T : Ω → X → W × ℝ)
    (ρ : Ω → W × ℝ → ℝ≥0∞) (M : Ω → W → ℝ≥0∞) (B D : Ω → W → ℝ)
    (hdis : FixedFrameDisintegration μ ωMeasure U T ρ)
    (hρ : ∀ ω, Measurable (ρ ω)) (hM : ∀ ω, Measurable (M ω))
    (hmajor : ∀ ω z, ρ ω z ≤ M ω z.1)
    (hB : ∀ ω, Measurable (B ω)) (hD : ∀ ω, Measurable (D ω))
    {L c₀ C₀ ν Ccert S K b τ : ℝ} (hL : 0 ≤ L) (hc₀ : 0 ≤ c₀) (hC₀ : c₀ ≤ C₀)
    (hν : 0 ≤ ν)
    (hsum : (∑ ω ∈ N, ∫⁻ w, M ω w ∂ωMeasure ω) ≤ ENNReal.ofReal (Ccert * S ^ (-b) * K ^ (-τ)))
    (G : Ω → Set X) (hgood : ∀ ω ∈ N, G ω ⊆
      (T ω ⁻¹' conditionedRows (B ω) (D ω) L c₀ C₀ ν) ∩ U ω) :
    (∑ ω ∈ N, μ ω (G ω)) ≤
      ENNReal.ofReal ((L * (2 * (C₀ - c₀))) * Ccert * ν * S ^ (-b) * K ^ (-τ)) := by
  let A := ENNReal.ofReal L * ENNReal.ofReal (2 * (C₀ - c₀) * ν)
  have hbound (ω : Ω) : μ ω ((T ω ⁻¹' conditionedRows (B ω) (D ω) L c₀ C₀ ν) ∩ U ω) ≤
      A * ∫⁻ w, M ω w ∂ωMeasure ω := by
    have hs := conditionedRows_measurable (L := L) (c₀ := c₀) (C₀ := C₀) (ν := ν) (hB ω) (hD ω)
    rw [← Measure.restrict_apply ((hdis ω).1 hs), ← Measure.map_apply (hdis ω).1 hs, (hdis ω).2]
    exact jointEstimate (ωMeasure ω) (hB ω) (hD ω) (hρ ω) (hM ω) (hmajor ω) hc₀ hC₀ hν
  calc
    ∑ ω ∈ N, μ ω (G ω) ≤ ∑ ω ∈ N, A * ∫⁻ w, M ω w ∂ωMeasure ω :=
      Finset.sum_le_sum fun ω hω => (measure_mono (hgood ω hω)).trans (hbound ω)
    _ ≤ A * ENNReal.ofReal (Ccert * S ^ (-b) * K ^ (-τ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_left' hsum _
    _ = _ := by
      have hC : 0 ≤ 2 * (C₀ - c₀) := mul_nonneg (by norm_num) (sub_nonneg.mpr hC₀)
      unfold A
      rw [← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_mul (mul_nonneg hL (mul_nonneg hC hν))]
      congr 1
      ring

/-- The normalized actual graph and chosen null-slope germ used by both atlases. -/
def NullGraph (c d : GraphPlane → ℝ) : Prop :=
  ContDiffAt ℝ 3 c 0 ∧ DifferentiableAt ℝ d 0 ∧ d 0 = 0 ∧
  (fun q => graphZ (graphZ c) q + 2 * d q * graphZ (graphY c) q +
      d q ^ 2 * graphY (graphY c) q) =ᶠ[𝓝 0] 0

/-- The measured, retained mixed and cubic rows of the external seed chart. -/
abbrev SeedReadout (W : Type*) := (W → ℝ) × (W → ℝ) × (W → ℝ) × (W → ℝ) × (W → ℝ)

private abbrev SeedReadout.st (j : SeedReadout W) := j.1
private abbrev SeedReadout.tt (j : SeedReadout W) := j.2.1
private abbrev SeedReadout.sst (j : SeedReadout W) := j.2.2.1
private abbrev SeedReadout.stt (j : SeedReadout W) := j.2.2.2.1
private abbrev SeedReadout.ttt (j : SeedReadout W) := j.2.2.2.2

/-- Left is the ordinary chart retaining the mixed row; right is the externally
fixed seed and its five retained mixed/pure graph outputs. -/
abbrev RowCoordinates (W : Type*) := (W → ℝ) ⊕ ((ℝ → ℝ) × SeedReadout W)

/-- The measured readouts and the seed hypotheses in the two original charts. -/
def ConditionedCoordinates : RowCoordinates W → Prop
  | .inl mixed => Measurable mixed
  | .inr (ζ,j) => ζ 0 = 0 ∧ ContDiffAt ℝ 3 ζ 0 ∧ Measurable j.st ∧ Measurable j.tt ∧
      Measurable j.sst ∧ Measurable j.stt ∧ Measurable j.ttt

private def rowPivot : RowCoordinates W → W → ℝ
  | .inl mixed => mixed
  | .inr (ζ,j) => fun w => j.st w - seedSlope ζ 0 * j.tt w

private def rowShift : RowCoordinates W → W → ℝ
  | .inl _ => fun _ => 0
  | .inr (ζ,j) => fun w =>
      let β := seedSlope ζ 0
      3 * seedCurvature ζ 0 * (j.st w - β * j.tt w) +
        3 * β * j.sst w - 3 * β ^ 2 * j.stt w + β ^ 3 * j.ttt w

private theorem measurable_rowPivot (J : RowCoordinates W) (hJ : ConditionedCoordinates J) :
    Measurable (rowPivot J) := by
  rcases J with mixed | ⟨ζ,j⟩
  · exact hJ
  · obtain ⟨_, _, hst, htt, _, _, _⟩ := hJ
    exact hst.sub (measurable_const.mul htt)

private theorem measurable_rowShift (J : RowCoordinates W) (hJ : ConditionedCoordinates J) :
    Measurable (rowShift J) := by
  rcases J with mixed | ⟨ζ,j⟩
  · exact measurable_const
  · obtain ⟨_, _, hst, htt, hsst, hstt, httt⟩ := hJ
    have hp : Measurable (fun w => j.st w - seedSlope ζ 0 * j.tt w) :=
      hst.sub (measurable_const.mul htt)
    exact ((((measurable_const.mul hp).add
      (measurable_const.mul hsst)).sub (measurable_const.mul hstt)).add
      (measurable_const.mul httt))

/-- The given graph outputs of the complete selected atlas, including its
chosen replaced row. The row convention is fixed before integrating the phase. -/
def ActualRows (J : RowCoordinates W) (c : GraphPlane → ℝ) (w : W) (r : ℝ) : Prop :=
  match J with
  | .inl mixed => mixed w = graphZ (graphY c) 0 ∧ r = graphZ (graphZ (graphZ c)) 0
  | .inr (ζ,j) =>
      let C := seedPullback ζ c
      graphY c 0 = 0 ∧ j.st w = S (T C) 0 ∧ j.tt w = T (T C) 0 ∧
      j.sst w = T (S (S C)) 0 ∧ j.stt w = S (T (T C)) 0 ∧
      j.ttt w = T (T (T C)) 0 ∧ r = S (S (S C)) 0

private theorem actual_rate_row {J : RowCoordinates W} {c d : GraphPlane → ℝ}
    (hJ : ConditionedCoordinates J) (hg : NullGraph c d) {w : W} {r : ℝ} (hj : ActualRows J c w r) :
    rowPivot J w = graphZ (graphY c) 0 ∧
      2 * rowPivot J w * nullRate d 0 = rowShift J w - r := by
  obtain ⟨hc, hd, hd₀, hnull⟩ := hg
  rcases J with mixed | ⟨ζ,j⟩
  ·
    rcases hj with ⟨hB, hr⟩
    refine ⟨hB, ?_⟩
    change 2 * mixed w * nullRate d 0 = 0 - r
    rw [hB, hr]
    linarith only [ordinary_graph_row hc hd hd₀ hnull]
  · obtain ⟨hz, hs, _, _, _, _, _⟩ := hJ
    rcases hj with ⟨hcy, hst, htt, hsst, hstt, httt, hsss⟩
    have h := normalized_seed_rows hz hs hc hd hd₀ hcy hnull
    dsimp only at h
    refine ⟨?_, ?_⟩
    · change j.st w - seedSlope ζ 0 * j.tt w = _
      rw [hst, htt]
      exact h.1.symm
    · unfold rowPivot rowShift
      dsimp only
      rw [hst, htt, hsst, hstt, httt, hsss, ← h.1]
      rw [h.2]
      ring

/-- The whole band-refined count in both ordinary and curved seed coordinates.
The incidence space contains the original coefficients together with any retained
endpoint or conditional variables. The prepared incidence pushforwards dominate
the original fixed-frame coefficient restriction after the source's conditional
fiber integration. The rate restriction is imposed on the actual graph. -/
theorem band_refined_anchored_count {X Ω : Type*} [MeasurableSpace X] (μ : Ω → Measure X)
    (ωMeasure : Ω → Measure W) (N : Finset Ω) (U G : Ω → Set X)
    (output : Ω → X → W × ℝ) (coefficient : Ω → X → PaperI.CoefficientSpace 6)
    (hcoeff : ∀ ω, Measurable (coefficient ω))
    (ρ : Ω → W × ℝ → ℝ≥0∞) (M : Ω → W → ℝ≥0∞) (J : Ω → RowCoordinates W)
    (c d : Ω → X → GraphPlane → ℝ)
    (hJ : ∀ ω, ConditionedCoordinates (J ω))
    (hdis : FixedFrameDisintegration μ ωMeasure U output ρ)
    (hρ : ∀ ω, Measurable (ρ ω)) (hM : ∀ ω, Measurable (M ω))
    (I : Ω → W → Set ℝ) (hmajor : ∀ ω z, ρ ω z ≤ (I ω z.1).indicator (fun _ => M ω z.1) z.2)
    (hgraph : ∀ ω x, x ∈ U ω → NullGraph (c ω x) (d ω x))
    (hrows : ∀ ω x, x ∈ U ω → ActualRows (J ω) (c ω x) (output ω x).1 (output ω x).2)
    {L c₀ C₀ ν Ccert S₀ K b τ : ℝ} (hL : 0 ≤ L) (hc₀ : 0 ≤ c₀) (hC₀ : c₀ ≤ C₀)
    (hν : 0 < ν)
    (hB : ∀ ω x, x ∈ U ω →
      graphZ (graphY (c ω x)) 0 ≠ 0 ∧ 2 * |graphZ (graphY (c ω x)) 0| ≤ L)
    (hsum : (∑ ω ∈ N, ∫⁻ w, M ω w ∂ωMeasure ω) ≤ ENNReal.ofReal (Ccert * S₀ ^ (-b) * K ^ (-τ)))
    (E : Set (PaperI.CoefficientSpace 6))
    (hIncidence : (PaperI.coefficientMeasure 6).restrict E ≤
      Measure.sum (fun ω : N => Measure.map (coefficient ω) ((μ ω).restrict (G ω))))
    (hPrepared : ∀ ω ∈ N, ∀ x ∈ G ω, x ∈ U ω ∧
      c₀ * ν ≤ |nullRate (d ω x) 0| ∧ |nullRate (d ω x) 0| ≤ C₀ * ν) :
    PaperI.coefficientMeasure 6 E ≤
      ENNReal.ofReal ((L * (2 * (C₀ - c₀))) * Ccert * ν * S₀ ^ (-b) * K ^ (-τ)) := by
  have hm (ω) (z) : ρ ω z ≤ M ω z.1 := by
    refine (hmajor ω z).trans ?_
    by_cases hz : z.2 ∈ I ω z.1
    · rw [indicator_of_mem hz]
    · rw [indicator_of_not_mem hz]
      exact zero_le _
  have hvol : PaperI.coefficientMeasure 6 E ≤ ∑ ω ∈ N, μ ω (G ω) := by
    have hini := Measure.le_iff.mp hIncidence univ MeasurableSet.univ
    rw [Measure.restrict_apply_univ, Measure.sum_apply _ MeasurableSet.univ] at hini
    simp only [Measure.map_apply (hcoeff _ ) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, tsum_fintype] at hini
    rw [Finset.sum_coe_sort N (fun ω => μ ω (G ω))] at hini
    exact hini
  refine hvol.trans (anchoredEstimate μ ωMeasure N U output ρ M (fun ω => rowPivot (J ω))
    (fun ω => rowShift (J ω)) hdis hρ hM hm
    (fun ω => measurable_rowPivot (J ω) (hJ ω)) (fun ω => measurable_rowShift (J ω) (hJ ω))
    hL hc₀ hC₀ hν.le hsum G ?_)
  intro ω hω x hx
  obtain ⟨hU, hb₁, hb₂⟩ := hPrepared ω hω x hx
  have ⟨hp, hr⟩ := actual_rate_row (hJ ω) (hgraph ω x hU) (hrows ω x hU)
  have hBn : rowPivot (J ω) (output ω x).1 ≠ 0 := hp ▸ (hB ω x hU).1
  have he : (rowShift (J ω) (output ω x).1 - (output ω x).2) /
      (2 * rowPivot (J ω) (output ω x).1) = nullRate (d ω x) 0 := by
    apply (div_eq_iff (mul_ne_zero two_ne_zero hBn)).2
    linear_combination -hr
  refine ⟨⟨hBn, ?_, ?_⟩, hU⟩
  · simpa only [hp] using (hB ω x hU).2
  · simpa only [he] using (show nullRate (d ω x) 0 ∈ signedBand c₀ C₀ ν from ⟨hb₁, hb₂⟩)

/-- Uniform certificate bounds give a single coefficient-tail constant for
all positive rates. Other assumptions of weighted incidence remain as in I3079. -/
theorem uniform_band_tail {Rate Label : Type*} (ν : Rate → ℝ) (S K : Rate → ℝ)
    (Ccert : Rate → ℝ) (A L Pexponent b τ : ℝ)
    (hA : ∀ r, Ccert r ≤ A) (hL : 0 ≤ L)
    (hν : ∀ r, 0 ≤ ν r) (hS : ∀ r, 0 ≤ S r) (hK : ∀ r, 0 ≤ K r)
    (E : Label → Rate → Set (PaperI.CoefficientSpace 6))
    (hvol : ∀ j r, PaperI.coefficientMeasure 6 (E j r) ≤
      ENNReal.ofReal (L * Pexponent * Ccert r * ν r * S r ^ (-b) * K r ^ (-τ)))
    (hP : 0 ≤ Pexponent) :
    ∀ j r, PaperI.coefficientMeasure 6 (E j r) ≤
      ENNReal.ofReal (Pexponent * (L * A) * ν r * S r ^ (-b) * K r ^ (-τ)) := by
  intro j r
  refine (hvol j r).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ L * Pexponent * A * ν r * S r ^ (-b) * K r ^ (-τ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hA r) (mul_nonneg hL hP))
          (hν r)) (Real.rpow_nonneg (hS r) _)) (Real.rpow_nonneg (hK r) _)
    _ = _ := by ring

end PaperII.BandRefinedCount
