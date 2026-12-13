import PaperILean.PortfolioHolder
import Mathlib.Data.Int.Log

/-! Paper II II5056–II5058, with the estimates supplied at II4461–II4474,
II4886, II4906–II4909 and II5072–II5075. The auxiliary dyadic area inflation
only reindexes the bins of the actual fixed-frame coefficient sets. -/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PaperII.WideSummation

open PaperI PaperI.AnchoredMoment PaperI.PortfolioHolder

universe u v

/-- The moderate-wide parameters of II5060. -/
def eta : ℝ := 1 / 2048

def areaExponent : ℝ := 257 / 2

def aspectExponent : ℝ := 1 / 2

theorem weighted_exponent_gap (p : ℝ) (hp : p < 1 + (513 / 4) / (1 + eta)) :
    (1 + eta) * (p - 1) < (513 / 4 : ℝ) ∧
    (1 + eta) * (p - 1) < areaExponent := by
  unfold eta at hp ⊢
  unfold areaExponent
  constructor <;> linarith

/-- The total count at a given positive rate bounds each area/aspect fibre.
The count and area are those of the original assigned geometric pieces. -/
def WideBounds {I : Type u} {J : Type v}
    (D : CommonRateAssignment 6 I J) (P M C0 Λ conditioning : ℝ) : Prop :=
  (∀ F i, (2 : ℝ) ^ D.rate F i ≤ P ^ conditioning) ∧
  (∀ F i, (2 : ℝ) ^ D.aspect F i ≤ P ^ conditioning * (2 : ℝ) ^ D.scale F i) ∧
  (∀ F (n : ℤ), Set.Finite {i : D.pieces F | D.rate F i = n}) ∧
  (∀ F (n : ℤ),
    (({i : D.pieces F | D.rate F i = n} : Set (D.pieces F)).ncard : ℝ) ≤ M) ∧
  (∀ F i, Set.Finite {j : J | D.assignment F j = some i}) ∧
  (∀ F i, (({j : J | D.assignment F j = some i} : Set J).ncard : ℝ) ≤
    C0 * Λ * ((2 : ℝ) ^ D.scale F i))

private def shiftArea {I : Type u} {J : Type v}
    (D : CommonRateAssignment 6 I J) (N : ℕ) : CommonRateAssignment 6 I J where
  pieces := D.pieces
  assignment := D.assignment
  rate := D.rate
  scale := fun F i => D.scale F i + N
  aspect := D.aspect
  measurable_fibre := D.measurable_fibre

private theorem shiftArea_mass {I : Type u} {J : Type v}
    (D : CommonRateAssignment 6 I J) (N : ℕ) (c v : J → ℝ) :
    incidenceMass (shiftArea D N) c v = incidenceMass D c v := rfl

private theorem shifted_sourceBin {I : Type u} {J : Type v}
    (D : CommonRateAssignment 6 I J) (N : ℕ) (j : J) (n : ℤ) (s t : ℕ) :
    sourceBin (shiftArea D N) j (n, s, t) =
      if N ≤ s then sourceBin D j (n, s - N, t) else ∅ := by
  by_cases hNs : N ≤ s
  · rw [if_pos hNs]
    ext F
    simp only [mem_sourceBin_iff, shiftArea, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, hn, hs, ht⟩
      exact ⟨i, hi, hn, by omega, ht⟩
    · rintro ⟨i, hi, hn, hs, ht⟩
      exact ⟨i, hi, hn, by omega, ht⟩
  · rw [if_neg hNs]
    ext F
    simp only [mem_sourceBin_iff, shiftArea, Prod.mk.injEq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, _, _, hs, _⟩
    omega

private theorem dyadic_inflation (X : ℝ) (hX : 1 ≤ X) :
    ∃ N : ℕ, X ≤ (2 : ℝ) ^ N ∧ (2 : ℝ) ^ N < 2 * X := by
  let k : ℤ := Int.clog 2 X
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hk : 0 ≤ k := by
    dsimp [k]
    rw [Int.clog_of_one_le_right 2 hX]
    positivity
  have hz : (2 : ℝ) ^ k = (2 : ℝ) ^ k.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  have h₁ : X ≤ (2 : ℝ) ^ k := Int.self_le_zpow_clog (by decide : 1 < (2 : ℕ)) X
  have h₂ : (2 : ℝ) ^ (k - 1) < X :=
    Int.zpow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) hx
  refine ⟨k.toNat, hz ▸ h₁, ?_⟩
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, hz] at h₂
  linarith

private def inflatedConditioning (a : ℝ) : ℝ :=
  a + areaExponent * (a + 1)

private theorem inflation_exponent_mono (a : ℝ) (ha : 0 < a) :
    a ≤ inflatedConditioning a := by
  unfold inflatedConditioning areaExponent
  linarith

private theorem shifted_assignment_bounds {I : Type u} {J : Type v}
    {P M C0 Λ a : ℝ} (hP : 2 ≤ P) (ha : 0 < a) (hC0 : 1 ≤ C0)
    (hΛ : 0 ≤ Λ) (D : CommonRateAssignment 6 I J) (hD : WideBounds D P M C0 Λ a)
    (N : ℕ) (hN : P ^ a ≤ (2 : ℝ) ^ N) :
    AssignmentBounds (shiftArea D N) P M C0 Λ (inflatedConditioning a) 0 := by
  obtain ⟨rate_le, aspect_le, per_rate_finite, per_rate_count, label_finite, label_count⟩ := hD
  refine ⟨?_, ?_, ?_, label_finite, ?_⟩
  · intro F i
    refine ⟨(rate_le F i).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (inflation_exponent_mono a ha)), ?_⟩
    change D.aspect F i ≤ D.scale F i + N
    apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    rw [pow_add, mul_comm]
    exact (aspect_le F i).trans
      (mul_le_mul_of_nonneg_right hN (by positivity))
  · intro F n s t
    exact (per_rate_finite F n).subset (fun _ h => h.1)
  · intro F n s t
    simp only [PaperI.WeightedInverseSum.majorant, pow_zero, mul_one]
    refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (per_rate_finite F n)))
      (per_rate_count F n)
    exact fun _ h => h.1
  · intro F i
    refine (label_count F i).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) hΛ)
    apply pow_le_pow_right₀ (by norm_num)
    change D.scale F i ≤ D.scale F i + N
    omega

/-- For the shifted bin area the only cost is a fixed conditioning power.
This estimate holds for every integer rate depth and all aspect depths. -/
private theorem shifted_tail_majorization
    (P a A : ℝ) (hP : 2 ≤ P) (hA : 0 ≤ A) (N s t : ℕ) (n : ℤ)
    (hNs : N ≤ s) (hN : (2 : ℝ) ^ N < 2 * P ^ a) :
    P ^ a * A * (2 : ℝ) ^ n * ((2 : ℝ) ^ (s - N)) ^ (-areaExponent) *
        ((2 : ℝ) ^ t) ^ (-aspectExponent) ≤
      P ^ (inflatedConditioning a) * A * (2 : ℝ) ^ n * ((2 : ℝ) ^ s) ^ (-areaExponent) *
        ((2 : ℝ) ^ t) ^ (-aspectExponent) := by
  have hp : 0 < P := by linarith
  have hb : 0 ≤ areaExponent := by norm_num [areaExponent]
  have hpow : (2 : ℝ) ^ N ≤ P ^ (a + 1) := by
    rw [Real.rpow_add hp, Real.rpow_one]
    exact hN.le.trans (by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left hP (Real.rpow_nonneg hp.le _))
  have hf : ((2 : ℝ) ^ N) ^ areaExponent ≤ P ^ ((a + 1) * areaExponent) := by
    rw [Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow (by positivity) hpow hb
  have heq : ((2 : ℝ) ^ (s - N)) ^ (-areaExponent) =
      ((2 : ℝ) ^ N) ^ areaExponent * ((2 : ℝ) ^ s) ^ (-areaExponent) := by
    have hs : s = N + (s - N) := by omega
    conv_rhs => rw [hs]
    rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
      Real.rpow_neg (by positivity : 0 ≤ (2 : ℝ) ^ N)]
    have hne : ((2 : ℝ) ^ N) ^ areaExponent ≠ 0 := ne_of_gt (by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hcond : P ^ a * ((2 : ℝ) ^ N) ^ areaExponent ≤ P ^ (inflatedConditioning a) := by
    unfold inflatedConditioning
    rw [mul_comm areaExponent, Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  rw [heq]
  calc
    _ = (P ^ a * ((2 : ℝ) ^ N) ^ areaExponent) *
        (A * (2 : ℝ) ^ n * ((2 : ℝ) ^ s) ^ (-areaExponent) *
          ((2 : ℝ) ^ t) ^ (-aspectExponent)) := by ring
    _ ≤ P ^ (inflatedConditioning a) *
        (A * (2 : ℝ) ^ n * ((2 : ℝ) ^ s) ^ (-areaExponent) *
          ((2 : ℝ) ^ t) ^ (-aspectExponent)) :=
      mul_le_mul_of_nonneg_right hcond (by positivity)
    _ = _ := by ring

private theorem shifted_volume_bound
    {I : Type u} {J : Type v} {P a A : ℝ}
    (hP : 2 ≤ P) (hA : 0 ≤ A) (D : CommonRateAssignment 6 I J)
    (centers : J → PhysicalSpace) (matrices : J → Matrix (Fin 3) (Fin 3) ℝ)
    (hdet : ∀ j, (matrices j).det ≠ 0) (N : ℕ)
    (hN : (2 : ℝ) ^ N < 2 * P ^ a)
    (hvol : ∀ (j : J) (n : ℤ) (s t : ℕ),
      coefficientMeasure 6 (normalizedBin D centers matrices hdet j (n,s,t)) ≤
        ENNReal.ofReal (P ^ a * A * (2 : ℝ) ^ n * ((2 : ℝ) ^ s) ^ (-areaExponent) *
          ((2 : ℝ) ^ t) ^ (-aspectExponent))) :
    ∀ (j : J) (d : BinIndex), admissibleBin P (inflatedConditioning a) d →
      coefficientMeasure 6 (normalizedBin (shiftArea D N) centers matrices hdet j d) ≤
        ENNReal.ofReal (P ^ (inflatedConditioning a) * A * (2 : ℝ) ^ d.1 *
          ((2 : ℝ) ^ d.2.1) ^ (-areaExponent) * ((2 : ℝ) ^ d.2.2) ^ (-aspectExponent)) := by
  rintro j ⟨n,s,t⟩ _
  unfold normalizedBin
  rw [shifted_sourceBin]
  by_cases hNs : N ≤ s
  · rw [if_pos hNs]
    exact (hvol j n (s - N) t).trans
      (ENNReal.ofReal_le_ofReal (shifted_tail_majorization P a A hP hA N s t n hNs hN))
  · simp [hNs]

/-- II5056–II5058. Actual moderate-wide incidence in the full degree-six
coefficient variables, with the same positive-rate, area, and aspect summation.
The constants precede the original family, normalized frames, and phase data. -/
theorem moderate_wide_summation
    (p a conditioning : ℝ) (hpLo : 129 < p)
    (hpHi : p < 1 + (513 / 4) / (1 + eta))
    (ha : 0 < a) (ha1 : a < 1) (hc : 0 < conditioning) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ (I : Type u) (J : Type v) [Countable I] [Countable J]
        (P M C0 Λ A : ℝ),
        2 ≤ P → 1 ≤ M → 1 ≤ C0 → 0 ≤ Λ → 0 ≤ A →
        ∀ (D : CommonRateAssignment 6 I J)
          (centers : J → PhysicalSpace) (matrices : J → Matrix (Fin 3) (Fin 3) ℝ)
          (hdet : ∀ j, (matrices j).det ≠ 0) (coeff : J → ℝ),
        (∀ j, 0 ≤ coeff j) → WideBounds D P M C0 Λ conditioning →
        (∀ (j : J) (n : ℤ) (s t : ℕ),
          coefficientMeasure 6 (normalizedBin D centers matrices hdet j (n,s,t)) ≤
            ENNReal.ofReal (P ^ conditioning * A * (2 : ℝ) ^ n *
              ((2 : ℝ) ^ s) ^ (-areaExponent) * ((2 : ℝ) ^ t) ^ (-aspectExponent))) →
        Measurable (fun F => incidenceMass D coeff (frameVolume matrices) F ^ p) ∧
        (∫⁻ F, incidenceMass D coeff (frameVolume matrices) F ^ p ∂coefficientMeasure 6) ≤
          ENNReal.ofReal (C * P ^ B * (C0 * M * Λ) ^ (p - 1) * A) *
            ∑' j, ENNReal.ofReal (coeff j ^ p * frameVolume matrices j ^ (p - (chi 6 : ℝ))) := by
  have hp : 1 < p := by linarith
  have hη : 0 < eta := by norm_num [eta]
  have hτ : 0 < aspectExponent := by norm_num [aspectExponent]
  have hcond : 0 < inflatedConditioning conditioning :=
    hc.trans_le (inflation_exponent_mono conditioning hc)
  obtain ⟨C, hC, B, hB, h⟩ :=
    weighted_incidence_whole.{u,v} p a eta areaExponent aspectExponent
      (inflatedConditioning conditioning) 0 hp ha ha1 hη (weighted_exponent_gap p hpHi).2 hτ hcond
  refine ⟨C, hC, B, hB, ?_⟩
  intro I J _ _ P M C0 Λ A hP hM hC0 hΛ hA D centers matrices hdet coeff hcoeff hD hvol
  obtain ⟨N, hNlo, hNhi⟩ := dyadic_inflation (P ^ conditioning)
    (Real.one_le_rpow (by linarith) hc.le)
  have hresult := h 6 I J P M C0 Λ A hP hM hC0 hΛ hA
    (shiftArea D N) centers matrices hdet coeff hcoeff
    (shifted_assignment_bounds hP hc hC0 hΛ D hD N hNlo)
    (shifted_volume_bound hP hA D centers matrices hdet N hNhi hvol)
  simpa only [shiftArea_mass] using hresult

/-- Exact optional dyadic height count in the original physical z-domain.
A corridor inside |z| ≤ T has height at most 2T. -/
theorem dyadic_heights_le_logarithm (T : ℝ) (hT : 2 ≤ T) :
    ∃ cap : ℕ, (∀ h : ℕ, (2 : ℝ) ^ h ≤ 2 * T → h ∈ Finset.range cap) ∧
      ((Finset.range cap).card : ℝ) ≤ 2 + Real.log T / Real.log 2 := by
  have hlog : 0 ≤ Real.logb 2 (2 * T) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  let cap := ⌊Real.logb 2 (2 * T)⌋₊ + 1
  refine ⟨cap, ?_, ?_⟩
  · intro h hh
    have hmono := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by positivity : 0 < (2 : ℝ) ^ h) (by positivity : 0 < 2 * T)).2 hh
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hmono
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hmono))
  · rw [Finset.card_range]
    dsimp only [cap]
    rw [Nat.cast_add, Nat.cast_one]
    refine (add_le_add_right (Nat.floor_le hlog) 1).trans_eq ?_
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    unfold Real.logb
    rw [Real.log_mul (by norm_num) (by linarith : T ≠ 0), add_div, div_self h2]
    ring

private theorem physical_factor (p P T L C0 M conditioning : ℝ) (m : ℕ)
    (hp : 1 < p) (hP : 2 ≤ P) (hT : 2 ≤ T) (hL : 0 ≤ L)
    (hC0 : 0 ≤ C0) (hM : 0 ≤ M) (hC : C0 ≤ P ^ conditioning)
    (hcount : M ≤ P ^ conditioning * (1 + Real.log T) ^ m) :
    (C0 * M * L) ^ (p - 1) ≤ P ^ (2 * conditioning * (p - 1)) *
      L ^ (p - 1) * (1 + Real.log T) ^ ((m : ℝ) * (p - 1)) := by
  have hPpos : 0 < P := by linarith
  have hpow : 0 ≤ P ^ conditioning := Real.rpow_nonneg hPpos.le _
  have hlog : 0 ≤ 1 + Real.log T := by
    have := Real.log_nonneg (by linarith : 1 ≤ T)
    linarith
  have hle₁ : C0 * M ≤ P ^ conditioning * (P ^ conditioning * (1 + Real.log T) ^ m) :=
    mul_le_mul hC hcount hM hpow
  have hle : C0 * M * L ≤
      (P ^ conditioning * P ^ conditioning) * L * (1 + Real.log T) ^ m := by
    calc
      _ ≤ (P ^ conditioning * (P ^ conditioning * (1 + Real.log T) ^ m)) * L :=
        mul_le_mul_of_nonneg_right hle₁ hL
      _ = _ := by ring
  refine (Real.rpow_le_rpow (mul_nonneg (mul_nonneg hC0 hM) hL) hle (by linarith)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hL,
    ← Real.rpow_add hPpos, ← Real.rpow_natCast (1 + Real.log T) m,
    ← Real.rpow_mul hPpos.le, ← Real.rpow_mul hlog]
  rw [show (conditioning + conditioning) * (p - 1) = 2 * conditioning * (p - 1) by ring]

/-- The physical polynomial and logarithmic prefactors for the same actual
moderate-wide moment. The per-rate count M includes any permitted height
reorganization. All parameters inherited from the manuscript remain explicit. -/
theorem moderate_wide_physical_summation
    (p a conditioning : ℝ) (m : ℕ) (hpLo : 129 < p)
    (hpHi : p < 1 + (513 / 4) / (1 + eta))
    (ha : 0 < a) (ha1 : a < 1) (hc : 0 < conditioning) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ (I : Type u) (J : Type v) [Countable I] [Countable J]
        (P T M C0 Λ A : ℝ),
        2 ≤ P → 2 ≤ T → 1 ≤ M → 1 ≤ C0 → 0 ≤ Λ → 0 ≤ A →
        C0 ≤ P ^ conditioning → M ≤ P ^ conditioning * (1 + Real.log T) ^ m →
        ∀ (D : CommonRateAssignment 6 I J)
          (centers : J → PhysicalSpace) (matrices : J → Matrix (Fin 3) (Fin 3) ℝ)
          (hdet : ∀ j, (matrices j).det ≠ 0) (coeff : J → ℝ),
        (∀ j, 0 ≤ coeff j) → WideBounds D P M C0 Λ conditioning →
        (∀ (j : J) (n : ℤ) (s t : ℕ),
          coefficientMeasure 6 (normalizedBin D centers matrices hdet j (n,s,t)) ≤
            ENNReal.ofReal (P ^ conditioning * A * (2 : ℝ) ^ n *
              ((2 : ℝ) ^ s) ^ (-areaExponent) * ((2 : ℝ) ^ t) ^ (-aspectExponent))) →
        Measurable (fun F => incidenceMass D coeff (frameVolume matrices) F ^ p) ∧
        (∫⁻ F, incidenceMass D coeff (frameVolume matrices) F ^ p ∂coefficientMeasure 6) ≤
          ENNReal.ofReal (C * P ^ B * Λ ^ (p - 1) *
            (1 + Real.log T) ^ ((m : ℝ) * (p - 1)) * A) *
              ∑' j, ENNReal.ofReal (coeff j ^ p * frameVolume matrices j ^ (p - (chi 6 : ℝ))) := by
  have hp : 1 < p := by linarith
  obtain ⟨C, hC, B, hB, h⟩ :=
    moderate_wide_summation.{u,v} p a conditioning hpLo hpHi ha ha1 hc
  refine ⟨C, hC, B + 2 * conditioning * (p - 1), add_nonneg hB
    (mul_nonneg (mul_nonneg (by norm_num) hc.le) (sub_nonneg.mpr hp.le)), ?_⟩
  intro I J _ _ P T M C0 Λ A hP hT hM hC0 hΛ hA hCp hMp D centers matrices hdet coeff hcoeff hD hvol
  obtain ⟨hm, hmoment⟩ := h I J P M C0 Λ A hP hM hC0 hΛ hA
    D centers matrices hdet coeff hcoeff hD hvol
  refine ⟨hm, hmoment.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)⟩
  have hPpos : 0 < P := by linarith
  have hfactor := physical_factor p P T Λ C0 M conditioning m hp hP hT hΛ
    (by linarith) (by linarith) hCp hMp
  calc
    _ ≤ C * P ^ B * (P ^ (2 * conditioning * (p - 1)) * Λ ^ (p - 1) *
        (1 + Real.log T) ^ ((m : ℝ) * (p - 1))) * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor (by positivity)) hA
    _ = _ := by rw [Real.rpow_add hPpos]; ring

end PaperII.WideSummation
