import PaperILean.CoefficientAnnulusVolume
import PaperILean.OriginalMassWeights
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import RecoveredWindow
import TailFrame

/-! II527–550. Every index has a fixed weight, one fine shape and one radius bin.
The sets of coefficients may make arbitrary measurable restrictions. -/
open PaperI MeasureTheory
noncomputable section
open scoped Classical
namespace PaperII.DifferentialWeight
variable {ι β X : Type*}

/-- II531, with the measurable subclass in place of the full selector. -/
def mass (J : Finset ι) (ω : ι → ℝ) (E : ι → Set X) (x : X) : ℝ :=
  ∑ i ∈ J, (E i).indicator (fun _ => ω i) x

theorem mass_nonneg (J : Finset ι) {ω : ι → ℝ} (E : ι → Set X) (x : X)
    (hw : ∀ i ∈ J, 0 ≤ ω i) : 0 ≤ mass J ω E x := by
  apply Finset.sum_nonneg
  intro i hi
  by_cases h : x ∈ E i
  · simpa only [Set.indicator_of_mem h] using hw i hi
  · simp [h]

/-- Each block represents a pair (fine shape, radius bin). -/
def active (J : Finset ι) (bin : ι → β) (E : ι → Set X) (x : X) (b : β) : Finset ι := by
  classical
  exact J.filter fun i => bin i = b ∧ x ∈ E i

theorem one_bin (J : Finset ι) (bin : ι → β) (E : ι → Set X) (x : X)
    (b : β) {ω : ι → ℝ} {B U : ℝ} (hb : 0 ≤ B) (hw : ∀ i ∈ J, ω i ≤ B)
    (hc : ((active J bin E x b).card : ℝ) ≤ U) :
    (∑ i ∈ J.filter (fun i => bin i = b), (E i).indicator (fun _ => ω i) x) ≤ U * B := by
  classical
  have he : (∑ i ∈ J.filter (fun i => bin i = b), (E i).indicator (fun _ => ω i) x)
      = ∑ i ∈ active J bin E x b, ω i := by
    rw [active, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x ∈ E i <;> simp [h]
  rw [he]
  calc
    _ ≤ ∑ _i ∈ active J bin E x b, B := by
      refine Finset.sum_le_sum (fun i hi => hw i ?_)
      exact (Finset.mem_filter.mp hi).1
    _ = ((active J bin E x b).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hb

def perBin (C c θ r H σ : ℝ) := C * ((c*θ*r)^6)⁻¹ * H^9 * (σ^12)⁻¹
def cap (C T θ r H σ : ℝ) := C * T * (θ^9)⁻¹ * (r^6)⁻¹ * H^9 * (σ^12)⁻¹
def factor (B Cmesh Creg c : ℝ) := B * Cmesh * Creg * (c^6)⁻¹

theorem exact_powers (B Cmesh Creg c T θ r H σ : ℝ) :
    Cmesh * T * (θ^3)⁻¹ * (perBin Creg c θ r H σ * B) =
    cap (factor B Cmesh Creg c) T θ r H σ := by
  simp only [perBin, cap, factor, mul_pow, mul_inv_rev, ← inv_pow]
  ring

/-- II543 from II511 with a₀ = c θ r_min. -/
theorem pointwise [Fintype β] (J : Finset ι) (bin : ι → β)
    (E : ι → Set X) (x : X) {ω : ι → ℝ} {B Cmesh Creg c T θ r H σ : ℝ}
    (hb : 0 ≤ B) (hw : ∀ i ∈ J, ω i ≤ B)
    (hreg : 0 ≤ Creg) (hH : 1 ≤ H)
    (hmesh : (Fintype.card β : ℝ) ≤ Cmesh * T * (θ^3)⁻¹)
    (hc : ∀ b, ((active J bin E x b).card : ℝ) ≤ perBin Creg c θ r H σ) :
    mass J ω E x ≤ cap (factor B Cmesh Creg c) T θ r H σ := by
  classical
  let U := perBin Creg c θ r H σ
  rw [← exact_powers]
  have hu : 0 ≤ U := by
    have hH' := zero_le_one.trans hH
    dsimp [U, perBin]
    positivity
  calc
    _ = ∑ b, ∑ i ∈ J.filter (fun i => bin i = b), (E i).indicator (fun _ => ω i) x :=
      (Finset.sum_fiberwise J bin (fun i => (E i).indicator (fun _ => ω i) x)).symm
    _ ≤ ∑ _b : β, U * B :=
      Finset.sum_le_sum (fun b _ => one_bin J bin E x b hb hw (hc b))
    _ = (Fintype.card β : ℝ) * (U * B) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmesh (mul_nonneg hu hb)

#print axioms pointwise
end PaperII.DifferentialWeight
end

open PaperI MeasureTheory
open scoped ENNReal
noncomputable section
namespace PaperII.DifferentialWeight
variable {ι X : Type*} [MeasurableSpace X]

theorem power_bound {w P p : ℝ} (hw : 0 ≤ w) (hp : 1 ≤ p) (h : w ≤ P) :
    w ^ p ≤ P ^ (p-1) * w := by
  have he : w ^ p = w ^ (p-1) * w := by
    have hx := Real.rpow_add_of_nonneg hw (sub_nonneg.mpr hp) zero_le_one
    rw [sub_add_cancel, Real.rpow_one] at hx
    exact hx
  rw [he]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw h (sub_nonneg.mpr hp)) hw

/-- No independence among selectors is assumed. The first-moment input
    is the separate volume of each individual window. -/
theorem selector_moment (μ : Measure X) (J : Finset ι) (ω d : ι → ℝ)
    (E : ι → Set X) {P L p : ℝ} (hp : 1 ≤ p) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hw : ∀ i ∈ J, 0 ≤ ω i) (hd : ∀ i ∈ J, 0 ≤ d i)
    (hm : ∀ i ∈ J, MeasurableSet (E i))
    (hwindows : ∀ i ∈ J, μ (E i) ≤ ENNReal.ofReal (L * d i))
    (hcap : ∀ x, mass J ω E x ≤ P) :
    Integrable (fun x => mass J ω E x ^ p) μ ∧
    (∫ x, mass J ω E x ^ p ∂μ) ≤ P ^ (p-1) * L * ∑ i ∈ J, ω i * d i := by
  have hi : ∀ i ∈ J, Integrable ((E i).indicator (fun _ => ω i)) μ := by
    intro i h
    exact (integrable_indicator_iff (hm i h)).mpr (integrableOn_const.mpr
      (Or.inr ((hwindows i h).trans_lt ENNReal.ofReal_lt_top)))
  have hsum : Integrable (mass J ω E) μ := integrable_finset_sum J hi
  have hmeas : Measurable (mass J ω E) :=
    Finset.measurable_sum J fun i h => measurable_const.indicator (hm i h)
  have hfirst : (∫ x, mass J ω E x ∂μ) ≤ L * ∑ i ∈ J, ω i * d i := by
    unfold mass
    rw [integral_finset_sum J hi, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i h
    rw [integral_indicator_const _ (hm i h), smul_eq_mul]
    have hr : μ.real (E i) ≤ L * d i := by
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hwindows i h)
      rw [ENNReal.toReal_ofReal (mul_nonneg hL (hd i h))] at he
      exact he
    exact (mul_le_mul_of_nonneg_right hr (hw i h)).trans_eq (by ring)
  have hmaj := hsum.const_mul (P ^ (p-1))
  have hpt : ∀ x, mass J ω E x ^ p ≤ P ^ (p-1) * mass J ω E x :=
    fun x => power_bound (mass_nonneg J E x hw) hp (hcap x)
  have hip : Integrable (fun x => mass J ω E x ^ p) μ := by
    apply hmaj.mono' ((hmeas.pow_const p).aestronglyMeasurable)
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (mass_nonneg J E x hw) _)]
    exact hpt x
  refine ⟨hip, (integral_mono hip hmaj hpt).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hfirst (Real.rpow_nonneg hP _)

#print axioms selector_moment
end PaperII.DifferentialWeight
end

/-! Paper II, II535–547, proof II549–551. The hypothesis on the active
    cardinality in each (fine shape, radius) bin is exactly the outstanding
    estimate II511 applied at a₀=c θ r_min. No upper bound on the total
    selected count, weighted incidence or its moments is assumed. -/
open PaperI MeasureTheory
open scoped ENNReal
noncomputable section
namespace PaperII.DifferentialWeight

/-- II170–174 for any measurable restriction, via the original norm proof. -/
theorem cubic_window (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : PhysicalSpace) (B : PositiveFrame) (H R : ℝ),
      1 ≤ H → ∀ E : Set (CoefficientSpace 3),
      (∀ P ∈ E, linearJetEuclideanNorm P c B.val ≤ H ∧
        jetTensorHSNorm P c B.val 2 + jetTensorHSNorm P c B.val 3 ≤ M) →
      ((coefficientMeasure 3).restrict (coefficientAnnulus 3 R)) E ≤
        ENNReal.ofReal (C * H^3 * (B.val.det^15)⁻¹) := by
  obtain ⟨C,hC,hb⟩ := affineJet_window_volume_original_norm_route 3 (by decide) M
  refine ⟨C, hC, ?_⟩
  intro c B H R hH E hE
  have hsub : E ⊆ affineJetWindow 3 c B.val H M := by
    intro P hP
    obtain ⟨hl,hm⟩ := hE P hP
    exact ⟨hl,(AdaptiveTail.total_eq P c B).trans_le hm⟩
  have hx := hb c B.val B.property.ne' H hH
  have he : chi 3 = 15 := by decide
  rw [abs_of_pos B.property, Real.rpow_neg B.property.le, Real.rpow_natCast, he] at hx
  exact (Measure.restrict_le_self E).trans ((measure_mono hsub).trans hx)

structure Label where
  c : PhysicalSpace
  B : PositiveFrame
  ρ : ℝ
  φ : PhysicalSpace → ℝ

def Label.weight (j : Label) (a : PhysicalSpace → ℂ) (C : ℝ) :=
  affineMassWeight C a j.φ j.c j.ρ j.B

def Label.density (j : Label) := (j.B.val.det^15)⁻¹

def weightBound (C A L : ℝ) := C * A * L^3 * volume.real physicalUnitBall

structure Bump (L : ℝ) (j : Label) : Prop where
  pos : 0 < j.ρ
  upper : j.ρ ≤ 1
  range : ∀ u, 0 ≤ j.φ u ∧ j.φ u ≤ 1
  support : tsupport j.φ ⊆ {u | physicalEuclideanNorm u < L}

theorem weight_bound {C A L : ℝ} {a : PhysicalSpace → ℂ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (ha : ∀ x, ‖a x‖ ≤ A) (hL : 0 < L)
    {j : Label} (h : Bump L j) :
    0 ≤ j.weight a C ∧ j.weight a C ≤ weightBound C A L := by
  have hb : 0 ≤ weightBound C A L := by
    unfold weightBound
    positivity
  refine ⟨affineMassWeight_nonneg C hC a j.φ (fun u => (h.range u).1) j.c j.ρ j.B, ?_⟩
  exact (affineMassWeight_le_volume C hC a A ha j.φ h.range L hL h.support
    j.c j.ρ h.pos j.B).trans (mul_le_of_le_one_right hb (pow_le_one₀ h.pos.le h.upper))

variable {ι β : Type*}

def Z (J : Finset ι) (j : ι → Label) (a : PhysicalSpace → ℂ) (C : ℝ) :=
  ∑ i ∈ J, (j i).weight a C * (j i).density

/-- Uniformity precedes the family, selectors, scale, and real exponent p.
The selector sets may include restriction to the original coefficient annulus. -/
theorem weighted_consequence (M : ℝ) :
    ∃ Cwin : ℝ, 0 ≤ Cwin ∧
      ∀ {ι β : Type*} [Fintype β]
        (J : Finset ι) (bin : ι → β) (j : ι → Label) (a : PhysicalSpace → ℂ)
        (E : ι → Set (CoefficientSpace 3)) (C A L Cmesh Creg c T θ r H σ R p : ℝ),
      0 ≤ C → 0 ≤ A → (∀ x, ‖a x‖ ≤ A) → 0 < L →
      (∀ i ∈ J, Bump L (j i)) →
      0 ≤ Cmesh → 0 ≤ Creg → 0 < c → 0 ≤ T → 0 < θ → 0 < r →
      1 ≤ H → 0 < σ → 1 ≤ p →
      (Fintype.card β : ℝ) ≤ Cmesh * T * (θ^3)⁻¹ →
      (∀ i ∈ J, MeasurableSet (E i)) →
      (∀ i ∈ J, ∀ P ∈ E i, linearJetEuclideanNorm P (j i).c (j i).B.val ≤ H ∧
        jetTensorHSNorm P (j i).c (j i).B.val 2 + jetTensorHSNorm P (j i).c (j i).B.val 3 ≤ M) →
      (∀ P b, ((active J bin E P b).card : ℝ) ≤ perBin Creg c θ r H σ) →
      let Ω := fun i => (j i).weight a C
      let U := cap (factor (weightBound C A L) Cmesh Creg c) T θ r H σ
      (∀ P, mass J Ω E P ≤ U) ∧
      IntegrableOn (fun P => mass J Ω E P ^ p) (coefficientAnnulus 3 R) (coefficientMeasure 3) ∧
      (∫ P in coefficientAnnulus 3 R, mass J Ω E P ^ p ∂coefficientMeasure 3) ≤
        U ^ (p-1) * (Cwin * H^3) * Z J j a C := by
  obtain ⟨Cwin,hCwin,hw⟩ := cubic_window M
  refine ⟨Cwin,hCwin,?_⟩
  intro ι β _ J bin j a E C A L Cmesh Creg c T θ r H σ R p hC hA ha hL hφ
    hmesh hreg hc hT hθ hr hH hσ hp hcard hmeas hlin hcount
  let Ω := fun i => (j i).weight a C
  let B := weightBound C A L
  let U := cap (factor B Cmesh Creg c) T θ r H σ
  have hh := zero_lt_one.trans_le hH
  have hB : 0 ≤ B := by unfold B weightBound; positivity
  have hU : 0 ≤ U := by unfold U cap factor; positivity
  have hω : ∀ i ∈ J, 0 ≤ Ω i ∧ Ω i ≤ B := fun i hi => weight_bound hC hA ha hL (hφ i hi)
  have hcap : ∀ P, mass J Ω E P ≤ U :=
    fun P => pointwise J bin E P hB (fun i hi => (hω i hi).2) hreg hH hcard (hcount P)
  refine ⟨hcap, ?_⟩
  exact selector_moment ((coefficientMeasure 3).restrict (coefficientAnnulus 3 R))
    J Ω (fun i => (j i).density) E hp hU (mul_nonneg hCwin (pow_nonneg hh.le 3))
    (fun i hi => (hω i hi).1)
    (fun i _ => inv_nonneg.mpr (pow_nonneg (j i).B.property.le 15)) hmeas
    (fun i hi => hw (j i).c (j i).B H R hH (E i) (hlin i hi)) hcap

#print axioms cubic_window
#print axioms weight_bound
#print axioms weighted_consequence
#check weighted_consequence
end PaperII.DifferentialWeight
end

