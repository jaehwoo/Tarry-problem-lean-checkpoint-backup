import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! One lower determinant and the cardinality of the actual preimages suffice
for a volume upper bound. Countable local charts carry no multiplicity loss. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology Function

namespace PaperI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- In finite dimension a nonzero derivative gives a genuine injective neighborhood. -/
theorem local_injective_of_nonzero_det {T : E → E} {x : E}
    (hdiff : ContDiffAt ℝ 1 T x) (hdet : (fderiv ℝ T x).det ≠ 0) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ InjOn T U := by
  classical
  let D := fderiv ℝ T x
  let b := Module.Free.chooseBasis ℝ E
  have hd : IsUnit (LinearMap.toMatrix b b D.toLinearMap).det := by
    rw [LinearMap.det_toMatrix]
    exact isUnit_iff_ne_zero.mpr hdet
  let L : E ≃L[ℝ] E := (LinearEquiv.ofIsUnitDet hd).toContinuousLinearEquiv
  have hL : L.toContinuousLinearMap = D := by
    ext v
    rfl
  have hder : HasStrictFDerivAt T L.toContinuousLinearMap x := by
    rw [hL]
    exact hdiff.hasStrictFDerivAt (by simp)
  let U := hder.toPartialHomeomorph T
  refine ⟨U.source, U.open_source, hder.mem_toPartialHomeomorph_source, ?_⟩
  simpa only [U, HasStrictFDerivAt.toPartialHomeomorph_coe] using U.injOn

theorem measurable_injective_partition {T : E → E} {S : Set E}
    (hS : MeasurableSet S)
    (hLocal : ∀ x ∈ S, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ InjOn T U) :
    ∃ R : ℕ → Set E, (∀ n, MeasurableSet (R n)) ∧
      Pairwise (Disjoint on R) ∧ (⋃ n, R n) = S ∧ (∀ n, InjOn T (R n)) := by
  classical
  letI : SecondCountableTopology E := by
    let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
      (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv
    exact e.symm.toHomeomorph.secondCountableTopology
  by_cases hs : S.Nonempty
  · choose U ho hm hi using fun x : S => hLocal x x.property
    obtain ⟨K, hk, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
    have hscover : S ⊆ ⋃ x ∈ K, U x := by
      rw [hcover]
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hm _⟩
    have hkne : K.Nonempty := by
      obtain ⟨x, hx⟩ := hs
      obtain ⟨i, hix⟩ := Set.mem_iUnion.mp (hscover hx)
      exact ⟨i, (Set.mem_iUnion.mp hix).choose⟩
    obtain ⟨f, hf⟩ := hk.exists_surjective hkne
    let V : ℕ → Set E := fun n => U (f n)
    have hvs : S ⊆ ⋃ n, V n := by
      intro x hx
      obtain ⟨i, hi'⟩ := Set.mem_iUnion.mp (hscover hx)
      obtain ⟨hik, hix⟩ := Set.mem_iUnion.mp hi'
      obtain ⟨n, hn⟩ := hf ⟨i, hik⟩
      exact Set.mem_iUnion.mpr ⟨n, by simpa only [V, hn] using hix⟩
    let R : ℕ → Set E := fun n => S ∩ disjointed V n
    refine ⟨R, fun n => hS.inter ?_, ?_, ?_, fun n => (hi (f n)).mono ?_⟩
    · exact MeasurableSet.disjointed (fun i => (ho (f i)).measurableSet) n
    · exact pairwise_disjoint_mono (disjoint_disjointed V) fun _ => inter_subset_right
    · change (⋃ n, S ∩ disjointed V n) = S
      rw [← inter_iUnion, iUnion_disjointed, inter_eq_left.mpr hvs]
    · exact inter_subset_right.trans (disjointed_subset V n)
  · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, ?_, by simp [he], fun _ => injOn_empty _⟩
    intro i j _
    simp

/-- Quantitative area estimate with the original finite fiber bound. -/
theorem measure_preimage_le_of_det_and_multiplicity (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {T : E → E} {S Q : Set E} (hS : MeasurableSet S) (hQ : MeasurableSet Q)
    (himage : T '' S ⊆ Q) (hD : ∀ x ∈ S, ContDiffAt ℝ 1 T x)
    {δ : ℝ} (hδ : 0 < δ) (hdet : ∀ x ∈ S, δ ≤ |(fderiv ℝ T x).det|)
    (M : ℕ) (hM : ∀ y : E, (S ∩ T ⁻¹' {y}).encard ≤ M) :
    μ S ≤ ENNReal.ofReal δ⁻¹ * M * μ Q := by
  classical
  have hl x (hx : x ∈ S) : (fderiv ℝ T x).det ≠ 0 :=
    abs_ne_zero.mp ((hδ.trans_le (hdet x hx)).ne')
  obtain ⟨R, hR, hdis, hcover, hi⟩ := measurable_injective_partition hS
    (fun x hx => local_injective_of_nonzero_det (hD x hx) (hl x hx))
  have hsub n : R n ⊆ S := hcover ▸ subset_iUnion R n
  let B n := T '' R n
  have hder n x (hx : x ∈ R n) :
      HasFDerivWithinAt T (fderiv ℝ T x) (R n) x :=
    ((hD x (hsub n hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hB n : MeasurableSet (B n) :=
    measurable_image_of_fderivWithin (hR n) (hder n) (hi n)
  have hchange n : (∫⁻ x in R n, ENNReal.ofReal |(fderiv ℝ T x).det| ∂μ) = μ (B n) :=
    lintegral_abs_det_fderiv_eq_addHaar_image μ (hR n) (hder n) (hi n)
  have hfiber (y : E) : ({n : ℕ | y ∈ B n} : Set ℕ).encard ≤
      (S ∩ T ⁻¹' {y}).encard := by
    let W : Set ℕ := {n | y ∈ B n}
    have hw (n : W) : ∃ x, x ∈ R n.val ∧ T x = y := n.property
    let x (n : W) := (hw n).choose
    have hx (n : W) : x n ∈ R n.val ∧ T (x n) = y := (hw n).choose_spec
    have hInj : Function.Injective x := by
      intro n m he
      apply Subtype.ext
      by_contra hne
      have hd := Set.disjoint_left.mp (hdis hne)
      exact hd (hx n).1 (he ▸ (hx m).1)
    have he : (range x).encard = W.encard := by
      rw [← image_univ, hInj.encard_image, encard_univ_coe]
    rw [← he]
    apply Set.encard_le_encard
    rintro _ ⟨i, rfl⟩
    exact ⟨hsub i.val (hx i).1, (hx i).2⟩
  have hcount (y : E) : (∑' n, (B n).indicator (fun _ => (1 : ℝ≥0∞)) y) ≤
      Q.indicator (fun _ => (M : ℝ≥0∞)) y := by
    by_cases hy : y ∈ Q
    · rw [Set.indicator_of_mem hy]
      have he : (fun n => (B n).indicator (fun _ => (1 : ℝ≥0∞)) y) =
          ({n : ℕ | y ∈ B n} : Set ℕ).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext n
        by_cases hn : y ∈ B n <;> simp [hn]
      rw [he, ← tsum_subtype, ENNReal.tsum_set_one]
      exact_mod_cast (hfiber y).trans (hM y)
    · rw [Set.indicator_of_not_mem hy]
      have hh n : y ∉ B n := fun h => hy (himage
        (Set.image_subset T (hsub n) h))
      simp [hh]
  have hsum : (∑' n, μ (B n)) ≤ M * μ Q := by
    let g (n : ℕ) := (B n).indicator (fun _ : E => (1 : ℝ≥0∞))
    have hg (n : ℕ) : Measurable (g n) := measurable_const.indicator (hB n)
    calc
      (∑' n, μ (B n)) = ∑' n, ∫⁻ x, g n x ∂μ := by
        apply tsum_congr
        intro n
        exact (lintegral_indicator_one (hB n)).symm
      _ = ∫⁻ x, ∑' n, g n x ∂μ := (lintegral_tsum fun n => (hg n).aemeasurable).symm
      _ ≤ _ := (lintegral_mono hcount).trans_eq (lintegral_indicator_const hQ M)
  have hint : ENNReal.ofReal δ * μ S ≤ M * μ Q := by
    calc
      ENNReal.ofReal δ * μ S = ∫⁻ _ in S, ENNReal.ofReal δ ∂μ :=
        (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in S, ENNReal.ofReal |(fderiv ℝ T x).det| ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with x hx
        exact ENNReal.ofReal_le_ofReal (hdet x hx)
      _ = ∑' n, μ (B n) := by
        simp_rw [← hchange]
        conv_lhs => rw [← hcover]
        exact lintegral_iUnion hR hdis _
      _ ≤ M * μ Q := hsum
  have hn : ENNReal.ofReal δ ≠ 0 := by simp [hδ]
  have hu : ENNReal.ofReal δ ≠ ∞ := ENNReal.ofReal_ne_top
  have hh : μ S ≤ (M : ℝ≥0∞) * μ Q / ENNReal.ofReal δ :=
    (ENNReal.le_div_iff_mul_le (Or.inl hn) (Or.inl hu)).2
      ((mul_comm (μ S) _).le.trans hint)
  simpa [div_eq_mul_inv, ENNReal.ofReal_inv_of_pos hδ, mul_comm, mul_assoc, mul_left_comm]
    using hh

end PaperI
