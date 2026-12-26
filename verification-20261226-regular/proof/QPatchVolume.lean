import QFiber
import QVolumeDef
import PatchConclusion

/-! S506–525 in the II520 application. We cover by measurable good-minor sets.
The same point may be in several sets, which only enlarges an upper bound. -/
noncomputable section
namespace PaperII.Chart
open PaperI PaperII.Regular Area MeasureTheory
open scoped ENNReal

theorem patch_volume_of_fiber {N : ℕ} (hN : 0 < N) (hb : BezoutSix N) : PatchVolume := by
  classical
  let R := Fin 6 ↪ Out
  letI : Fintype R := Fintype.ofFinite R
  refine ⟨((Fintype.card R : ℝ) + 1) * (N : ℝ),by positivity,?_⟩
  intro F A E U t w V κ ht _ hv hk hw h
  let f := fun r : R => sixMap F A E U r
  let s := fun r : R => t ∩ {x | κ ≤ |detAt (f r) x|}
  have hf (r : R) : ContDiff ℝ 1 (f r) := patch_project_smooth F A E U r
  have cov : t ⊆ ⋃ r, s r := by
    intro a ha
    obtain ⟨r,hr⟩ := (h a ha).2
    exact Set.mem_iUnion.mpr ⟨r,ha,hr⟩
  have meas (r : R) : MeasurableSet (s r) := by
    have hd : Continuous (detAt (f r)) :=
      ContinuousLinearMap.continuous_det.comp ((hf r).continuous_fderiv le_rfl)
    exact ht.inter (isClosed_le continuous_const hd.abs).measurableSet
  have image (r : R) : Set.MapsTo (f r) (s r) (rowBox w r) := by
    intro x hx
    exact ⟨fun i => (abs_le.mp ((h x hx.1).1 (r i))).1,
      fun i => (abs_le.mp ((h x hx.1).1 (r i))).2⟩
  have single (r : R) : volume (s r) ≤ ENNReal.ofReal ((N : ℝ) * V / κ) := by
    rw [ENNReal.ofReal_div_of_pos hk,ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr hk).ne') (Or.inl ENNReal.ofReal_ne_top),mul_comm,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    exact (volume_bound (hf r) (meas r) hk (fun _ hx => hx.2)
      (six_fibers hb F A E U r (hf r)) (image r)).trans
      (mul_le_mul_of_nonneg_left (hw r) (zero_le _))
  calc
    volume t ≤ ∑' r, volume (s r) := (measure_mono cov).trans (measure_iUnion_le _)
    _ ≤ ∑' _r : R, ENNReal.ofReal ((N : ℝ) * V / κ) := ENNReal.tsum_le_tsum single
    _ = ENNReal.ofReal (Fintype.card R * ((N : ℝ) * V / κ)) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc,← mul_assoc]
      gcongr
      linarith

#print axioms patch_volume_of_fiber
