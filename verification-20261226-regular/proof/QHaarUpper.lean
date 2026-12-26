import QAtlas
import PaperILean.RotationOrientationFrames
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic.Abel

noncomputable section
namespace PaperII.Chart
open Matrix Metric PaperI Set MeasureTheory
open scoped Matrix.L2OpNorm ENNReal

def skewParam (w : Fin 3 → ℝ) := crossMat (w 0) (w 1) (w 2)

theorem skew_rotation (w : Fin 3 → ℝ) :
    (1 - skewParam w) * rotationMatrix (rot w) = 1 + skewParam w :=
  cross_rotation (w 0) (w 1) (w 2)

theorem skew_diff (w v : Fin 3 → ℝ) :
    (1 - skewParam w) * (rotationMatrix (rot w) - rotationMatrix (rot v)) =
      (skewParam w - skewParam v) * (1 + rotationMatrix (rot v)) := by
  have h : skewParam v * (1 + rotationMatrix (rot v)) = rotationMatrix (rot v) - 1 := by
    have he := skew_rotation v
    rw [sub_mul,one_mul] at he
    rw [mul_add,mul_one]
    symm
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp he).trans (by abel))
  rw [mul_sub, skew_rotation, sub_mul, one_mul, sub_mul, h, mul_add, mul_one]
  abel

theorem chart_diff (w v : Fin 3 → ℝ) :
    (1 + rotationMatrix (rot w)) * ((skewParam w - skewParam v) * (1 + rotationMatrix (rot v))) =
    (2 : ℝ) • (rotationMatrix (rot w) - rotationMatrix (rot v)) := by
  have hu : IsUnit (1 - skewParam w) := by
    rw [Matrix.isUnit_iff_isUnit_det, skewParam, cross_det]
    exact isUnit_iff_ne_zero.mpr (posD _ _ _).ne'
  have hs : (1 - skewParam w) * (1 + rotationMatrix (rot w)) = 1 + 1 := by
    rw [mul_add, skew_rotation, mul_one]
    abel
  apply hu.mul_left_cancel
  rw [← mul_assoc, hs, add_mul, one_mul, two_smul, mul_add (1 - skewParam w), skew_diff]

theorem skew_diff_norm (w v : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : w ∈ closedBall v r) : ‖skewParam w - skewParam v‖ ≤ 3 * r := by
  have ht : ‖w - v‖ ≤ r := by simpa only [mem_closedBall,dist_eq_norm] using h
  have he (i : Fin 3) : |w i - v i| ≤ r := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (pi_norm_le_iff_of_nonneg hr).mp ht i
  have hf (i : Fin 3) : |v i - w i| ≤ r := by rw [abs_sub_comm]; exact he i
  have hg (i : Fin 3) : |-w i + v i| ≤ r := by
    rw [add_comm, ← sub_eq_add_neg]
    exact hf i
  apply matrix_opNorm_le_three_mul_entry_bound <;> try assumption
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [skewParam,crossMat,neg_sub_neg,he,hf,hg,hr]

theorem chart_diff_norm (w v : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : w ∈ closedBall v r) :
    ‖rotationMatrix (rot w) - rotationMatrix (rot v)‖ ≤ 24 * r := by
  have hs (u : Fin 3 → ℝ) : ‖1 + rotationMatrix (rot u)‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith [rotationMatrix_norm_le_three (rot u)]
  have hb : ‖(1 + rotationMatrix (rot w)) *
      ((skewParam w - skewParam v) * (1 + rotationMatrix (rot v)))‖ ≤ 4 * (3 * r * 4) := by
    refine (norm_mul_le _ _).trans (mul_le_mul (hs w) ?_ (norm_nonneg _) (by norm_num))
    exact (norm_mul_le _ _).trans (mul_le_mul (skew_diff_norm w v hr h) (hs v)
      (norm_nonneg _) (by positivity))
  rw [chart_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  linarith

theorem relative_norm (w v : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (h : w ∈ closedBall v r) :
    ‖rotationMatrix ((rot v)⁻¹ * rot w) - 1‖ ≤ 72 * r := by
  have he : rotationMatrix ((rot v)⁻¹ * rot w) - 1 =
      rotationMatrix ((rot v)⁻¹) * (rotationMatrix (rot w) - rotationMatrix (rot v)) := by
    rw [mul_sub, ← rotationMatrix_mul, ← rotationMatrix_mul, inv_mul_cancel, rotationMatrix_one]
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul (rotationMatrix_norm_le_three (rot v)⁻¹)
    (chart_diff_norm w v hr h) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

#print axioms chart_diff
#print axioms relative_norm

/-- Left translation does not change the Haar mass of a chart image. -/
theorem haar_left_rot (U : rotationGroup3) (s : Set (Fin 3 → ℝ)) :
    rotationHaarMeasure ((fun w => U * rot w) '' s) = rotationHaarMeasure (rot '' s) := by
  have h : ((fun w => U * rot w) '' s) = (fun O => U⁻¹ * O) ⁻¹' (rot '' s) := by
    ext O
    change (∃ w ∈ s, U * rot w = O) ↔ ∃ w ∈ s, rot w = U⁻¹ * O
    simp only [eq_inv_mul_iff_mul_eq]
  rw [h]
  haveI := rotationHaarMeasure_isHaarMeasure
  exact measure_preimage_mul _ _ _

/-- Reduction for upper comparison. Only sufficiently small closed balls centered at points
of the set being estimated are required. This is an outer measure inequality. -/
theorem haar_le_of_balls (s : Set (Fin 3 → ℝ)) (U : rotationGroup3)
    {C : ℝ≥0∞} (hc : C ≠ 0) (hf : C ≠ ∞)
    (hball : ∀ x ∈ s, ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      rotationHaarMeasure (rot '' closedBall x r) ≤ C * volume (closedBall x r)) :
    rotationHaarMeasure ((fun w => U * rot w) '' s) ≤ C * volume s := by
  rw [haar_left_rot, ← ENNReal.div_le_iff' hc hf]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [ENNReal.div_le_iff' hc hf]
  let f (x : Fin 3 → ℝ) := {r : ℝ |
    rotationHaarMeasure (rot '' closedBall x r) ≤ C * volume (closedBall x r)}
  have hδ : ∀ x ∈ s, ∀ δ : ℝ, 0 < δ → (f x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hd
    obtain ⟨ρ,hρ,hr⟩ := hball x hx
    obtain ⟨r,h0,h⟩ := exists_between (lt_min hρ hd)
    exact ⟨r,hr r h0 (lt_min_iff.mp h).1,h0,(lt_min_iff.mp h).2⟩
  obtain ⟨t,r,ht,_,hr,hcover,hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume
      (show (ε : ℝ≥0∞) ≠ 0 by exact_mod_cast hε.ne') f s hδ
  have hsub : rot '' s ⊆ ⋃ x ∈ t, rot '' closedBall x (r x) := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hcover hw)
    exact mem_iUnion₂.mpr ⟨x,hx,w,h,rfl⟩
  calc
    _ ≤ rotationHaarMeasure (⋃ x ∈ t, rot '' closedBall x (r x)) := measure_mono hsub
    _ ≤ ∑' x : t, rotationHaarMeasure (rot '' closedBall x (r x)) :=
      measure_biUnion_le rotationHaarMeasure ht (fun x => rot '' closedBall x (r x))
    _ ≤ ∑' x : t, C * volume (closedBall x.val (r x)) :=
      ENNReal.tsum_le_tsum (fun x => hr x x.property)
    _ = C * ∑' x : t, volume (closedBall x.val (r x)) := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_left' hsum _

#print axioms haar_left_rot
#print axioms haar_le_of_balls

def isotropic : PositiveFrame :=
  positiveDiagonalFrame (fun _ => 1) (fun _ => zero_lt_one)

theorem isotropic_mem (O : rotationGroup3) (s : ℝ) :
    O ∈ rotationNeighborhood isotropic s ↔ ‖rotationMatrix O - 1‖ < s := by
  rw [mem_rotationNeighborhood_iff]
  simp [isotropic, frameConjugate, positiveDiagonalFrame, Matrix.diagonal_one]

theorem image_ball_subset (v : Fin 3 → ℝ) (r : ℝ) (hr : 0 < r) :
    rot '' closedBall v r ⊆ rotationNeighborhoodTranslate isotropic (73*r) (rot v) := by
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨(rot v)⁻¹ * rot w, ?_, mul_inv_cancel_left _ _⟩
  rw [isotropic_mem]
  exact (relative_norm w v hr.le hw).trans_lt (by linarith)

/-- Uniform comparison with product Lebesgue volume in the three chart variables.
Only the upper inequality is used for bounding the union in II520. -/
theorem haar_le_volume :
    ∃ B : ℝ, 0 < B ∧ ∀ (U : rotationGroup3) (s : Set (Fin 3 → ℝ)),
      rotationHaarMeasure ((fun w => U * rot w) '' s) ≤ ENNReal.ofReal B * volume s := by
  haveI := rotationHaarMeasure_isProbabilityMeasure
  obtain ⟨c,C,hc,hC,h⟩ := rotationHaarMeasure_diagonal_neighborhood_bounds_real
  have hp := hc.trans_le hC
  let B := C * (73/2)^3
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,hb,fun U s => haar_le_of_balls s U (ENNReal.ofReal_pos.mpr hb).ne'
    ENNReal.ofReal_ne_top ?_⟩
  intro v _
  refine ⟨1/730,by norm_num,fun r hr hr' => ?_⟩
  have hm := measure_mono (μ := rotationHaarMeasure) (image_ball_subset v r hr)
  rw [rotationNeighborhoodTranslate_measure] at hm
  refine hm.trans ?_
  have h₁ : 0 < 73*r := by positivity
  have h₂ : 73*r < 1/10 := by linarith
  have h₃ := (h (fun _ => 1) (fun _ => zero_lt_one) le_rfl le_rfl (73*r) h₁ h₂).2
  rw [Real.volume_pi_closedBall _ hr.le, Fintype.card_fin, ← ENNReal.ofReal_mul hb.le,
    ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  change (rotationHaarMeasure (rotationNeighborhood isotropic (73*r))).toReal ≤ _
  refine h₃.trans ?_
  unfold B
  exact le_of_eq (by ring)

#print axioms image_ball_subset
#print axioms haar_le_volume

