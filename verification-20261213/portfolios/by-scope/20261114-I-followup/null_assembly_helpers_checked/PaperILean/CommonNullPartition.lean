import PaperILean.CommonNullRoutes
import PaperILean.ShortProjectionCapsWhole
import Mathlib.MeasureTheory.Integral.Prod

/-! The original-index partition and the inverse-area sum are stated on the
actual common band cells, including different indices at coincident centers. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands

noncomputable section

def originalPieces {α : Type} {ι : Type*} [DecidableEq ι] (B : JointBandTemplate α)
    (labels : Finset ι) (representative : (α → ℝ) → ι → Plane)
    (eligible : (α → ℝ) → ι → Fin B.count → Prop) (p : α → ℝ) (j : Fin B.count) : Finset ι := by
  classical
  exact labels.filter fun i => FirstEligible Fin.val
    (fun q i k => eligible q i k ∧ representative q i ∈ B.piece q k) p i j

theorem originalPieces_membership {α : Type} {ι : Type*} [DecidableEq ι]
    (B : JointBandTemplate α) (labels : Finset ι) (representative : (α → ℝ) → ι → Plane)
    (eligible : (α → ℝ) → ι → Fin B.count → Prop) (p : α → ℝ)
    (h : ∀ i ∈ labels, ∃ j, eligible p i j ∧ representative p i ∈ B.piece p j) (i : ι) :
    i ∈ labels ↔ ∃! j : Fin B.count, i ∈ originalPieces B labels representative eligible p j := by
  classical
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := firstEligible_exists (eligible :=
      fun q i k => eligible q i k ∧ representative q i ∈ B.piece q k) Fin.val (h i hi)
    refine ⟨j,Finset.mem_filter.mpr ⟨hi,hj⟩,?_⟩
    intro k hk
    exact firstEligible_unique Fin.val_injective (Finset.mem_filter.mp hk).2 hj
  · rintro ⟨_,hi,_⟩
    exact (Finset.mem_filter.mp hi).1

theorem originalPieces_sub_band {α : Type} {ι : Type*} [DecidableEq ι]
    (B : JointBandTemplate α) (labels : Finset ι) (representative : (α → ℝ) → ι → Plane)
    (eligible : (α → ℝ) → ι → Fin B.count → Prop) (p : α → ℝ) (j : Fin B.count) :
    originalPieces B labels representative eligible p j ⊆
      AssignedBandLabels labels (representative p) (B.piece p j) := by
  classical
  intro i hi
  obtain ⟨hlabel,heligible⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hlabel,heligible.1.2⟩

theorem joint_band_membership_borel {α : Type} [Countable α] (B : JointBandTemplate α)
    (j : Fin B.count) : MeasurableSet {x : (α → ℝ) × Plane | x.2 ∈ B.piece x.1 j} := by
  let f (x : (α → ℝ) × Plane) :=
    Sum.elim (Sum.elim (Sum.elim x.1 (B.thresholds j)) (fun _ : Unit => x.2.2))
      (fun _ : Unit => x.2.1)
  have hf : Measurable f := by
    apply measurable_pi_lambda
    rintro (((i | i) | i) | i)
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact measurable_const
    · exact measurable_snd.comp measurable_snd
    · exact measurable_fst.comp measurable_snd
  have hj : MeasurableSet (B.joint j) := by
    simpa only [← BorelSpace.measurable_eq] using B.jointly_borel j
  exact hf hj

theorem originalPieces_borel {α : Type} {ι : Type*} [Countable α] [DecidableEq ι]
    (B : JointBandTemplate α) (labels : Finset ι) (representative : (α → ℝ) → ι → Plane)
    (eligible : (α → ℝ) → ι → Fin B.count → Prop)
    (hrep : ∀ i, Measurable (fun p => representative p i))
    (hel : ∀ i j, MeasurableSet {p | eligible p i j}) (i : ι) (j : Fin B.count) :
    MeasurableSet {p | i ∈ originalPieces B labels representative eligible p j} := by
  classical
  have hcell (i : ι) (j : Fin B.count) :
      MeasurableSet {p | representative p i ∈ B.piece p j} :=
    (measurable_id.prodMk (hrep i)) (joint_band_membership_borel B j)
  have hf := measurableSet_firstEligible (↑) (fun p i j => eligible p i j ∧ representative p i ∈ B.piece p j)
    (fun i j => (hel i j).inter (hcell i j)) i j
  by_cases hi : i ∈ labels
  · simpa only [originalPieces,Finset.mem_filter,hi,true_and] using hf
  · have he : {p | i ∈ originalPieces B labels representative eligible p j} = ∅ := by
      ext p
      simp only [mem_setOf_eq,originalPieces,Finset.mem_filter,hi,false_and,mem_empty_iff_false]
    rw [he]
    exact MeasurableSet.empty

theorem inverse_area_sum {ι : Type*} (pieces : Finset ι) (L W : ι → ℝ) {η : ℝ}
    (hη : 0 < η) (hL : ∀ i ∈ pieces, 1 ≤ L i) (hW : ∀ i ∈ pieces, 1 ≤ W i) :
    (∑ i ∈ pieces, (L i * W i) ^ (-η)) ≤ (pieces.card : ℝ) := by
  calc
    _ ≤ ∑ _ ∈ pieces, (1 : ℝ) := by
      exact Finset.sum_le_sum fun i hi => Real.rpow_le_one_of_one_le_of_nonpos
        (one_le_mul_of_one_le_of_one_le (hL i hi) (hW i hi)) (neg_nonpos.mpr hη.le)
    _ = _ := by simp

/-- The flux is jointly Borel for variable Borel endpoints and a jointly
Borel actual residual. Only the longest scale uses this integral. -/
theorem flux_borel {α : Type*} [MeasurableSpace α]
    (a b : α → ℝ) (ha : Measurable a) (hb : Measurable b)
    (residual : α → ℝ → ℝ) (hres : Measurable (fun x : α × ℝ => residual x.1 x.2))
    (hab : ∀ x, a x ≤ b x) : Measurable (fun x => flux (residual x) (a x) (b x)) := by
  let s : Set (α × ℝ) := {x | a x.1 < x.2 ∧ x.2 ≤ b x.1}
  have hs : MeasurableSet s := (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hb.comp measurable_fst))
  let F : α × ℝ → ℝ := s.indicator (fun x => |residual x.1 x.2|)
  have hF : Measurable F := (continuous_abs.measurable.comp hres).indicator hs
  have hm := hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
  have he : (fun x => ∫ y, F (x,y)) = fun x => flux (residual x) (a x) (b x) := by
    funext x
    have hInd : (fun z => F (x,z)) = (Ioc (a x) (b x)).indicator (fun z => |residual x z|) := by
      funext z
      by_cases hz : z ∈ Ioc (a x) (b x)
      · rw [show F (x,z) = |residual x z| from indicator_of_mem (show (x,z)∈s from hz) _,
            indicator_of_mem hz]
      · rw [show F (x,z) = 0 from indicator_of_not_mem (show (x,z)∉s from hz) _, indicator_of_not_mem hz]
    rw [hInd,integral_indicator measurableSet_Ioc,flux,intervalIntegral.integral_of_le (hab x)]
  rw [← he]
  exact hm.measurable

/-- The last scale bound at I1216 for the elementary RQ coordinate estimate.
The earlier coordinate normalization picks a permitted window with this bound. -/
theorem rq_window_log_bound {P T D : ℝ} {C : ℕ} (hP : 2 ≤ P) (hT : 2 ≤ T)
    (hD : 1 ≤ D) (hCoord : T ≤ P^C*D) :
    Real.log T ≤ (C+1 : ℝ)*(1+Real.log P+Real.log D) := by
  have hp : 0 < P := by linarith
  have hD₀ : 0 < D := by linarith
  have hTp : 0 < T := by linarith
  have h := Real.log_le_log hTp hCoord
  rw [Real.log_mul (pow_ne_zero _ hp.ne') hD₀.ne',Real.log_pow] at h
  have hP₀ : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hδ₀ : 0 ≤ Real.log D := Real.log_nonneg hD
  have hC : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
  nlinarith only [h,hP₀,hδ₀,mul_nonneg hC hδ₀,hC]

end

end PaperI.CommonNullAssignment
