import PaperILean.CommonNullBandReadout
import PaperILean.CommonNullPartition

/-! A measurable scale record and finite inverse-area sum over active
original-label pieces. The cap tag, when present, is the actual cap tag. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ModerateCorridor
attribute [local instance] Classical.propDecidable

noncomputable section

structure NullScale where
  L : ℝ
  W : ℝ
  dyadicL : ∃ n : ℕ, L = (2:ℝ)^n
  dyadicW : ∃ n : ℕ, W = (2:ℝ)^n
  ordered : W ≤ L

def NullScale.S (X : NullScale) : ℝ := X.L*X.W

def NullScale.K (X : NullScale) : ℝ := X.L/X.W

theorem NullScale.W_one (X : NullScale) : 1≤X.W := by
  obtain ⟨n,hn⟩ := X.dyadicW
  rw [hn]
  exact one_le_pow₀ (by norm_num)

theorem NullScale.L_one (X : NullScale) : 1≤X.L := X.W_one.trans X.ordered

theorem NullScale.S_one (X : NullScale) : 1≤X.S := one_le_mul_of_one_le_of_one_le X.L_one X.W_one

def roundedNullScale (l w : ℝ) (h : w≤l) : NullScale :=
  ⟨roundedDyadicScale l,roundedDyadicScale w,roundedDyadicScale_dyadic l,roundedDyadicScale_dyadic w,
    roundedDyadicScale_mono h⟩

def activePieces {α : Type} {ι : Type*} [DecidableEq ι] (B : JointBandTemplate α)
    (labels : Finset ι) (rep : (α → ℝ) → ι → Plane)
    (eligible : (α → ℝ) → ι → Fin B.count → Prop) (p : α → ℝ) : Finset (Fin B.count) :=
  Finset.univ.filter fun j => (originalPieces B labels rep eligible p j).Nonempty

theorem activePieces_card {α : Type} {ι : Type*} [DecidableEq ι] (B : JointBandTemplate α)
    (labels : Finset ι) (rep : (α → ℝ) → ι → Plane)
    (eligible : (α → ℝ) → ι → Fin B.count → Prop) (p : α → ℝ) :
    ((activePieces B labels rep eligible p).card : ℝ) ≤ B.count := by
  have h : (activePieces B labels rep eligible p).card ≤ B.count := by
    simpa only [activePieces,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_filter_le (s:= (Finset.univ : Finset (Fin B.count)))
        (fun j => (originalPieces B labels rep eligible p j).Nonempty))
  exact_mod_cast h

theorem activePieces_Borel {α : Type} {ι : Type*} [Countable α] [DecidableEq ι] (B : JointBandTemplate α)
    (labels : Finset ι) (rep : (α → ℝ) → ι → Plane)
    (eligible : (α → ℝ) → ι → Fin B.count → Prop)
    (hrep : ∀ i,Measurable (fun p => rep p i)) (hel : ∀ i j,MeasurableSet {p | eligible p i j})
    (j : Fin B.count) : MeasurableSet {p | j ∈ activePieces B labels rep eligible p} := by
  classical
  have hEq : {p | j ∈ activePieces B labels rep eligible p} =
      ⋃ i ∈ (labels : Set ι), {p | i ∈ originalPieces B labels rep eligible p j} := by
    ext p
    simp only [activePieces,Finset.mem_filter,Finset.mem_univ,true_and,mem_setOf_eq,mem_iUnion,Finset.mem_coe]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(originalPieces_sub_band B labels rep eligible p j hi |> Finset.mem_filter.mp).1,hi⟩
    · rintro ⟨i,_,hi⟩
      exact ⟨i,hi⟩
  rw [hEq]
  exact labels.finite_toSet.measurableSet_biUnion
    (fun i _ => originalPieces_borel B labels rep eligible hrep hel i j)

theorem activePieces_weight {α : Type} {ι : Type*} [DecidableEq ι] (B : JointBandTemplate α)
    (labels : Finset ι) (rep : (α → ℝ) → ι → Plane)
    (eligible : (α → ℝ) → ι → Fin B.count → Prop) (p : α → ℝ)
    (scales : Fin B.count → NullScale) {η : ℝ} (hη : 0<η) :
    (∑ j ∈ activePieces B labels rep eligible p, (scales j).S ^ (-η)) ≤ (B.count : ℝ) := by
  exact (inverse_area_sum _ (fun j => (scales j).L) (fun j => (scales j).W) hη
    (fun j _ => (scales j).L_one) (fun j _ => (scales j).W_one)).trans
      (activePieces_card B labels rep eligible p)

/-- The actual assigned scales can be taken with a uniform Borel rounding
rule on every branch. The cap input is the rounded I1045 common scale. -/
theorem route_scale_borel {Ω : Type*} [MeasurableSpace Ω]
    (short narrow positive : Set Ω) (hs : MeasurableSet short) (hn : MeasurableSet narrow)
    (hp : MeasurableSet positive) (m : ℝ) (H w ell h capL capW : Ω → ℝ)
    (hH : Measurable H) (hw : Measurable w) (he : Measurable ell) (hh : Measurable h)
    (hcL : Measurable capL) (hcW : Measurable capW) :
    Measurable (short.piecewise capL (positive.piecewise
      (fun u => roundedDyadicScale (max m (ell u))) (narrow.piecewise
        (fun u => roundedDyadicScale (H u)) (fun u => roundedDyadicScale (geomLength (w u) (H u) (h u)))))) ∧
    Measurable (short.piecewise capW (positive.piecewise
      (fun _ => roundedDyadicScale m) (narrow.piecewise
        (fun u => roundedDyadicScale (w u)) (fun u => roundedDyadicScale (geomWidth (w u) (H u) (h u)))))) := by
  classical
  have hL : Measurable (fun u => geomLength (w u) (H u) (h u)) := hw.max (hH.max (hh.mul hH))
  have hW : Measurable (fun u => geomWidth (w u) (H u) (h u)) := (hw.mul hH).div hL
  exact ⟨hcL.piecewise hs ((roundedDyadicScale_measurable.comp (measurable_const.max he)).piecewise hp
      ((roundedDyadicScale_measurable.comp hH).piecewise hn (roundedDyadicScale_measurable.comp hL))),
    hcW.piecewise hs (measurable_const.piecewise hp ((roundedDyadicScale_measurable.comp hw).piecewise hn
      (roundedDyadicScale_measurable.comp hW)))⟩

end

end PaperI.CommonNullAssignment
