import ShellBinary
import ClockTail
import Mathlib.MeasureTheory.Function.Floor

open Set RegularIntervalPreparation
namespace PaperI.ShellBinary

def piece (L t : ℝ) (s j : ℕ) : Prop :=
  block (plan ⌊L⌋₊) 0 s j ∧ (s : ℝ) < t ∧ t ≤ (s : ℝ) + 2^j

theorem clock_partition {L : ℝ} (hL : 0 ≤ L) :
    (⌊L⌋₊ : ℝ) ≤ L ∧ L < (⌊L⌋₊ : ℝ) + 1 ∧
    (∀ s u j, block (plan ⌊L⌋₊) 0 s j → block (plan ⌊L⌋₊) 0 u j → s = u) ∧
    (∀ s j, block (plan ⌊L⌋₊) 0 s j → (s : ℝ) + 2^j ≤ L) ∧
    ∀ t ∈ Ioc (0 : ℝ) L,
      (t ≤ (⌊L⌋₊ : ℝ) ∧ ∃ s j, piece L t s j ∧
        ∀ u v, piece L t u v → u = s ∧ v = j) ∨
      ((⌊L⌋₊ : ℝ) < t ∧ ∀ s j, ¬ piece L t s j) := by
  refine ⟨Nat.floor_le hL, Nat.lt_floor_add_one L,
    fun _ _ _ => once (spec _).2.1, ?_, ?_⟩
  · intro s j hb
    have h := (bounds hb).2.1
    rw [(spec _).1, Nat.zero_add] at h
    exact le_trans (by exact_mod_cast h : (s : ℝ) + 2^j ≤ (⌊L⌋₊ : ℝ)) (Nat.floor_le hL)
  · intro t ht
    have h := shell ⌊L⌋₊ (fun i => t ≤ (i : ℝ))
      (fun _ _ hij hti => le_trans hti (Nat.cast_le.mpr hij))
      (by simpa only [Nat.cast_zero, not_le] using ht.1)
    simpa only [owns, piece, not_le, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using h

theorem measurable_pieces {X : Type*} [MeasurableSpace X] {L t : X → ℝ}
    (hL : Measurable L) (ht : Measurable t) :
    (∀ s j, MeasurableSet {x | piece (L x) (t x) s j}) ∧
    MeasurableSet {x | (⌊L x⌋₊ : ℝ) < t x ∧ t x ≤ L x} := by
  constructor
  · intro s j
    have hb : MeasurableSet {x | block (plan ⌊L x⌋₊) 0 s j} :=
      hL.nat_floor (show MeasurableSet {n : ℕ | block (plan n) 0 s j} from
        Set.to_countable _ |>.measurableSet)
    exact hb.inter ((measurableSet_lt measurable_const ht).inter
      (measurableSet_le ht measurable_const))
  · exact (measurableSet_lt ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hL.nat_floor) ht).inter (measurableSet_le ht hL)

theorem moving_shell {X : Type*} [MeasurableSpace X]
    {a b p : X → ℝ} {v : X × ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hp : Measurable p) (hv : Measurable v) :
    let L := clockTail (fun _ => a) (fun _ => b) v 0
    let t := clockTail (fun _ => a) (fun _ => p) v 0
    (∀ s j, MeasurableSet {x | piece (L x) (t x) s j}) ∧
    MeasurableSet {x | (⌊L x⌋₊ : ℝ) < t x ∧ t x ≤ L x} :=
  measurable_pieces (measurable_clockTail (fun _ => ha) (fun _ => hb) hv 0)
    (measurable_clockTail (fun _ => ha) (fun _ => hp) hv 0)

/-- Right half, where the excluded shell boundary is the larger ordinary coordinate. -/
theorem moving_shell_rev {X : Type*} [MeasurableSpace X]
    {a b p : X → ℝ} {v : X × ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hp : Measurable p) (hv : Measurable v) :
    let L := clockTail (fun _ => a) (fun _ => b) v 0
    let t := clockTail (fun _ => p) (fun _ => b) v 0
    (∀ s j, MeasurableSet {x | piece (L x) (t x) s j}) ∧
    MeasurableSet {x | (⌊L x⌋₊ : ℝ) < t x ∧ t x ≤ L x} :=
  measurable_pieces (measurable_clockTail (fun _ => ha) (fun _ => hb) hv 0)
    (measurable_clockTail (fun _ => hp) (fun _ => hb) hv 0)

/-- Realization of any prescribed intrinsic cut in either orientation. -/
theorem realize_cut {a b L : ℝ} (hab : a ≤ b) {T : ℝ → ℝ}
    (hc : ContinuousOn T (Icc a b))
    (hor : (StrictMonoOn T (Icc a b) ∧ T a = 0 ∧ T b = L) ∨
      (StrictAntiOn T (Icc a b) ∧ T b = 0 ∧ T a = L))
    {y : ℝ} (hy : y ∈ Icc 0 L) :
    ∃! p, p ∈ Icc a b ∧ T p = y := by
  rcases hor with ⟨hm,ha,hb⟩ | ⟨hm,hb,ha⟩
  · obtain ⟨p,hp,he⟩ := intermediate_value_Icc hab hc (show y ∈ Icc (T a) (T b) by rwa [ha,hb])
    exact ⟨p,⟨hp,he⟩,fun q hq => hm.injOn hq.1 hp (hq.2.trans he.symm)⟩
  · obtain ⟨p,hp,he⟩ := intermediate_value_Icc' hab hc (show y ∈ Icc (T b) (T a) by rwa [ha,hb])
    exact ⟨p,⟨hp,he⟩,fun q hq => hm.injOn hq.1 hp (hq.2.trans he.symm)⟩

#print axioms clock_partition
#print axioms measurable_pieces
#print axioms moving_shell
#print axioms moving_shell_rev
#print axioms realize_cut
end PaperI.ShellBinary
