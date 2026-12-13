import ShellInverse
import IntrinsicClockPrimitive

open Set MeasureTheory RegularIntervalPreparation
namespace PaperI.ShellBinary
open PaperI.RegularIntrinsicPrimitive

theorem absolute_clock {a b C : ℝ} (f : ℝ → ℝ)
    (hc : ContinuousOn f (Ioo a b)) (hn : ∀ s ∈ Ioo a b, f s ≠ 0)
    (hb : ∀ s ∈ Ioo a b, |f s| ≤ C) :
    let T := fun z => ∫ r in Ioo a z, |f r|
    ContinuousOn T (Icc a b) ∧ StrictMonoOn T (Icc a b) := by
  intro T
  obtain ⟨hcont,_,_,hor,he⟩ := signed_primitive f hc hn hb
  let F := primitive a b f
  have eq : ∀ z ∈ Icc a b, T z = |F z - F a| :=
    fun z hz => (he a z le_rfl hz.1 hz.2).symm
  refine ⟨((hcont.sub continuous_const).abs.continuousOn).congr eq, ?_⟩
  intro x hx y hy hxy
  have ha : a ∈ Icc a b := ⟨le_rfl,hx.1.trans hx.2⟩
  rw [eq x hx, eq y hy]
  rcases hor with ⟨_,hm⟩ | ⟨_,hm⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm.monotoneOn ha hx hx.1)),
        abs_of_nonneg (sub_nonneg.mpr (hm.monotoneOn ha hy hy.1))]
    exact sub_lt_sub_right (hm hx hy hxy) _
  · rw [abs_of_nonpos (sub_nonpos.mpr (hm.antitoneOn ha hx hx.1)),
        abs_of_nonpos (sub_nonpos.mpr (hm.antitoneOn ha hy hy.1))]
    exact neg_lt_neg (sub_lt_sub_right (hm hx hy hxy) _)

theorem density_cut {X : Type*} [MeasurableSpace X] {a b y : X → ℝ} {v : X × ℝ → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hy : Measurable y) (hv : Measurable v)
    (hab : ∀ x, a x ≤ b x) (C : X → ℝ)
    (hc : ∀ x, ContinuousOn (fun r => v (x,r)) (Ioo (a x) (b x)))
    (hn : ∀ x r, r ∈ Ioo (a x) (b x) → v (x,r) ≠ 0)
    (hbnd : ∀ x r, r ∈ Ioo (a x) (b x) → |v (x,r)| ≤ C x) :
    let T := fun x r => clockTail (fun _ => a) (fun _ _ => r) v 0 x
    (∀ x, y x ∈ Icc 0 (T x (b x))) →
    ∃ p : X → ℝ, Measurable p ∧ ∀ x, p x ∈ Icc (a x) (b x) ∧ T x (p x) = y x ∧
      ∀ z ∈ Icc (a x) (b x), T x z = y x → z = p x := by
  intro T hr
  have H := fun x => absolute_clock (fun r => v (x,r)) (hc x) (hn x) (hbnd x)
  apply inverse_clock ha hb hy hv hab (fun x => (H x).1) (fun x => (H x).2)
  intro x
  have hz : T x (a x) = 0 := by simp [T, clockTail]
  change y x ∈ Icc (T x (a x)) (T x (b x))
  rw [hz]
  exact hr x

#print axioms absolute_clock
#print axioms density_cut
end PaperI.ShellBinary
