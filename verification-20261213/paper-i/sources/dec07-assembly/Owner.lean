import Realize

open Set MeasureTheory RegularIntervalPreparation
noncomputable section
namespace PaperI.ShellAssembly
open PaperI.ShellBinary

/-- none is terminal. The inner none is the single residual slot in a peeled shell. -/
abbrev Code := Option (ℕ × Option ℕ)

def scale : Code → Option ℕ
  | none => none
  | some (_,k) => k

def atScale (n : ℕ) (e : ℕ) : Finset Code :=
  (Finset.range n).image (fun j => some (j,some e))

def bounded (n : ℕ) : Finset Code :=
  insert none ((Finset.range n).image (fun j => some (j,none)))

def pool (n b : ℕ) : Finset Code :=
  insert none (((Finset.range n) ×ˢ (insert none ((Finset.range b).image some))).image some)

theorem counts (n b e : ℕ) :
    (atScale n e).card ≤ n ∧ (bounded n).card ≤ n+1 ∧ (pool n b).card ≤ 1+n*(b+1) := by
  refine ⟨Finset.card_image_le.trans (le_of_eq (Finset.card_range _)),?_,?_⟩
  · unfold bounded
    apply (Finset.card_insert_le _ _).trans
    exact Nat.add_le_add_right (Finset.card_image_le.trans (le_of_eq (Finset.card_range _))) 1
  · unfold pool
    apply (Finset.card_insert_le _ _).trans
    rw [Nat.add_comm 1]
    apply Nat.add_le_add_right
    apply Finset.card_image_le.trans
    rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans (le_of_eq (Finset.card_range _))) 1))

namespace Arc
variable {X : Type} [MeasurableSpace X] {M : ℝ} (A : Arc X M) (d : Bool)

def takes (x : X) (r : ℝ) : Code → Prop
  | none => 0 ≤ A.dist d x r ∧ A.dist d x r ≤ halfArcWidth (A.a x) (A.b x) (A.stop d x)
  | some (j,k) => j < A.stop d x ∧ A.geo d j x r ∧ inside (A.len d j x) (A.coord d j x r) k

theorem unique {x : X} {r : ℝ} (h : A.inHalf d x r) : ∃! c, A.takes d x r c := by
  obtain ⟨h0,h1⟩ := A.half_dist d h
  rcases terminal_or_unique_shell (A.ordered x) (A.stop d x) h1 with ⟨ht,hn⟩ | ⟨ht,j,hj,hu⟩
  · refine ⟨none,⟨h0,ht⟩,?_⟩
    rintro (_ | ⟨i,k⟩) h'
    · rfl
    · exact False.elim (hn ⟨i,h'.1,h'.2.1⟩)
  · obtain ⟨k,hk,hu'⟩ := inside_unique (A.len_bound d j x).1 (A.coord_range d j hj.2)
    refine ⟨some (j,k),⟨hj.1,hj.2,hk⟩,?_⟩
    rintro (_ | ⟨i,l⟩) h'
    · exact False.elim ((not_le_of_gt ht) h'.2)
    · have he : i = j := hu i ⟨h'.1,h'.2.1⟩
      subst i
      rw [hu' l h'.2.2]

theorem coord_meas (j : ℕ) : Measurable (fun z : X × ℝ => A.coord d j z.1 z.2) := by
  have hv : Measurable (fun z : (X × ℝ) × ℝ => A.v (z.1.1,z.2)) :=
    A.hv.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  cases d
  · exact measurable_clockTail (fun _ => (A.endpoints false j).1.comp measurable_fst)
      (fun _ => measurable_snd) hv 0
  · exact measurable_clockTail (fun _ => measurable_snd)
      (fun _ => (A.endpoints true j).2.1.comp measurable_fst) hv 0

theorem takes_meas (c : Code) : MeasurableSet {z : X × ℝ | A.takes d z.1 z.2 c} := by
  have hh := measurable_terminal_and_shells (side d)
    (A.ha.comp (measurable_fst (β := ℝ))) (A.hb.comp measurable_fst) measurable_snd
    ((A.stop_spec d).1.comp measurable_fst)
  rcases c with _ | ⟨j,k⟩
  · exact hh.1
  · have h := (hh.2 j).inter
      (measurable_inside ((A.len_meas d j).comp measurable_fst) (A.coord_meas d j) k)
    simpa only [takes,geo,dist,Function.comp_apply,Set.inter_def,Set.mem_setOf_eq,and_assoc] using h

theorem available {x : X} {r : ℝ} {c : Code} (h : A.takes d x r c) :
    c ∈ pool (A.stop d x) (cap M) ∧
    (match scale c with
    | none => c ∈ bounded (A.stop d x)
    | some e => c ∈ atScale (A.stop d x) e) := by
  rcases c with _ | ⟨j,_ | e⟩
  · simp [scale,pool,bounded]
  · have hj : j < A.stop d x := h.1
    simp [scale,pool,bounded,hj]
  · have hj : j < A.stop d x := h.1
    obtain ⟨s,hs,_⟩ := h.2.2
    have he : e < cap M := (A.schedule d j x).2 e
      (ShellBinary.bounds (es := plan ⌊A.len d j x⌋₊) (a := 0) (s := s) (j := e) hs).2.2
    simp [scale,pool,atScale,hj,he]

/-- The counts use the nonempty owners themselves, before pulling back to labels. -/
def used (x : X) : Set Code := {c | ∃ r, A.inHalf d x r ∧ A.takes d x r c}

theorem actual_counts (x : X) :
    (A.used d x).Finite ∧
    (A.used d x).ncard ≤ 1 + A.stop d x * (cap M + 1) ∧
    {c ∈ A.used d x | scale c = none}.ncard ≤ A.stop d x + 1 ∧
    ∀ e, {c ∈ A.used d x | scale c = some e}.ncard ≤ A.stop d x := by
  have hsub : A.used d x ⊆ (pool (A.stop d x) (cap M) : Set Code) := by
    rintro c ⟨r,_,hr⟩
    exact (A.available d hr).1
  have aux (S : Set Code) (F : Finset Code) (h : S ⊆ (F : Set Code)) : S.ncard ≤ F.card := by
    simpa using Set.ncard_le_ncard h F.finite_toSet
  refine ⟨(Finset.finite_toSet _).subset hsub,(aux _ _ hsub).trans (counts _ _ 0).2.2,?_,?_⟩
  · refine (aux _ (bounded (A.stop d x)) ?_).trans (counts _ 0 0).2.1
    rintro c ⟨⟨r,_,hr⟩,he⟩
    have H := (A.available d hr).2
    rw [he] at H
    exact H
  · intro e
    refine (aux _ (atScale (A.stop d x) e) ?_).trans (counts _ 0 e).1
    rintro c ⟨⟨r,_,hr⟩,he⟩
    have H := (A.available d hr).2
    rw [he] at H
    exact H

theorem physical (x : X) {P δ : ℝ} (K : ℕ) (hP : 1 ≤ P) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hphys : M ≤ P^K * δ⁻¹) :
    let b := 3 + 2 * K * Real.logb 2 P + 2 * Real.logb 2 δ⁻¹
    (cap M : ℝ) ≤ b ∧ ((A.used d x).ncard : ℝ) ≤ 1 + b*(b+1) ∧
    (∀ e, ({c ∈ A.used d x | scale c = some e}.ncard : ℝ) ≤ b) ∧
    ({c ∈ A.used d x | scale c = none}.ncard : ℝ) ≤ b+1 := by
  intro b
  have hc : (cap M : ℝ) ≤ b := physical_shell_count K _ A.hM hP hd hd1 hphys le_rfl
  have hn : (A.stop d x : ℝ) ≤ b := (Nat.cast_le.mpr ((A.stop_spec d).2 x).1).trans hc
  obtain ⟨_,ht,hb,he⟩ := A.actual_counts d x
  refine ⟨hc,?_,fun e => (Nat.cast_le.mpr (he e)).trans hn,?_⟩
  · have hh := Nat.cast_le (α := ℝ) |>.mpr ht
    push_cast at hh
    exact hh.trans (add_le_add_left (mul_le_mul hn (add_le_add_right hc 1)
      (by positivity) ((Nat.cast_nonneg _).trans hn)) 1)
  · have hh := Nat.cast_le (α := ℝ) |>.mpr hb
    push_cast at hh
    exact hh.trans (add_le_add_right hn 1)

#print axioms unique
#print axioms takes_meas
#print axioms actual_counts
#print axioms physical
end Arc
end PaperI.ShellAssembly
