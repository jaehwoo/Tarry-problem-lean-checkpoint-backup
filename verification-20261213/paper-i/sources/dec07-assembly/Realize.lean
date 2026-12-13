import Peel
import Slots

open Set MeasureTheory RegularIntervalPreparation
noncomputable section
namespace PaperI.ShellAssembly.Arc
open PaperI.ShellBinary
variable {X : Type} [MeasurableSpace X] {M : ℝ} (A : Arc X M) (d : Bool) (j : ℕ)

def allowed (s : ℕ) (k : Option ℕ) : Set X :=
  {x | j < A.stop d x ∧ slot (A.len d j x) s k}

theorem allowed_meas (s : ℕ) (k : Option ℕ) : MeasurableSet (A.allowed d j s k) :=
  (measurableSet_lt measurable_const (A.stop_spec d).1).inter (measurable_slot (A.len_meas d j) s k)

def solves (x : X) (y p : ℝ) :=
  p ∈ Icc (A.lo d j x) (A.hi d j x) ∧ A.coord d j x p = y

/-- Restrict to the parameter set before solving. The order of the ordinary
coordinate is reversed on the right even when the signed clock is increasing. -/
theorem restricted_cut (E : Set X) {y : E → ℝ} (hy : Measurable y)
    (hr : ∀ x : E, y x ∈ Icc 0 (A.len d j x.val)) :
    ∃ p : E → ℝ, Measurable p ∧ ∀ x : E, A.solves d j x.val (y x) (p x) ∧
      ∀ z, A.solves d j x.val (y x) z → z = p x := by
  let v := fun q : E × ℝ => A.v (q.1.val,q.2)
  let z := fun x : E => if d then A.len d j x.val - y x else y x
  have hz : Measurable z := by
    cases d
    · exact hy
    · exact ((A.len_meas true j).comp measurable_subtype_coe).sub hy
  have hv : Measurable v :=
    A.hv.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨hl,hu,he⟩ := A.endpoints d j
  have sub (x : E) : Ioo (A.lo d j x.val) (A.hi d j x.val) ⊆ Ioo (A.a x.val) (A.b x.val) :=
    Ioo_subset_Ioo (he _).1 (he _).2.2.1
  have hzr (x : E) : z x ∈ Icc 0 (A.len d j x.val) := by
    unfold z
    split
    · exact ⟨sub_nonneg.mpr (hr x).2, sub_le_self _ (hr x).1⟩
    · exact hr x
  obtain ⟨p,hp,hs⟩ := density_cut (hl.comp (measurable_subtype_coe (p := (· ∈ E))))
    (hu.comp measurable_subtype_coe) hz hv (fun x => (he x.val).2.1) (fun _ => 1+M)
    (fun x => (A.cont x.val).mono (sub x))
    (fun x r h => A.nz x.val r (sub x h)) (fun x r h => A.bound x.val r (sub x h)) hzr
  have iff_z (x : E) (u : ℝ) (hu' : u ∈ Icc (A.lo d j x.val) (A.hi d j x.val)) :
      A.coord d j x.val u = y x ↔ A.forward d j x.val u = z x := by
    rw [A.coord_eq d j hu']
    unfold z
    split
    · constructor <;> intro h <;> linarith
    · rfl
  refine ⟨p,hp,fun x => ⟨⟨(hs x).1,(iff_z x _ (hs x).1).mpr (hs x).2.1⟩,?_⟩⟩
  exact fun u h => (hs x).2.2 u h.1 ((iff_z x u h.1).mp h.2)

theorem coord_lt {x : X} {p q : ℝ}
    (hp : p ∈ Icc (A.lo d j x) (A.hi d j x)) (hq : q ∈ Icc (A.lo d j x) (A.hi d j x)) :
    A.coord d j x p < A.coord d j x q ↔ if d then q < p else p < q := by
  rw [A.coord_eq d j hp,A.coord_eq d j hq]
  split
  · rw [sub_lt_sub_iff_left]
    exact (A.forward_strict d j x).lt_iff_lt hq hp
  · exact (A.forward_strict d j x).lt_iff_lt hp hq

theorem distance_of_order {x : X} {p q : ℝ}
    (hp : p ∈ Icc (A.lo d j x) (A.hi d j x)) (hq : q ∈ Icc (A.lo d j x) (A.hi d j x))
    (hlt : A.coord d j x p < A.coord d j x q) :
    (if d then q < p else p < q) ∧
      A.mass x (min p q) (max p q) = A.coord d j x q - A.coord d j x p := by
  have ho := (A.coord_lt d j hp hq).mp hlt
  refine ⟨ho,?_⟩
  obtain ⟨hl,_,hr,_⟩ := (A.endpoints d j).2.2 x
  rw [A.coord_eq d j hp,A.coord_eq d j hq]
  split at ho
  next hd =>
    rw [if_pos hd,if_pos hd,min_eq_right ho.le,max_eq_left ho.le]
    have h : A.forward d j x q + A.mass x q p = A.forward d j x p :=
      A.add_mass hl hq.1 ho.le (hp.2.trans hr)
    linarith
  next hd =>
    rw [if_neg hd,if_neg hd,min_eq_left ho.le,max_eq_right ho.le]
    exact eq_sub_of_add_eq' (A.add_mass hl hp.1 ho.le (hq.2.trans hr))

/-- The entire ordinary closed shell lies in the regular gap. Within it, the
intrinsic half-open convention is exactly the stated ordinary half-open interval. -/
theorem cut_interval (s : ℕ) (k : Option ℕ) :
    let E := A.allowed d j s k
    ∃ p q : E → ℝ, Measurable p ∧ Measurable q ∧
      ∀ x : E, let L := A.len d j x.val
        A.solves d j x.val s (p x) ∧ A.solves d j x.val (finish L s k) (q x) ∧
        (if d then q x < p x else p x < q x) ∧
        A.mass x.val (min (p x) (q x)) (max (p x) (q x)) = finish L s k - s ∧
        ∀ r ∈ Icc (A.lo d j x.val) (A.hi d j x.val),
          (inside L (A.coord d j x.val r) k ↔
            if d then r ∈ Ico (q x) (p x) else r ∈ Ioc (p x) (q x)) := by
  intro E
  have h (x : E) := slot_bounds (A.len_bound d j x.val).1 x.property.2
  obtain ⟨p,hp,sp⟩ := A.restricted_cut d j E (y := fun _ => (s:ℝ)) measurable_const
    (fun x => ⟨by positivity,(h x).1.le.trans (h x).2.1⟩)
  obtain ⟨q,hq,sq⟩ := A.restricted_cut d j E
    ((measurable_finish (A.len_meas d j) s k).comp measurable_subtype_coe)
    (fun x => ⟨(Nat.cast_nonneg _).trans (h x).1.le,(h x).2.1⟩)
  refine ⟨p,q,hp,hq,?_⟩
  intro x L
  have sp' := (sp x).1
  have sq' := (sq x).1
  have hlt : A.coord d j x.val (p x) < A.coord d j x.val (q x) := by
    rw [sp'.2,sq'.2]; exact (h x).1
  obtain ⟨ho,hm⟩ := A.distance_of_order d j sp'.1 sq'.1 hlt
  rw [sp'.2,sq'.2] at hm
  refine ⟨sp',sq',ho,hm,?_⟩
  intro r hr
  have hiff : inside L (A.coord d j x.val r) k ↔
      A.coord d j x.val (p x) < A.coord d j x.val r ∧
      ¬ A.coord d j x.val (q x) < A.coord d j x.val r := by
    rw [sp'.2,sq'.2,not_lt]
    constructor
    · rintro ⟨u,hu,hh⟩
      obtain rfl := slot_once hu x.property.2
      exact hh
    · exact fun hh => ⟨s,x.property.2,hh⟩
  rw [hiff,A.coord_lt d j sp'.1 hr,A.coord_lt d j sq'.1 hr]
  split <;> simp [and_comm]

#print axioms allowed_meas
#print axioms restricted_cut
#print axioms cut_interval
end PaperI.ShellAssembly.Arc
