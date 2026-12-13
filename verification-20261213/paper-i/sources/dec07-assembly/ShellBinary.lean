import Init

/- Paper I, paired I1434. Orient each peeled shell as (0,L] from its
excluded end. An exponent e represents length 2^e. -/
namespace PaperI.ShellBinary

def plan (n : Nat) : List Nat :=
  if h : n = 0 then [] else
    n.log2 :: plan (n - 2 ^ n.log2)
termination_by n
decreasing_by
  have := Nat.two_pow_pos n.log2
  omega

def width : List Nat → Nat
  | [] => 0
  | e :: es => 2^e + width es

theorem spec (n : Nat) :
    width (plan n) = n ∧ (plan n).Pairwise (· > ·) ∧
    ∀ b : Nat, n < 2^b → (plan n).length ≤ b ∧ ∀ e ∈ plan n, e < b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [plan]
    split
    · simp [width, *]
    next hn =>
      have lo := (Nat.le_log2 hn).mp (Nat.le_refl n.log2)
      have hi := (Nat.log2_lt hn).mp (Nat.lt_succ_self n.log2)
      rw [Nat.pow_succ] at hi
      have := Nat.two_pow_pos n.log2
      obtain ⟨hw, hp, hb⟩ := ih (n - 2^n.log2) (by omega)
      obtain ⟨hl, he⟩ := hb n.log2 (by omega)
      refine ⟨?_, List.pairwise_cons.mpr ⟨he,hp⟩, ?_⟩
      · rw [width, hw]; omega
      · intro b h
        have hlog := (Nat.log2_lt hn).mpr h
        rw [List.length_cons]
        refine ⟨by omega, ?_⟩
        intro e hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hlog
        · exact Nat.lt_trans (he e hmem) hlog

/-- Blocks carry their start and exponent. -/
def block : List Nat → Nat → Nat → Nat → Prop
  | [], _, _, _ => False
  | e :: es, a, s, j => (s = a ∧ j = e) ∨ block es (a + 2^e) s j

theorem bounds {es : List Nat} {a s j : Nat} (h : block es a s j) :
    a ≤ s ∧ s + 2^j ≤ a + width es ∧ j ∈ es := by
  induction es generalizing a with
  | nil => exact False.elim h
  | cons e es ih =>
    rw [block] at h
    rw [width, List.mem_cons]
    rcases h with ⟨rfl,rfl⟩ | h
    · exact ⟨Nat.le_refl _, by omega, Or.inl rfl⟩
    · obtain ⟨hl,hr,hm⟩ := ih h
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) hl,by omega,Or.inr hm⟩

/-- C i means that the point is at or before cut i. -/
def owns (es : List Nat) (a : Nat) (C : Nat → Prop) (s j : Nat) : Prop :=
  block es a s j ∧ ¬ C s ∧ C (s + 2^j)

theorem partition (es : List Nat) (C : Nat → Prop)
    (mono : ∀ i j, i ≤ j → C i → C j) (a : Nat)
    (left : ¬ C a) (right : C (a + width es)) :
    ∃ s j, owns es a C s j ∧ ∀ u v, owns es a C u v → u = s ∧ v = j := by
  induction es generalizing a with
  | nil => exact False.elim (left right)
  | cons e es ih =>
    rw [width, ← Nat.add_assoc] at right
    by_cases mid : C (a + 2^e)
    · refine ⟨a,e,⟨Or.inl ⟨rfl,rfl⟩,left,mid⟩,?_⟩
      rintro u v ⟨h,hu,_⟩
      rw [block] at h
      exact h.elim id (fun ht => False.elim (hu (mono _ _ (bounds ht).1 mid)))
    · obtain ⟨s,j,⟨hb,hs,hj⟩,uniq⟩ := ih _ mid right
      refine ⟨s,j,⟨Or.inr hb,hs,hj⟩,?_⟩
      rintro u v ⟨h,hu,hv⟩
      rw [block] at h
      rcases h with ⟨rfl,rfl⟩ | ht
      · exact False.elim (mid hv)
      · exact uniq _ _ ⟨ht,hu,hv⟩

theorem once {es : List Nat} (hp : es.Pairwise (· > ·)) {a s u j : Nat}
    (hs : block es a s j) (hu : block es a u j) : s = u := by
  induction es generalizing a with
  | nil => exact False.elim hs
  | cons e es ih =>
    obtain ⟨h,ht⟩ := List.pairwise_cons.mp hp
    rw [block] at hs hu
    rcases hs with ⟨rfl,rfl⟩ | hs <;> rcases hu with ⟨rfl,he⟩ | hu
    · rfl
    · exact False.elim (Nat.lt_irrefl _ (h _ (bounds hu).2.2))
    · subst e
      exact False.elim (Nat.lt_irrefl _ (h _ (bounds hs).2.2))
    · exact ih ht hs hu

theorem shell (n : Nat) (C : Nat → Prop)
    (mono : ∀ i j, i ≤ j → C i → C j) (left : ¬ C 0) :
    (C n ∧ ∃ s j, owns (plan n) 0 C s j ∧
      ∀ u v, owns (plan n) 0 C u v → u = s ∧ v = j) ∨
    (¬ C n ∧ ∀ s j, ¬ owns (plan n) 0 C s j) := by
  have hw := (spec n).1
  by_cases h : C n
  · exact Or.inl ⟨h, partition _ C mono 0 left (by rwa [hw, Nat.zero_add])⟩
  · refine Or.inr ⟨h, ?_⟩
    rintro s j ⟨hb,_,hr⟩
    have hx := (bounds hb).2.1
    rw [hw, Nat.zero_add] at hx
    exact h (mono _ _ hx hr)

#eval plan 0
#eval plan 1
#eval plan 8
#eval plan 13
#eval plan 31
#print axioms spec
#print axioms bounds
#print axioms once
#print axioms partition
#print axioms shell
end PaperI.ShellBinary
