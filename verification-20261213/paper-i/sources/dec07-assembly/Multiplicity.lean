import Transfer

open Set FirstOrder RegularIntervalPreparation
noncomputable section
namespace PaperI.ShellAssembly
open RegularSheetStop RegularOrdinarySheets RegularSectionDifferential RegularCorrectionDerivative
open RegularPieceOwnership RegularOriginalReadout
variable {k : ℕ} {rows : Fin 5 → AugmentedCoordinateIndex k} {c : RegularClockComponent}
    {q : Fin 5 → ℝ} {M : ℝ} {j : Fin 6} {B : Set (Frame k)}

def select (n : ℕ) : Option ℕ → Finset Code
  | none => bounded n
  | some e => atScale n e

theorem raise_limit {n b : ℕ} (h : n ≤ b) {u : Code}
    (hp : u ∈ pool n b) (hs : u ∈ select n (scale u)) :
    u ∈ pool b b ∧ u ∈ select b (scale u) := by
  have hr : Finset.range n ⊆ Finset.range b := Finset.range_mono h
  constructor
  · rcases Finset.mem_insert.mp hp with he | hm
    · exact Finset.mem_insert.mpr (Or.inl he)
    · obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨p,
        Finset.mem_product.mpr ⟨hr (Finset.mem_product.mp hp').1,(Finset.mem_product.mp hp').2⟩,rfl⟩))
  · generalize scale u = v at hs ⊢
    cases v with
    | none =>
      rcases Finset.mem_insert.mp hs with he | hm
      · exact Finset.mem_insert.mpr (Or.inl he)
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j,hr hj,rfl⟩))
    | some e =>
      obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image.mpr ⟨j,hr hj,hj'⟩

theorem Arc.uniform {X : Type} [MeasurableSpace X] (A : Arc X M) (d : Bool)
    {x : X} {r : ℝ} {u : Code} (h : A.takes d x r u) :
    u ∈ pool (cap M) (cap M) ∧ u ∈ select (cap M) (scale u) := by
  obtain ⟨hp,hs⟩ := A.available d h
  apply raise_limit ((A.stop_spec d).2 x).1 hp
  cases he : scale u <;> rw [he] at hs <;> exact hs

namespace Atlas
variable (A : Atlas rows c q M B)

/-- The coefficient-independent list of all prefix names. It includes padding,
both halves of every gap, and all cut-point labels. -/
def size := Fintype.card A.Prefix

def support := {l : A.Label | (A.owner l).Nonempty}

theorem uniform {l : A.Label} (h : l ∈ A.support) :
    l.2 ∈ pool (cap M) (cap M) ∧ l.2 ∈ select (cap M) (scale l.2) := by
  rcases l with ⟨⟨j,i,m⟩,u⟩
  obtain ⟨z,_,_,_,hu⟩ := h
  rcases m with p | ⟨t,d⟩
  · have he : u = none := hu
    simp [he,pool,select,scale,bounded]
  · exact ((A.F j).arc i (A.T j i) t).uniform d (x := base z) (r := read j z) hu

theorem list_bound (S : Set A.Label) (L : Finset Code) (h : ∀ l ∈ S, l.2 ∈ L) :
    S.Finite ∧ S.ncard ≤ A.size * L.card := by
  let P : Finset A.Label := Finset.univ ×ˢ L
  have sub : S ⊆ (P : Set A.Label) := fun l hl =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _, h l hl⟩
  refine ⟨P.finite_toSet.subset sub,?_⟩
  have hcard : S.ncard ≤ P.card := by simpa using Set.ncard_le_ncard sub P.finite_toSet
  simpa only [P,size,Finset.card_product,Finset.card_univ] using hcard

/-- Uniform over the whole coefficient space, including owners realized on different fibers. -/
def CountStatement : Prop :=
  A.support.Finite ∧
  A.support.ncard ≤ A.size * (1 + cap M * (cap M + 1)) ∧
  {l ∈ A.support | scale l.2 = none}.ncard ≤ A.size * (cap M + 1) ∧
  ∀ e, {l ∈ A.support | scale l.2 = some e}.ncard ≤ A.size * cap M

theorem total : A.CountStatement := by
  have hp := A.list_bound A.support (pool (cap M) (cap M)) (fun _ h => (A.uniform h).1)
  refine ⟨hp.1,hp.2.trans (Nat.mul_le_mul_left _ (counts _ _ 0).2.2),?_,?_⟩
  · have h := A.list_bound {l ∈ A.support | scale l.2 = none} (bounded (cap M))
      (fun l hl => by have hh := (A.uniform hl.1).2; rw [hl.2] at hh; exact hh)
    exact h.2.trans (Nat.mul_le_mul_left _ (counts _ 0 0).2.1)
  · intro e
    have h := A.list_bound {l ∈ A.support | scale l.2 = some e} (atScale (cap M) e)
      (fun l hl => by have hh := (A.uniform hl.1).2; rw [hl.2] at hh; exact hh)
    exact h.2.trans (Nat.mul_le_mul_left _ (counts _ 0 e).1)

theorem physical {P δ : ℝ} (K : ℕ) (hM : 0 ≤ M) (hP : 1 ≤ P) (hd : 0 < δ)
    (hd1 : δ ≤ 1) (hphys : M ≤ P^K * δ⁻¹) :
    let b := 3 + 2 * K * Real.logb 2 P + 2 * Real.logb 2 δ⁻¹
    (A.support.ncard : ℝ) ≤ A.size * (1+b*(b+1)) ∧
    ({l ∈ A.support | scale l.2 = none}.ncard : ℝ) ≤ A.size * (b+1) ∧
    ∀ e, ({l ∈ A.support | scale l.2 = some e}.ncard : ℝ) ≤ A.size * b := by
  intro b
  have hc : (cap M : ℝ) ≤ b := physical_shell_count K _ hM hP hd hd1 hphys le_rfl
  have hn := (Nat.cast_nonneg _).trans hc
  obtain ⟨_,h1,h2,h3⟩ := A.total
  refine ⟨?_,?_,?_⟩
  · have h := Nat.cast_le (α := ℝ) |>.mpr h1
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul hc (add_le_add_right hc 1) (by positivity) hn) 1) (by positivity))
  · have h := Nat.cast_le (α := ℝ) |>.mpr h2
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right hc 1) (by positivity))
  · intro e
    have h := Nat.cast_le (α := ℝ) |>.mpr (h3 e)
    push_cast at h
    exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

#print axioms total
#print axioms physical
end Atlas
end PaperI.ShellAssembly
