import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

namespace PaperI.GaussVolume

/-- Uniformize a stricter input threshold and a larger output allowance on
a finite index set. The input threshold is chosen before the auxiliary data. -/
theorem finite_gauss_budgets {ι : Type*} [Fintype ι] {γ : Sort*}
    {Property : ι → γ → ℕ → ℕ → Prop}
    (h : ∀ i : ι, ∃ E : ℕ, 0 < E ∧ ∀ a : γ, ∃ C : ℕ, Property i a E C)
    (hMono : ∀ (i : ι) (a : γ) {E E' C C' : ℕ}, E ≤ E' → C ≤ C' →
      Property i a E C → Property i a E' C') :
    ∃ E : ℕ, 0 < E ∧ ∀ (Tag : ι → Type*) [∀ i, Finite (Tag i)] (a : ∀ i, Tag i → γ),
      ∃ C : ℕ, ∀ (i : ι) (t : Tag i), Property i (a i t) E C := by
  classical
  choose E _ hE using h
  let commonE := max 1 (Finset.univ.sup E)
  refine ⟨commonE, Nat.zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro Tag _ a
  letI (i : ι) : Fintype (Tag i) := Fintype.ofFinite (Tag i)
  choose C hC using fun t : Sigma Tag => hE t.1 (a t.1 t.2)
  refine ⟨Finset.univ.sup C, fun i t => hMono i (a i t) ?_ ?_ (hC ⟨i,t⟩)⟩
  · exact (Finset.le_sup (f := E) (Finset.mem_univ i)).trans (le_max_right ..)
  · exact Finset.le_sup (f := C) (Finset.mem_univ (⟨i,t⟩ : Sigma Tag))

end PaperI.GaussVolume
