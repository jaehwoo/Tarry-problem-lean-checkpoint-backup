import DSlotArc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! The signed coordinate is invertible on the whole open arc. A relation
on a closed parameter set determines its derivative within that set. -/
noncomputable section
open Set PaperI PaperI.ShellAssembly
open scoped Topology
namespace PaperII.DChart

private theorem clock_injective {a b : ℝ} {g v : ℝ → ℝ}
    (hg : ∀ s ∈ Ioo a b, HasDerivAt g (v s) s)
    (hn : ∀ s ∈ Ioo a b, v s ≠ 0) : InjOn g (Ioo a b) := by
  have hlt {s u : ℝ} (hs : s ∈ Ioo a b) (hu : u ∈ Ioo a b) (h : s < u) : g s ≠ g u := by
    intro he
    have hi : Icc s u ⊆ Ioo a b := fun _ hx => ⟨hs.1.trans_le hx.1,hx.2.trans_lt hu.2⟩
    obtain ⟨c,hc,h0⟩ := exists_hasDerivAt_eq_zero (f':=v) h
      (fun y hy => (hg y (hi hy)).continuousAt.continuousWithinAt)
      he (fun y hy => hg y (hi (Ioo_subset_Icc_self hy)))
    exact hn c (hi (Ioo_subset_Icc_self hc)) h0
  intro s hs u hu he
  exact le_antisymm (le_of_not_gt (fun h => hlt hu hs h he.symm))
    (le_of_not_gt (fun h => hlt hs hu h he))

theorem clock_inverse_derivative {X : Type} [MeasurableSpace X] {M : ℝ}
    (arc : Arc X M) (x : X) (g : ℝ → ℝ)
    (hg : ∀ s ∈ Ioo (arc.a x) (arc.b x), HasDerivAt g (arc.v (x,s)) s)
    {I : Set ℝ} {φ : ℝ → ℝ} {z v : ℝ}
    (he : ∀ t ∈ I, φ t ∈ Ioo (arc.a x) (arc.b x) ∧ g (φ t) = z + v*t)
    (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt φ (v / arc.v (x,φ t)) I t := by
  let J := Ioo (arc.a x) (arc.b x)
  let inv := Function.invFunOn g J
  have hinv : LeftInvOn inv g J :=
    (clock_injective (v:=fun s => arc.v (x,s)) hg (arc.nz x)).leftInvOn_invFunOn
  have hm : J ∈ 𝓝 (φ t) := isOpen_Ioo.mem_nhds (he t ht).1
  have hstrict : HasStrictDerivAt g (arc.v (x,φ t)) (φ t) :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f':=fun s => arc.v (x,s))
      (Filter.mem_of_superset hm (fun s hs => hg s hs)) ((arc.cont x).continuousAt hm)
  have hd : HasStrictDerivAt inv (arc.v (x,φ t))⁻¹ (g (φ t)) :=
    hstrict.to_local_left_inverse (arc.nz x _ (he t ht).1)
      (Filter.mem_of_superset hm (fun _ hs => hinv hs))
  have hlin : HasDerivAt (fun y => z + v*y) v t := by
    simpa using ((hasDerivAt_id' t).const_mul v).const_add z
  rw [div_eq_mul_inv,mul_comm]
  refine (hd.hasDerivAt.comp_of_eq t hlin (he t ht).2).hasDerivWithinAt.congr_of_mem ?_ ht
  intro y hy
  change φ y = inv (z + v*y)
  rw [← (he y hy).2,hinv (he y hy).1]

#print axioms clock_inverse_derivative
end PaperII.DChart
