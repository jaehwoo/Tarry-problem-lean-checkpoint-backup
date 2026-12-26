import FiberRoot
import FiberSpectrum
import Mathlib.RingTheory.MvPolynomial.Basic

/-! S517. A degree-preserving perturbation gives the sharp count.
For a finite family of m roots it suffices to test interpolation through degree m.
In that finite-dimensional space choose, on each monomial divisible by Xᵢ^D,
one such i and replace this factor by pᵢ. The resulting linear map T preserves
the degree filtration. At roots of pᵢ + t Xᵢ^D, all these monomials are killed
by evaluation after T + t I. The small monomials therefore span every value
vector when T + t I is onto. No finiteness of the singular locus is needed. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
namespace RootCount
open MvPolynomial Filter
open scoped Topology
variable {d D : ℕ} {ι : Type}

theorem interpolation_degree [Fintype ι] (q : ι → Arg d) (gi : Function.Injective q) (z : ι → ℝ) :
    ∃ p : Poly d, p.totalDegree ≤ Fintype.card ι ∧ values q p = z := by
  classical
  have sep (a b : ι) : ∃ p : Poly d, p.totalDegree ≤ 1 ∧ eval (q a) p = 1 ∧
      (a ≠ b → eval (q b) p = 0) := by
    by_cases h : a = b
    · exact ⟨1,by simp,by simp,fun ne => (ne h).elim⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (gi.ne h)
    refine ⟨((X k : Poly d) - C (q b k)) * C ((q a k - q b k)⁻¹),?_,?_,?_⟩
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,add_zero]
      exact (totalDegree_sub _ _).trans (by simp)
    · simp [sub_ne_zero.mpr hk]
    · simp
  choose p pd pe pa using sep
  refine ⟨∑ i, C (z i) * ∏ j, p i j, totalDegree_finsetSum_le ?_,?_⟩
  · intro i _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_finset_prod _ _).trans
      ((Finset.sum_le_sum (fun j _ => pd i j)).trans (by simp))
  funext i
  simp only [values,map_sum,map_mul,eval_C,map_prod]
  rw [Finset.sum_eq_single i]
  · simp [pe]
  · intro j _ h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (pa j i h),mul_zero]
  · simp

def evalFamily (q : ι → Arg d) : Poly d →ₗ[ℝ] (ι → ℝ) where
  toFun := values q
  map_add' := by intros; ext; simp [values]
  map_smul' := by intros; ext; simp [values,smul_eq_C_mul]

/-- A single degree-preserving replacement for each exponent, chosen before
the perturbation parameter or the perturbed roots are known. -/
theorem replacement (p : Fin d → Poly d) (hp : ∀ i, (p i).totalDegree ≤ D)
    (e : Exponent d) :
    ∃ u : Poly d, u.totalDegree ≤ wt e ∧
      ∀ (t : ℝ) (ι : Type) (q : ι → Arg d),
        (∀ j i, eval (q j) (p i) + t * (q j i)^D = 0) →
        evalFamily q (u + t • (monomial e 1 : Poly d)) ∈ space D q := by
  by_cases h : ∀ i, e i < D
  · refine ⟨0,by simp,fun t _ q _ => ?_⟩
    rw [zero_add,map_smul]
    exact Submodule.smul_mem _ t (small h q 1)
  push_neg at h
  obtain ⟨i,hi⟩ := h
  let a : Exponent d := e - Finsupp.single i D
  have he : a + Finsupp.single i D = e := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have ha : wt a + D = wt e := by
    rw [← he]
    unfold wt
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),Finsupp.sum_single_index (by rfl)]
  refine ⟨monomial a 1 * p i,
    (totalDegree_mul _ _).trans ((Nat.add_le_add (totalDegree_monomial_le a _) (hp i)).trans_eq ha),
    fun t _ q hq => ?_⟩
  have split : (monomial e 1 : Poly d) = monomial a 1 * X i ^ D := by
    rw [X_pow_eq_monomial,monomial_mul,he,mul_one]
  have hz : evalFamily q (monomial a 1 * p i + t • (monomial e 1 : Poly d)) = 0 := by
    funext j
    change eval (q j) _ = 0
    rw [split,smul_eq_C_mul,map_add,map_mul,map_mul,map_mul,eval_C,map_pow,eval_X]
    rw [mul_left_comm t,← mul_add,hq,mul_zero]
  rw [hz]
  exact Submodule.zero_mem _

theorem reduction_operator (p : Fin d → Poly d) (hp : ∀ i, (p i).totalDegree ≤ D) :
    ∃ T : Poly d →ₗ[ℝ] Poly d, (∀ f, (T f).totalDegree ≤ f.totalDegree) ∧
      ∀ (t : ℝ) (ι : Type) (q : ι → Arg d),
        (∀ j i, eval (q j) (p i) + t * (q j i)^D = 0) →
        ∀ f, evalFamily q (T f + t • f) ∈ space D q := by
  choose u ud ue using replacement p hp
  let T := (basisMonomials (Fin d) ℝ).constr ℝ u
  have hT (e : Exponent d) (c : ℝ) : T (monomial e c) = c • u e := by
    have h : T (monomial e 1) = u e := (basisMonomials (Fin d) ℝ).constr_basis ℝ u e
    rw [← h,← map_smul,smul_eq_C_mul,C_mul_monomial,mul_one]
  refine ⟨T,fun f => ?_,fun t ι q hq f => ?_⟩
  · conv_lhs => rw [f.as_sum,map_sum]
    refine totalDegree_finsetSum_le fun e he => ?_
    rw [hT,smul_eq_C_mul]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (ud e).trans (le_totalDegree he)
  · rw [f.as_sum,map_sum,Finset.smul_sum,← Finset.sum_add_distrib,map_sum]
    refine Submodule.sum_mem _ fun e _ => ?_
    have hc (c : ℝ) : (monomial e c : Poly d) = c • (monomial e 1 : Poly d) := by
      rw [smul_eq_C_mul,C_mul_monomial,mul_one]
    rw [hT,hc (coeff e f),smul_comm t,← smul_add,map_smul]
    exact Submodule.smul_mem _ _ (ue e t ι q hq)

#print axioms interpolation_degree
#print axioms reduction_operator

theorem sharp_regular_root_bound (p : Fin d → Poly d) (hp : ∀ i, (p i).totalDegree ≤ D)
    (ι : Type) [Fintype ι] (g : ι → Arg d) (gi : Function.Injective g)
    (hz : ∀ i, system p (g i) = 0) (hr : ∀ i, detAt (system p) (g i) ≠ 0) :
    Fintype.card ι ≤ D^d := by
  obtain ⟨T,hd,he⟩ := reduction_operator p hp
  let M := Fintype.card ι
  let V := restrictTotalDegree (Fin d) ℝ M
  have hV (f) (h : f ∈ V) : T f ∈ V := (mem_restrictTotalDegree _ _ _).mpr
    ((hd f).trans ((mem_restrictTotalDegree _ _ _).mp h))
  let L : V →ₗ[ℝ] V := T.restrict hV
  have hf : ContDiff ℝ 1 (system p) := contDiff_pi.mpr fun i => polynomial_smooth (p i)
  have hs : ContDiff ℝ 1 (fun x : Arg d => fun j => x j ^ D) :=
    contDiff_pi.mpr (fun j => (contDiff_apply ℝ ℝ j).pow D)
  have h := roots_eventually hf hs ι g gi hz hr
  obtain ⟨t,ht,q,hqi,hq⟩ := ((surj_plus L).and (h.filter_mono nhdsWithin_le_nhds)).exists
  have eq : space D q = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨f,hf',rfl⟩ := interpolation_degree q hqi z
    obtain ⟨w,hw⟩ := ht ⟨f,(mem_restrictTotalDegree _ _ _).mpr hf'⟩
    have hw' : T w.val + t • w.val = f := congrArg Subtype.val hw
    rw [← hw']
    exact he t ι q (fun j i => congrFun (hq j) i) w.val
  have hc : Module.finrank ℝ (ι → ℝ) ≤ Fintype.card (Digit d D) := finrank_le_of_span_eq_top eq
  simpa [Module.finrank_pi,Digit,Fintype.card_fun] using hc

#print axioms sharp_regular_root_bound
end RootCount

open RootCount MvPolynomial
open scoped Topology
variable {d D : ℕ}

/-- Regular fibers after clearing a common denominator, for the global
rational charts used in the Supplement. -/
theorem sharp_rational_fibers {f : (Fin d → ℝ) → (Fin d → ℝ)} {den : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hd : Differentiable ℝ den) (hn : ∀ x, den x ≠ 0)
    (hp : ∀ y : Fin d → ℝ, ∀ i : Fin d, ∃ p : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ D ∧ ∀ x, MvPolynomial.eval x p = den x * (f x i - y i)) :
    FiberBound f Set.univ (D^d) := by
  intro y ι _ g gi _ gy gr
  choose p pd pe using hp y
  refine sharp_regular_root_bound p pd ι g gi ?_ ?_
  · intro j
    funext i
    simp only [system,pe,gy,sub_self,mul_zero,Pi.zero_apply]
  · intro j
    exact clear_regular (den := fun z _ => den z) (hf.differentiable le_rfl (g j))
      (differentiableAt_pi.mpr fun _ => hd _) (fun _ => hn _)
      (Filter.Eventually.of_forall fun z => funext fun i => pe i z) (gy j) (gr j)

theorem rational_smooth_at {f : (Fin d → ℝ) → (Fin d → ℝ)} {U : Set (Fin d → ℝ)}
    (hu : IsOpen U)
    (hp : ∀ i : Fin d, ∃ p q : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ D ∧ q.totalDegree ≤ D ∧
        ∀ x ∈ U, eval x q ≠ 0 ∧ f x i = eval x p / eval x q)
    {x} (hx : x ∈ U) : ContDiffAt ℝ 1 f x := by
  refine contDiffAt_pi.mpr fun i => ?_
  obtain ⟨p,q,_,_,he⟩ := hp i
  have hdiv : ContDiffAt ℝ 1 (fun z => eval z p / eval z q) x := by
    apply ContDiffAt.div
    · exact (polynomial_smooth p).contDiffAt
    · exact (polynomial_smooth q).contDiffAt
    · exact (he _ hx).1
  apply hdiv.congr_of_eventuallyEq
  exact Filter.Eventually.mono (hu.mem_nhds hx) fun z hz => (he z hz).2

/-- S506–517. Each row has its own denominator, required to be nonzero
only on the open domain. The constant is independent of all coefficients. -/
theorem sharp_rational_fibers_on {f : (Fin d → ℝ) → (Fin d → ℝ)} {U : Set (Fin d → ℝ)}
    (hu : IsOpen U)
    (hp : ∀ i : Fin d, ∃ p q : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ D ∧ q.totalDegree ≤ D ∧
        ∀ x ∈ U, eval x q ≠ 0 ∧ f x i = eval x p / eval x q) :
    FiberBound f U (D^d) := by
  intro y ι _ g gi gu gy gr
  have hs (x) (hx : x ∈ U) := rational_smooth_at hu hp hx
  choose p q pd qd he using hp
  let P (i : Fin d) := p i - C (y i) * q i
  have hdeg (i) : (P i).totalDegree ≤ D := by
    apply (totalDegree_sub _ _).trans
    refine max_le (pd i) ((totalDegree_mul _ _).trans ?_)
    simpa only [totalDegree_C,zero_add] using qd i
  have eq (x) (hx : x ∈ U) : system P x = system q x * (f x - y) := by
    funext i
    obtain ⟨hn,hi⟩ := he i x hx
    simp only [system,P,map_sub,map_mul,eval_C,Pi.mul_apply,Pi.sub_apply,hi,mul_sub]
    rw [mul_div_cancel₀ _ hn,mul_comm (y i)]
  refine sharp_regular_root_bound P hdeg ι g gi ?_ ?_
  · intro j
    rw [eq (g j) (gu j),gy,sub_self,mul_zero]
  · intro j
    have hf := (hs _ (gu j)).differentiableAt le_rfl
    exact clear_regular (den := system q) hf
      (differentiableAt_pi.mpr fun i => (polynomial_smooth (q i)).differentiable le_rfl _)
      (fun i => (he i _ (gu j)).1) (Filter.Eventually.mono (hu.mem_nhds (gu j)) eq)
      (gy j) (gr j)

#print axioms rational_smooth_at
#print axioms sharp_rational_fibers
#print axioms sharp_rational_fibers_on
end PaperI.PlanarPacket.Projected
