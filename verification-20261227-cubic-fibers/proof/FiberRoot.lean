import MeshCapArea
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Finsupp.Order
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Determinant

/-! Supplement S506–525. A uniform bound for nonsingular solutions.
Adapt the perturbation and interpolation argument of RootDimension and RootPersistence
to arbitrary dimension and degree. Only a chosen finite family needs to persist.
Other components of the fiber may have positive dimension. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
namespace RootCount
open MvPolynomial
abbrev Arg (d : ℕ) := Fin d → ℝ
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ
abbrev Exponent (d : ℕ) := Fin d →₀ ℕ
abbrev Digit (d D : ℕ) := Fin d → Fin D
variable {d D : ℕ}
section Reduction
def powers (m : Digit d D) : Exponent d := Finsupp.equivFunOnFinite.symm fun i => (m i).val
def wt (e : Exponent d) := e.sum fun _ n => n
variable {ι : Type}
def values (q : ι → Arg d) (p : Poly d) : ι → ℝ := fun j => eval (q j) p
def basisValues (q : ι → Arg d) (m : Digit d D) := values q (monomial (powers m) 1)
def space (D : ℕ) (q : ι → Arg d) := Submodule.span ℝ (Set.range (basisValues (D := D) q))

theorem small {e : Exponent d} (h : ∀ i, e i < D) (q : ι → Arg d) (c : ℝ) :
    values q (monomial e c) ∈ space D q := by
  let m : Digit d D := fun i => ⟨e i,h i⟩
  have he : powers m = e := by ext i; rfl
  have hv : values q (monomial e c) = c • basisValues q m := by
    funext j
    simp only [values,basisValues,he,Pi.smul_apply,smul_eq_mul]
    rw [← mul_one c, ← C_mul_monomial, map_mul, eval_C, mul_one]
  rw [hv]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨m,rfl⟩)

theorem expand (q : ι → Arg d) (p : Poly d)
    (h : ∀ e, wt e ≤ p.totalDegree → ∀ c, values q (monomial e c) ∈ space D q) :
    values q p ∈ space D q := by
  have he : values q p = ∑ e ∈ p.support, values q (monomial e (coeff e p)) := by
    funext j
    simp only [values,Finset.sum_apply,← map_sum,support_sum_monomial_coeff]
  rw [he]
  exact Submodule.sum_mem _ fun e h' => h e (le_totalDegree h') _

theorem reduce_all (q : ι → Arg d) (p : Fin d → Poly d) (hp : ∀ i, (p i).totalDegree ≤ D)
    {t : ℝ} (ht : t ≠ 0) (hq : ∀ j i, eval (q j) (p i) + t * (q j i)^(D + 1) = 0)
    (f : Poly d) : values q f ∈ space (D + 1) q := by
  suffices aux : ∀ n : ℕ, ∀ e : Exponent d, wt e = n → ∀ c, values q (monomial e c) ∈ space (D + 1) q from
    expand q f (fun e _ => aux (wt e) e rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro e en c
    by_cases h : ∀ i, e i < (D + 1)
    · exact small h q c
    push_neg at h
    obtain ⟨i,hi⟩ := h
    let a : Exponent d := e - Finsupp.single i (D + 1)
    have he : a + Finsupp.single i (D + 1) = e := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have ha : wt a + (D + 1) = n := by
      rw [← en,← he]
      unfold wt
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),Finsupp.sum_single_index (by rfl)]
    let u : Poly d := monomial a c * (C (-t⁻¹) * p i)
    have hu : u.totalDegree < n := by
      have b : (monomial a c : Poly d).totalDegree ≤ wt a := totalDegree_monomial_le a c
      have l := (totalDegree_mul (monomial a c) (C (-t⁻¹) * p i)).trans
        (Nat.add_le_add b ((totalDegree_mul _ _).trans
          (Nat.add_le_add (totalDegree_C (-t⁻¹)).le (hp i))))
      exact l.trans_lt (by omega)
    have eq : values q (monomial e c) = values q u := by
      have split : (monomial e c : Poly d) = monomial a c * X i ^ (D + 1) := by
        rw [X_pow_eq_monomial,monomial_mul,he,mul_one]
      funext j
      simp only [split,values,u,map_mul,map_pow,eval_X,eval_C]
      have hh : eval (q j) (p i) = -(t * (q j i)^(D + 1)) := eq_neg_of_add_eq_zero_left (hq j i)
      rw [hh,neg_mul_neg,inv_mul_cancel_left₀ ht]
    rw [eq]
    exact expand q u (fun b hb => ih (wt b) (hb.trans_lt hu) b rfl)

variable [Fintype ι]

/-- Polynomial interpolation on any finite set of pairwise distinct points. -/
theorem interpolation (q : ι → Arg d) (gi : Function.Injective q) (z : ι → ℝ) :
    ∃ p : Poly d, values q p = z := by
  classical
  have sep (a b : ι) : ∃ p : Poly d, eval (q a) p = 1 ∧ (a ≠ b → eval (q b) p = 0) := by
    by_cases h : a = b
    · exact ⟨1,by simp,fun ne => (ne h).elim⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (gi.ne h)
    refine ⟨((X k : Poly d) - (C (q b k) : Poly d)) * (C ((q a k - q b k)⁻¹) : Poly d),?_,?_⟩
    · simp [sub_ne_zero.mpr hk]
    · simp
  choose p pe pa using sep
  refine ⟨∑ i, C (z i) * ∏ j, p i j, ?_⟩
  funext i
  simp only [values,map_sum,map_mul,eval_C,map_prod]
  rw [Finset.sum_eq_single i]
  · simp [pe]
  · intro j _ h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (pa j i h),mul_zero]
  · simp

theorem perturbed_card (q : ι → Arg d) (gi : Function.Injective q)
    (p : Fin d → Poly d) (hp : ∀ i, (p i).totalDegree ≤ D) {t : ℝ} (ht : t ≠ 0)
    (hq : ∀ j i, eval (q j) (p i) + t * (q j i)^(D + 1) = 0) :
    Fintype.card ι ≤ ((D + 1)^d) := by
  have eq : space (D + 1) q = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨f,rfl⟩ := interpolation q gi z
    exact reduce_all q p hp ht hq f
  have h : Module.finrank ℝ (ι → ℝ) ≤ Fintype.card (Digit d (D + 1)) := finrank_le_of_span_eq_top eq
  simpa [Module.finrank_pi,Digit,Fintype.card_fun] using h

#print axioms perturbed_card

end Reduction

open Filter Set
open scoped Topology

def perturbPair (f g : Arg d → Arg d) (z : ℝ × Arg d) : ℝ × Arg d :=
  (z.1, f z.2 + z.1 • g z.2)

/-- The derivative at (0,x) sends (b,v) to (b, Df(x)v + b g(x)).
Its surjectivity makes the image of each neighborhood a neighborhood. -/
theorem perturb_open {f g : Arg d → Arg d} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {x : Arg d} (hr : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0) :
    Filter.map (perturbPair f g) (𝓝 ((0 : ℝ),x)) = 𝓝 (perturbPair f g (0,x)) := by
  have ht := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ),x))
  have hs := hasStrictFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ),x))
  have h₁ : HasStrictFDerivAt f (fderiv ℝ f x) x := hf.hasStrictFDerivAt le_rfl
  have h₂ : HasStrictFDerivAt g (fderiv ℝ g x) x := hg.hasStrictFDerivAt le_rfl
  have hd := ht.prodMk ((h₁.comp (0,x) hs).add (ht.smul (h₂.comp (0,x) hs)))
  apply hd.map_nhds_eq_of_surj
  apply LinearMap.range_eq_top.mpr
  rintro ⟨b,y⟩
  let e := (fderiv ℝ f x).toLinearMap.equivOfDetNeZero hr
  obtain ⟨v,hv⟩ := e.surjective (y - b • g x)
  change fderiv ℝ f x v = y - b • g x at hv
  refine ⟨(b,v),?_⟩
  change (b, fderiv ℝ f x v + ((0 : ℝ) • (fderiv ℝ g x v) + b • g x)) = (b,y)
  rw [zero_smul, zero_add, hv, sub_add_cancel]

theorem perturb_near {f g : Arg d → Arg d} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {x : Arg d} (hz : f x = 0) (hr : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0)
    {s : Set (Arg d)} (hs : s ∈ 𝓝 x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ y ∈ s, f y + t • g y = 0 := by
  have hm : perturbPair f g '' (Prod.snd ⁻¹' s) ∈ 𝓝 ((0 : ℝ),(0 : Arg d)) := by
    have hu : Prod.snd ⁻¹' s ∈ 𝓝 ((0 : ℝ),x) := continuousAt_snd hs
    have H := Filter.image_mem_map (m := perturbPair f g) hu
    rw [perturb_open hf hg hr] at H
    simpa only [perturbPair, hz, zero_smul, zero_add] using H
  have hline : Tendsto (fun t : ℝ => (t,(0 : Arg d))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [hline hm] with t ht
  obtain ⟨⟨a,y⟩,hy,h⟩ := ht
  change (a, f y + a • g y) = (t,0) at h
  obtain ⟨ha,hy0⟩ := Prod.mk.inj h
  exact ⟨y,hy,ha ▸ hy0⟩

/-- Use a strict nearest-site cell at each regular zero. A finite intersection
of neighborhoods of zero in the parameter provides simultaneous persistence. -/
theorem roots_eventually {f g : Arg d → Arg d} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (ι : Type) [Fintype ι] (p : ι → Arg d) (hi : Function.Injective p)
    (hz : ∀ i, f (p i) = 0) (hr : ∀ i, LinearMap.det (fderiv ℝ f (p i)).toLinearMap ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ q : ι → Arg d, Function.Injective q ∧ ∀ i, f (q i) + t • g (q i) = 0 := by
  let s (i : ι) : Set (Arg d) := {x | ∀ j, i ≠ j → dist x (p i) < dist x (p j)}
  have hs (i : ι) : s i ∈ 𝓝 (p i) := by
    change ∀ᶠ x in 𝓝 (p i), ∀ j, i ≠ j → dist x (p i) < dist x (p j)
    refine Filter.eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ h' => (h' h).elim)
    have ho : IsOpen {x : Arg d | dist x (p i) < dist x (p j)} :=
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    have he : {x : Arg d | dist x (p i) < dist x (p j)} ∈ 𝓝 (p i) :=
      ho.mem_nhds (by simpa using dist_pos.mpr (hi.ne h))
    exact Eventually.mono he (fun _ hx _ => hx)
  have H := Filter.eventually_all.mpr (fun i => perturb_near hf hg (hz i) (hr i) (hs i))
  filter_upwards [H] with t ht
  choose q hq eq using ht
  refine ⟨q,?_,eq⟩
  intro i j e
  by_contra h
  have h₁ := hq i j h
  have h₂ := hq j i (Ne.symm h)
  rw [e] at h₁
  exact (lt_asymm h₁ h₂)

theorem regular_roots_persist (D : ℕ) (f : Arg d → Arg d) (hf : ContDiff ℝ 1 f)
    (ι : Type) [Fintype ι] (g : ι → Arg d) (gi : Function.Injective g)
    (hz : ∀ i, f (g i) = 0) (hr : ∀ i, LinearMap.det (fderiv ℝ f (g i)).toLinearMap ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ ∃ q : ι → Arg d, Function.Injective q ∧
      ∀ i, f (q i) + t • (fun j => q i j ^ (D + 1)) = 0 := by
  have hp : ContDiff ℝ 1 (fun x : Arg d => fun j => x j ^ (D + 1)) :=
    contDiff_pi.mpr (fun j => (contDiff_apply ℝ ℝ j).pow (D + 1))
  have h := roots_eventually hf hp ι g gi hz hr
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  exact (hn.and (h.filter_mono nhdsWithin_le_nhds)).exists

#print axioms perturb_open
#print axioms roots_eventually
#print axioms regular_roots_persist

def system (p : Fin d → Poly d) (x : Arg d) : Arg d := fun i => eval x (p i)

theorem polynomial_smooth (p : Poly d) : ContDiff ℝ 1 (fun v : Arg d => eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (contDiff_apply ℝ ℝ i)

theorem regular_root_bound (p : Fin d → Poly d) (hp : ∀ i, (p i).totalDegree ≤ D)
    (ι : Type) [Fintype ι] (g : ι → Arg d) (gi : Function.Injective g)
    (hz : ∀ i, system p (g i) = 0) (hr : ∀ i, detAt (system p) (g i) ≠ 0) :
    Fintype.card ι ≤ (D + 1)^d := by
  have hf : ContDiff ℝ 1 (system p) := contDiff_pi.mpr fun i => polynomial_smooth (p i)
  obtain ⟨t,ht,q,hqi,hq⟩ := regular_roots_persist D (system p) hf ι g gi hz hr
  exact perturbed_card q hqi p hp ht (fun j i => congrFun (hq j) i)

/-- Multiplying each row by its own denominator preserves nonsingularity at
a solution. The identities are local, and no hypothesis is made at poles. -/
theorem clear_regular {f H den : Arg d → Arg d} {x y : Arg d}
    (hf : DifferentiableAt ℝ f x) (hd : DifferentiableAt ℝ den x)
    (hn : ∀ i, den x i ≠ 0) (he : H =ᶠ[𝓝 x] fun z => den z * (f z - y))
    (e : f x = y) (hr : detAt f x ≠ 0) : detAt H x ≠ 0 := by
  have h := hd.hasFDerivAt.mul (hf.hasFDerivAt.sub_const y)
  rw [e,sub_self,zero_smul,add_zero] at h
  have eq := (h.congr_of_eventuallyEq he).fderiv
  have hi : Function.Injective (fderiv ℝ H x).toLinearMap := by
    intro a b hab
    apply ((fderiv ℝ f x).toLinearMap.equivOfDetNeZero hr).injective
    change fderiv ℝ H x a = fderiv ℝ H x b at hab
    rw [eq] at hab
    funext i
    exact mul_left_cancel₀ (hn i) (congrFun hab i)
  exact fun hz => (LinearMap.bot_lt_ker_of_det_eq_zero hz).ne
    (LinearMap.ker_eq_bot.mpr hi).symm

end RootCount

open RootCount MvPolynomial
open scoped Topology
variable {d D : ℕ}

/-- Regular fibers after clearing a common denominator, for the global
rational charts used in the Supplement. -/
theorem rational_fibers {f : (Fin d → ℝ) → (Fin d → ℝ)} {den : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hd : Differentiable ℝ den) (hn : ∀ x, den x ≠ 0)
    (hp : ∀ y : Fin d → ℝ, ∀ i : Fin d, ∃ p : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ D ∧ ∀ x, MvPolynomial.eval x p = den x * (f x i - y i)) :
    FiberBound f Set.univ ((D + 1)^d) := by
  intro y ι _ g gi _ gy gr
  choose p pd pe using hp y
  refine regular_root_bound p pd ι g gi ?_ ?_
  · intro j
    funext i
    simp only [system,pe,gy,sub_self,mul_zero,Pi.zero_apply]
  · intro j
    exact clear_regular (den := fun z _ => den z) (hf.differentiable le_rfl (g j))
      (differentiableAt_pi.mpr fun _ => hd _) (fun _ => hn _)
      (Filter.Eventually.of_forall fun z => funext fun i => pe i z) (gy j) (gr j)

/-- S506–517. Each row has its own denominator, required to be nonzero
only on the open domain. The constant is independent of all coefficients. -/
theorem rational_fibers_on {f : (Fin d → ℝ) → (Fin d → ℝ)} {U : Set (Fin d → ℝ)}
    (hu : IsOpen U)
    (hp : ∀ i : Fin d, ∃ p q : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ D ∧ q.totalDegree ≤ D ∧
        ∀ x ∈ U, eval x q ≠ 0 ∧ f x i = eval x p / eval x q) :
    FiberBound f U ((D + 1)^d) := by
  intro y ι _ g gi gu gy gr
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
  refine regular_root_bound P hdeg ι g gi ?_ ?_
  · intro j
    rw [eq (g j) (gu j),gy,sub_self,mul_zero]
  · intro j
    have hf : DifferentiableAt ℝ f (g j) := by
      refine differentiableAt_pi.mpr fun i => ?_
      have hdiv : ContDiffAt ℝ 1 (fun z => eval z (p i) / eval z (q i)) (g j) := by
        apply ContDiffAt.div
        · exact (polynomial_smooth (p i)).contDiffAt
        · exact (polynomial_smooth (q i)).contDiffAt
        · exact (he i _ (gu j)).1
      apply (hdiv.differentiableAt le_rfl).congr_of_eventuallyEq
      exact Filter.Eventually.mono (hu.mem_nhds (gu j)) fun x hx => (he i x hx).2
    exact clear_regular (den := system q) hf
      (differentiableAt_pi.mpr fun i => (polynomial_smooth (q i)).differentiable le_rfl _)
      (fun i => (he i _ (gu j)).1) (Filter.Eventually.mono (hu.mem_nhds (gu j)) eq)
      (gy j) (gr j)

#print axioms RootCount.regular_root_bound
#print axioms RootCount.clear_regular
#print axioms rational_fibers
#print axioms rational_fibers_on
end PaperI.PlanarPacket.Projected
