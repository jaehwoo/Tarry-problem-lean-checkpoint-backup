import QPoly
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Determinant

/-! Persistence of any finite family of distinct regular zeros. The parameter
can be common to the whole family. No compactness of the full zero set is used. -/
noncomputable section
namespace PaperII.Chart
open Filter Set
open scoped Topology

def perturbPair (f g : Arg → Arg) (z : ℝ × Arg) : ℝ × Arg :=
  (z.1, f z.2 + z.1 • g z.2)

/-- The derivative at (0,x) sends (b,v) to (b, Df(x)v + b g(x)).
Its surjectivity makes the image of each neighborhood a neighborhood. -/
theorem perturb_open {f g : Arg → Arg} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {x : Arg} (hr : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0) :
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

theorem perturb_near {f g : Arg → Arg} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {x : Arg} (hz : f x = 0) (hr : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0)
    {s : Set Arg} (hs : s ∈ 𝓝 x) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ y ∈ s, f y + t • g y = 0 := by
  have hm : perturbPair f g '' (Prod.snd ⁻¹' s) ∈ 𝓝 ((0 : ℝ),(0 : Arg)) := by
    have hu : Prod.snd ⁻¹' s ∈ 𝓝 ((0 : ℝ),x) := continuousAt_snd hs
    have H := Filter.image_mem_map (m := perturbPair f g) hu
    rw [perturb_open hf hg hr] at H
    simpa only [perturbPair, hz, zero_smul, zero_add] using H
  have hline : Tendsto (fun t : ℝ => (t,(0 : Arg))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [hline hm] with t ht
  obtain ⟨⟨a,y⟩,hy,h⟩ := ht
  change (a, f y + a • g y) = (t,0) at h
  obtain ⟨ha,hy0⟩ := Prod.mk.inj h
  exact ⟨y,hy,ha ▸ hy0⟩

/-- Use a strict nearest-site cell at each regular zero. A finite intersection
of neighborhoods of zero in the parameter provides simultaneous persistence. -/
theorem roots_eventually {f g : Arg → Arg} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (ι : Type) [Fintype ι] (p : ι → Arg) (hi : Function.Injective p)
    (hz : ∀ i, f (p i) = 0) (hr : ∀ i, LinearMap.det (fderiv ℝ f (p i)).toLinearMap ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ q : ι → Arg, Function.Injective q ∧ ∀ i, f (q i) + t • g (q i) = 0 := by
  let s (i : ι) : Set Arg := {x | ∀ j, i ≠ j → dist x (p i) < dist x (p j)}
  have hs (i : ι) : s i ∈ 𝓝 (p i) := by
    change ∀ᶠ x in 𝓝 (p i), ∀ j, i ≠ j → dist x (p i) < dist x (p j)
    refine Filter.eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ h' => (h' h).elim)
    have ho : IsOpen {x : Arg | dist x (p i) < dist x (p j)} :=
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    have he : {x : Arg | dist x (p i) < dist x (p j)} ∈ 𝓝 (p i) :=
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

theorem regular_roots_persist (f : Arg → Arg) (hf : ContDiff ℝ 1 f)
    (ι : Type) [Fintype ι] (g : ι → Arg) (gi : Function.Injective g)
    (hz : ∀ i, f (g i) = 0) (hr : ∀ i, LinearMap.det (fderiv ℝ f (g i)).toLinearMap ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ ∃ q : ι → Arg, Function.Injective q ∧
      ∀ i, f (q i) + t • (fun j => q i j ^ 9) = 0 := by
  have hp : ContDiff ℝ 1 (fun x : Arg => fun j => x j ^ 9) :=
    contDiff_pi.mpr (fun j => (contDiff_apply ℝ ℝ j).pow 9)
  have h := roots_eventually hf hp ι g gi hz hr
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  exact (hn.and (h.filter_mono nhdsWithin_le_nhds)).exists

#print axioms perturb_open
#print axioms roots_eventually
#print axioms regular_roots_persist
