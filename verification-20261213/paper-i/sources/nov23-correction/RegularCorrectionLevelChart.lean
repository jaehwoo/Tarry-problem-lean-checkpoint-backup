import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Local level-set topology for I1424. The five transverse coordinates are
represented by the first product factor and the free coordinate by the second.
The full-rank case is locally isolated. -/

namespace PaperI.RegularCorrectionLevelChart

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A square invertible transverse block gives an invertible product block
after retaining the free coordinate as an additional output. -/
private noncomputable def blockEquiv (A : E ≃L[ℝ] F) (B : ℝ →L[ℝ] F) :
    (E × ℝ) ≃L[ℝ] (F × ℝ) where
  toFun x := (A x.1 + B x.2, x.2)
  invFun y := (A.symm (y.1 - B y.2), y.2)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by
    ext <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' c x := by
    apply Prod.ext
    · change A (c • x.1) + B (c • x.2) = c • (A x.1 + B x.2)
      rw [A.map_smul, B.map_smul, smul_add]
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The five-output level near a point with an invertible transverse derivative
is a graph over the free coordinate, with both inclusion directions as germs. -/
theorem exists_local_level_graph
    (f : E × ℝ → F) (a : E × ℝ) (A : E ≃L[ℝ] F) (B : ℝ →L[ℝ] F)
    (hf : HasStrictFDerivAt f
      ((A : E →L[ℝ] F).comp (ContinuousLinearMap.fst ℝ E ℝ) +
        B.comp (ContinuousLinearMap.snd ℝ E ℝ)) a) :
    ∃ ψ : ℝ → E, ContinuousAt ψ a.2 ∧ ψ a.2 = a.1 ∧
      (∀ᶠ t in 𝓝 a.2, f (ψ t, t) = f a) ∧
      (∀ᶠ x in 𝓝 a, f x = f a ↔ x.1 = ψ x.2) := by
  let H : E × ℝ → F × ℝ := fun x => (f x, x.2)
  have hH : HasStrictFDerivAt H (blockEquiv A B : (E × ℝ) →L[ℝ] F × ℝ) a := by
    convert hf.prodMk (ContinuousLinearMap.snd ℝ E ℝ).hasStrictFDerivAt using 1
  let inv := hH.localInverse H (blockEquiv A B) a
  let ψ : ℝ → E := fun t => (inv (f a, t)).1
  have hcont : ContinuousAt (fun t : ℝ => (f a, t)) a.2 :=
    continuousAt_const.prodMk continuousAt_id
  have hright : ∀ᶠ t in 𝓝 a.2, H (inv (f a, t)) = (f a, t) :=
    hcont.tendsto.eventually hH.eventually_right_inverse
  have hinva : inv (f a, a.2) = a := hH.localInverse_apply_image
  have hgraph : ∀ᶠ t in 𝓝 a.2, f (ψ t, t) = f a := by
    filter_upwards [hright] with t ht
    have ht' : (inv (f a, t)).2 = t := congrArg Prod.snd ht
    have hf' : f (inv (f a, t)) = f a := congrArg Prod.fst ht
    have hp : (ψ t, t) = inv (f a, t) := Prod.ext rfl ht'.symm
    exact (congrArg f hp).trans hf'
  have hi : ContinuousAt inv (f a, a.2) := hH.localInverse_continuousAt
  refine ⟨ψ, continuousAt_fst.comp (hi.comp hcont),
    congrArg Prod.fst hinva, hgraph, ?_⟩
  filter_upwards [hH.eventually_left_inverse, continuousAt_snd.tendsto.eventually hgraph]
    with x hleft hg
  constructor
  · intro hx
    change inv (f x, x.2) = x at hleft
    rw [hx] at hleft
    exact (congrArg Prod.fst hleft).symm
  · intro hx
    change f (ψ x.2, x.2) = f a at hg
    rw [← hx] at hg
    exact hg

/-- A full-rank output map isolates its level locally. -/
theorem eventually_level_eq_self
    (f : E → F) (a : E) (A : E ≃L[ℝ] F)
    (hf : HasStrictFDerivAt f (A : E →L[ℝ] F) a) :
    ∀ᶠ x in 𝓝 a, f x = f a ↔ x = a := by
  filter_upwards [hf.eventually_left_inverse] with x hx
  constructor
  · intro h
    rw [h, hf.localInverse_apply_image] at hx
    exact hx.symm
  · rintro rfl
    rfl

#print axioms exists_local_level_graph
#print axioms eventually_level_eq_self

end PaperI.RegularCorrectionLevelChart
