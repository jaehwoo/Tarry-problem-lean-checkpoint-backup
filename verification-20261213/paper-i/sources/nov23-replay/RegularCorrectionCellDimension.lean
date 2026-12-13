import PaperILean.PublishedSemialgebraicCellDecomposition
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-! A cell in the selected five-output fiber has dimension at most one if
each point admits a local continuous injective real coordinate. -/

noncomputable section
namespace PaperI.RegularCorrectionPacking
open Set Metric

private theorem not_middle_value_of_not_mem_segment {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) {f : E → ℝ}
    (hcont : ContinuousOn f U) (hinj : InjOn f U) {a b c : E}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hout : c ∉ segment ℝ a b) :
    ¬ (f a ≤ f c ∧ f c ≤ f b) := by
  intro h
  have hsub := hU.segment_subset ha hb
  have hpc := (convex_segment (𝕜 := ℝ) a b).isPreconnected
  obtain ⟨z, hz, hzf⟩ := hpc.intermediate_value (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b) (hcont.mono hsub) h
  exact hout (hinj (hsub hz) hc hzf ▸ hz)

private theorem no_open_real_coordinate_of_two_le {d : ℕ} (hd : 2 ≤ d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hn : U.Nonempty) {f : (Fin d → ℝ) → ℝ}
    (hcont : ContinuousOn f U) (hinj : InjOn f U) : False := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let y := x + Pi.single i δ
  let z := x + Pi.single j δ
  have hx' : x ∈ ball x ε := mem_ball_self hε
  have hp (k : Fin d) : x + Pi.single k δ ∈ ball x ε := by
    simpa [mem_ball, dist_eq_norm, Pi.norm_single, Real.norm_eq_abs, abs_of_pos hδ] using
      (show δ < ε by dsimp [δ]; linarith)
  have hy' : y ∈ ball x ε := hp i
  have hz' : z ∈ ball x ε := hp j
  have hxy : y ∉ segment ℝ x z := by
    rintro ⟨a,b,_,_,hab,heq⟩
    have h := congrFun heq i
    simp [y,z,Pi.single_apply,Ne.symm hij,Pi.smul_apply,smul_eq_mul] at h
    nlinarith only [h, congrArg (fun t : ℝ => t * x i) hab, hδ]
  have hxz : z ∉ segment ℝ x y := by
    rintro ⟨a,b,_,_,hab,heq⟩
    have h := congrFun heq j
    simp [y,z,Pi.single_apply,hij,Pi.smul_apply,smul_eq_mul] at h
    nlinarith only [h, congrArg (fun t : ℝ => t * x j) hab, hδ]
  have hyz : x ∉ segment ℝ y z := by
    rintro ⟨a,b,_,_,hab,heq⟩
    have hi := congrFun heq i
    have hj := congrFun heq j
    simp [y,z,Pi.single_apply,hij,Ne.symm hij,Pi.smul_apply,smul_eq_mul] at hi hj
    have h1 : a * δ = 0 := by nlinarith only [hi, congrArg (fun t : ℝ => t * x i) hab]
    have h2 : b * δ = 0 := by nlinarith only [hj, congrArg (fun t : ℝ => t * x j) hab]
    have ha : a = 0 := (mul_eq_zero.mp h1).resolve_right hδ.ne'
    have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right hδ.ne'
    linarith only [ha,hb,hab]
  have hm {a b c : Fin d → ℝ} := not_middle_value_of_not_mem_segment (convex_ball x ε)
    (hcont.mono hball) (hinj.mono hball) (a := a) (b := b) (c := c)
  have h1 := hm hx' hz' hy' hxy
  have h2 := hm hx' hy' hz' hxz
  have h3 := hm hy' hz' hx' hyz
  have h4 := hm hz' hx' hy' (by rwa [segment_symm])
  have h5 := hm hy' hx' hz' (by rwa [segment_symm])
  have h6 := hm hz' hy' hx' (by rwa [segment_symm])
  by_cases hAB : f x ≤ f y
  · by_cases hBC : f y ≤ f z
    · exact h1 ⟨hAB,hBC⟩
    by_cases hAC : f x ≤ f z
    · exact h2 ⟨hAC,(not_le.mp hBC).le⟩
    · exact h6 ⟨(not_le.mp hAC).le,hAB⟩
  · by_cases hAC : f x ≤ f z
    · exact h3 ⟨(not_le.mp hAB).le,hAC⟩
    by_cases hBC : f y ≤ f z
    · exact h5 ⟨hBC,(not_le.mp hAC).le⟩
    · exact h4 ⟨(not_le.mp hBC).le,(not_le.mp hAB).le⟩

/-- Actual cube charts used by the project's semialgebraic decomposition have
dimension at most one on any set with a continuous injective local real
coordinate at each point. -/
theorem cell_dimension_le_one_of_local_coordinate {α : Type*} {S : Set (α → ℝ)}
    (C : SemialgebraicCellDecomposition S)
    (hlocal : ∀ x ∈ S, ∃ U : Set (α → ℝ), IsOpen U ∧ x ∈ U ∧
      ∃ f : (α → ℝ) → ℝ, ContinuousOn f (U ∩ S) ∧ InjOn f (U ∩ S))
    (i : Fin C.count) : C.dimension i ≤ 1 := by
  classical
  by_contra! hn
  let d := C.dimension i
  let p := C.chart i
  obtain ⟨x,hx⟩ := openUnitCube_nonempty d
  let x₀ : openUnitCube d := ⟨x,hx⟩
  have hxS : (p x₀).val ∈ S := C.subset i (p x₀).property
  obtain ⟨U,hU,hUx,f,hfc,hfi⟩ := hlocal (p x₀).val hxS
  let V : Set (openUnitCube d) := (fun a => (p a).val) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_subtype_val.comp p.continuous)
  let W : Set (Fin d → ℝ) := Subtype.val '' V
  have hCube : IsOpen (openUnitCube d) := by
    have ho : IsOpen (Set.pi (Set.univ : Set (Fin d)) (fun _ => Set.Ioo (0 : ℝ) 1)) :=
      isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
    convert ho using 1
    ext a
    simp [openUnitCube, Set.pi]
  have hW : IsOpen W := hCube.isOpenMap_subtype_val _ hV
  have hWcube : W ⊆ openUnitCube d := fun _ ⟨a,_,he⟩ => he ▸ a.property
  let lift : W → openUnitCube d := fun a => ⟨a.val, hWcube a.property⟩
  have hlift : Continuous lift := continuous_subtype_val.subtype_mk _
  have hWV (a : W) : lift a ∈ V := by
    obtain ⟨b,hb,hba⟩ := a.property
    have he : b = lift a := Subtype.ext hba
    exact he ▸ hb
  let F : (Fin d → ℝ) → ℝ := fun a =>
    if h : a ∈ W then f (p (lift ⟨a,h⟩)).val else 0
  have hrestriction (a : W) : F a.val = f (p (lift a)).val := by simp [F,a.property]
  have hmaps (a : W) : (p (lift a)).val ∈ U ∩ S :=
    ⟨hWV a, C.subset i (p (lift a)).property⟩
  have hF : ContinuousOn F W := by
    apply continuousOn_iff_continuous_restrict.mpr
    change Continuous (fun a : W => F a.val)
    simp_rw [hrestriction]
    exact hfc.comp_continuous (continuous_subtype_val.comp (p.continuous.comp hlift)) hmaps
  have hFi : InjOn F W := by
    intro a ha b hb hEq
    rw [show F a = _ from hrestriction ⟨a,ha⟩, show F b = _ from hrestriction ⟨b,hb⟩] at hEq
    have hP := hfi (hmaps ⟨a,ha⟩) (hmaps ⟨b,hb⟩) hEq
    exact congrArg Subtype.val (p.injective (Subtype.ext hP))
  exact no_open_real_coordinate_of_two_le (show 2 ≤ d by omega) hW
    ⟨x, x₀, hUx, rfl⟩ hF hFi

/-- The inverse-function theorem on the five selected outputs together with
one transverse coordinate supplies the local fiber coordinate. -/
theorem five_output_cell_dimension_le_one {S : Set (Fin 6 → ℝ)}
    (C : SemialgebraicCellDecomposition S) (F : (Fin 6 → ℝ) → (Fin 5 → ℝ))
    (q : Fin 5 → ℝ) (hfiber : ∀ x ∈ S, F x = q)
    (hderiv : ∀ x ∈ S, ∃ t : (Fin 6 → ℝ) → ℝ, Continuous t ∧
      ∃ L : (Fin 6 → ℝ) ≃L[ℝ] ((Fin 5 → ℝ) × ℝ),
        HasStrictFDerivAt (fun y => (F y, t y)) L.toContinuousLinearMap x)
    (i : Fin C.count) : C.dimension i ≤ 1 := by
  apply cell_dimension_le_one_of_local_coordinate C _ i
  intro x hx
  obtain ⟨t,ht,L,hL⟩ := hderiv x hx
  let e := hL.toPartialHomeomorph (fun y => (F y, t y))
  refine ⟨e.source, e.open_source, hL.mem_toPartialHomeomorph_source, t, ht.continuousOn, ?_⟩
  intro a ha b hb hab
  apply e.injOn ha.1 hb.1
  change (F a, t a) = (F b, t b)
  exact Prod.ext ((hfiber a ha.2).trans (hfiber b hb.2).symm) hab

/-- At a rank-five point, some ordinary coordinate detects a nonzero vector
in the kernel of the selected projected derivative, and gives a transverse
coordinate. The chosen index can depend on the base point. -/
theorem five_output_cell_dimension_of_surjective_derivative {S : Set (Fin 6 → ℝ)}
    (C : SemialgebraicCellDecomposition S) (F : (Fin 6 → ℝ) → (Fin 5 → ℝ))
    (q : Fin 5 → ℝ) (hfiber : ∀ x ∈ S, F x = q)
    (hderiv : ∀ x ∈ S, ∃ D : (Fin 6 → ℝ) →L[ℝ] (Fin 5 → ℝ),
      HasStrictFDerivAt F D x ∧ Function.Surjective D)
    (i : Fin C.count) : C.dimension i ≤ 1 := by
  apply five_output_cell_dimension_le_one C F q hfiber _ i
  intro x hx
  obtain ⟨D,hD,hsurj⟩ := hderiv x hx
  have hnot : ¬ Function.Injective D := by
    intro hinj
    let e := LinearEquiv.ofBijective D.toLinearMap ⟨hinj,hsurj⟩
    have h := e.finrank_eq
    norm_num [Module.finrank_fin_fun] at h
  obtain ⟨a,b,hab,hab'⟩ := Function.not_injective_iff.mp hnot
  let v := a - b
  have hv : v ≠ 0 := sub_ne_zero.mpr hab'
  have hDv : D v = 0 := by simpa only [v,map_sub,sub_eq_zero] using hab
  obtain ⟨j,hvj⟩ : ∃ j : Fin 6, v j ≠ 0 := by
    by_contra! hz
    exact hv (funext hz)
  let p : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let L := D.prod p
  have hLsurj : Function.Surjective L := by
    rintro ⟨w,s⟩
    obtain ⟨u,hu⟩ := hsurj w
    let c := (s - u j) / v j
    refine ⟨u + c • v, Prod.ext ?_ ?_⟩
    · change D (u + c • v) = w
      simp [map_add,hu,hDv]
    · change u j + c * v j = s
      rw [show c * v j = s - u j by exact div_mul_cancel₀ _ hvj]
      ring
  have heq : Module.finrank ℝ (Fin 6 → ℝ) =
      Module.finrank ℝ ((Fin 5 → ℝ) × ℝ) := by
    norm_num [Module.finrank_fin_fun,Module.finrank_prod]
  have hLinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) heq).mpr hLsurj
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hLinj,hLsurj⟩).toContinuousLinearEquiv
  exact ⟨p,p.continuous,e,hD.prodMk p.hasStrictFDerivAt⟩

/-- A zero-dimensional cell of a mixed-dimensional fiber is still a point. -/
theorem point_cell_subsingleton {α : Type*} {S : Set (α → ℝ)}
    (C : SemialgebraicCellDecomposition S) (i : Fin C.count)
    (hi : C.dimension i = 0) : Subsingleton (C.cell i) := by
  haveI : Subsingleton (openUnitCube (C.dimension i)) := hi ▸ openUnitCube_zero_subsingleton
  exact (C.chart i).symm.injective.subsingleton

end PaperI.RegularCorrectionPacking

#print axioms PaperI.RegularCorrectionPacking.cell_dimension_le_one_of_local_coordinate
#print axioms PaperI.RegularCorrectionPacking.five_output_cell_dimension_le_one
#print axioms PaperI.RegularCorrectionPacking.five_output_cell_dimension_of_surjective_derivative
#print axioms PaperI.RegularCorrectionPacking.point_cell_subsingleton
