import RegularOrdinarySheets
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.Module.FiniteDimension

open Filter
open scoped Topology
noncomputable section
namespace PaperI.RegularOrdinarySheet
open RegularCorrectionDerivative RegularSectionDifferential

/-- On an ordinary-coordinate section of the actual five-output level, a continuous
sheet agrees near an interior point with the analytic inverse-function chart.
Normalizing any maximal kernel direction gives its derivative and every slope bound. -/
theorem analytic_sheet_of_maximal_coordinate {k : ℕ} (S : AugmentedState k)
    (rows : Fin 5 → AugmentedCoordinateIndex k) (cols : Fin 5 → Fin 6)
    (q : Fin 5 → ℝ) (j : Fin 6) (g : ℝ → Fin 6 → ℝ) (s : ℝ)
    (hg : ContinuousAt g s)
    (heq : ∀ᶠ t in 𝓝 s, orbitOutputMap S rows (g t) = q ∧ g t j = t)
    (hpivot : ((augmentedOrbitMatrix k (augmentedPullback S (g s))).submatrix rows cols).det ≠ 0)
    (v : Fin 6 → ℝ) (hn : v ≠ 0)
    (hv : fderiv ℝ (orbitOutputMap S rows) (g s) v = 0)
    (hmax : ∀ i, |v i| ≤ |v j|) :
    AnalyticAt ℝ g s ∧ HasDerivAt g ((v j)⁻¹ • v) s ∧
      ∀ i, |deriv (fun t => g t i) s| ≤ 1 := by
  let F := orbitOutputMap S rows
  let D := fderiv ℝ F (g s)
  let J : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let H (x : Fin 6 → ℝ) := (F x, x j)
  let L := D.prod J
  have hj : v j ≠ 0 := by
    intro hz
    apply hn
    funext i
    exact abs_nonpos_iff.mp (by simpa [hz] using hmax i)
  have hsurj := orbitOutputMap_fderiv_surjective S rows cols (g s) hpivot
  have hL : Function.Surjective L := by
    rintro ⟨w,t⟩
    obtain ⟨u, hu⟩ := hsurj w
    let c := (t - u j) / v j
    refine ⟨u + c • v, Prod.ext ?_ ?_⟩
    · change D (u + c • v) = w
      change D u = w at hu
      change D v = 0 at hv
      simp [map_add, map_smul, hu, hv]
    · change u j + c * v j = t
      rw [show c * v j = t - u j from div_mul_cancel₀ _ hj]
      ring
  have heqdim : Module.finrank ℝ (Fin 6 → ℝ) = Module.finrank ℝ ((Fin 5 → ℝ) × ℝ) := by
    norm_num [Module.finrank_fin_fun, Module.finrank_prod]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) heqdim).mpr hL
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨hinj,hL⟩).toContinuousLinearEquiv
  have hf : ContDiffAt ℝ ⊤ F (g s) := (contDiff_orbitOutputMap S rows).contDiffAt
  have hH : HasStrictFDerivAt H (A : (Fin 6 → ℝ) →L[ℝ] ((Fin 5 → ℝ) × ℝ)) (g s) :=
    (hf.hasStrictFDerivAt (by simp)).prodMk J.hasStrictFDerivAt
  have haH : AnalyticAt ℝ H (g s) := hf.analyticAt.prod (J.analyticAt _)
  have hHs : H (g s) = (q,s) := Prod.ext heq.self_of_nhds.1 heq.self_of_nhds.2
  let inv := hH.localInverse H A (g s)
  have hgerm : (fun t => inv (q,t)) =ᶠ[𝓝 s] g := by
    filter_upwards [hg.tendsto.eventually hH.eventually_left_inverse, heq] with t h1 h2
    have h2' : H (g t) = (q,t) := Prod.ext h2.1 h2.2
    simpa only [← h2'] using h1
  let e := hH.toPartialHomeomorph H
  have hainv : AnalyticAt ℝ inv (q,s) := by
    rw [← hHs]
    exact e.analyticAt_symm' hH.mem_toPartialHomeomorph_source haH hH.hasFDerivAt.fderiv
  have hdi : HasFDerivAt inv (A.symm : ((Fin 5 → ℝ) × ℝ) →L[ℝ] (Fin 6 → ℝ)) (q,s) := by
    rw [← hHs]
    exact hH.to_localInverse.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (q,t)) (0,1) s :=
    (hasDerivAt_const s q).prodMk (hasDerivAt_id s)
  have hnorm : A.symm (0,1) = (v j)⁻¹ • v := by
    apply A.injective
    rw [A.apply_symm_apply]
    apply Prod.ext
    · change 0 = D ((v j)⁻¹ • v)
      change D v = 0 at hv
      simp [map_smul, hv]
    · change (1 : ℝ) = (v j)⁻¹ * v j
      simp [hj]
  have hd : HasDerivAt g ((v j)⁻¹ • v) s := by
    rw [← hnorm]
    exact (hdi.comp_hasDerivAt s hline).congr_of_eventuallyEq hgerm.symm
  refine ⟨(hainv.comp (analyticAt_const.prod analyticAt_id)).congr hgerm, hd, ?_⟩
  intro i
  rw [((hasDerivAt_pi.mp hd) i).deriv]
  change |(v j)⁻¹ * v i| ≤ 1
  rw [← div_eq_inv_mul, abs_div]
  exact (div_le_one (abs_pos.mpr hj)).mpr (hmax i)

open Set RegularOrdinarySheets

/-- A section actually furnished by the finite joint cover is analytic on the ordinary
interior of its slice domain and has all six slopes bounded by one. -/
theorem analytic_sheet_on_domain_interior {ρ : Type} [Fintype ρ] {k : ℕ}
    (S : (ρ → ℝ) → AugmentedState k) (rows : Fin 5 → AugmentedCoordinateIndex k)
    (cols : Fin 5 → Fin 6) (q : Fin 5 → ℝ) (j : Fin 6) (W : Set ((ρ ⊕ Fin 6) → ℝ))
    (C : CylindricalFiniteGraphCover 6 univ (ordinarySheetRelation W j))
    (i : Fin C.count) (x : ρ → ℝ) (s : ℝ)
    (hactive : ∀ᶠ t in 𝓝 s, Sum.elim x (fun _ : Unit => t) ∈ C.domain i)
    (hlevel : ∀ z, Sum.elim x z ∈ W → orbitOutputMap (S x) rows z = q)
    (hpivot : ∀ z, Sum.elim x z ∈ W →
      ((augmentedOrbitMatrix k (augmentedPullback (S x) z)).submatrix rows cols).det ≠ 0)
    (htan : ∀ z, Sum.elim x z ∈ W →
      IsLargestKernelCoordinate (fderiv ℝ (orbitOutputMap (S x) rows) z) j) :
    let g := fun t => C.sectionMap i (Sum.elim x (fun _ : Unit => t))
    AnalyticAt ℝ g s ∧ (∀ k, |deriv (fun t => g t k) s| ≤ 1) ∧
      ∀ᶠ t in 𝓝 s, orbitOutputMap (S x) rows (g t) = q ∧ g t j = t := by
  let p (t : ℝ) := Sum.elim x (fun _ : Unit => t)
  let g (t : ℝ) := C.sectionMap i (p t)
  have hpc : Continuous p := by
    apply continuous_pi
    rintro (l | l)
    · exact continuous_const
    · exact continuous_id
  have hc : ContinuousAt g s :=
    ((C.continuousOn i).comp hpc.continuousOn (fun _ h => h)).continuousAt hactive
  have hg : ∀ᶠ t in 𝓝 s, Sum.elim x (g t) ∈ W ∧ g t j = t := by
    filter_upwards [hactive] with t ht
    have hmem := (C.cover (p t) (mem_univ _) (g t)).mpr ⟨i, ht, rfl⟩
    change (Sum.elim (p t) (g t) ∘ _) ∈ W ∧ _ at hmem
    have heq : Sum.elim (p t) (g t) ∘
        Sum.elim (fun l => Sum.inl (Sum.inl l)) Sum.inr = Sum.elim x (g t) := by
      funext l
      cases l <;> rfl
    exact ⟨heq ▸ hmem.1, hmem.2⟩
  have heq := hg.mono (fun t h => And.intro (hlevel _ h.1) h.2)
  let D := fderiv ℝ (orbitOutputMap (S x) rows) (g s)
  have hdim : Module.finrank ℝ (Fin 5 → ℝ) < Module.finrank ℝ (Fin 6 → ℝ) := by
    norm_num [Module.finrank_fin_fun]
  obtain ⟨v, hv, hn⟩ := (LinearMap.ker D.toLinearMap).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  have h := analytic_sheet_of_maximal_coordinate (S x) rows cols q j g s hc heq
    (hpivot _ hg.self_of_nhds.1) v hn hv (htan _ hg.self_of_nhds.1 v hv)
  exact ⟨h.1, h.2.2, heq⟩

#print axioms analytic_sheet_on_domain_interior
#print axioms analytic_sheet_of_maximal_coordinate

end PaperI.RegularOrdinarySheet
