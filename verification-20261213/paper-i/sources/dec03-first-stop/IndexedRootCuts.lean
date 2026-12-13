import RootRealCuts
import OrderedCutFamily

open Set BigOperators MvPolynomial

namespace PaperI.RegularRootCut

theorem realPartCuts_family_sign {ρ ι : Type} [Fintype ρ] [Fintype ι] {d : ℕ}
    (hQE : PublishedRealSemialgebraicity) (c : ι → Fin d → MvPolynomial ρ ℝ) :
    HasPolynomialSignDescription (⋃ i, realPartCuts (c i)) :=
  hQE.finite_sign_description _ (cad_definable_finite_iUnion
    (fun i => hasPolynomialSignDescription_definable (realPartCuts_sign hQE (c i))))

theorem realPartCuts_family_finite {ρ ι : Type} [Fintype ι] {d : ℕ}
    (c : ι → Fin d → MvPolynomial ρ ℝ) (p : ρ → ℝ) :
    (projectionFiber (⋃ i, realPartCuts (c i)) p).Finite := by
  have h : projectionFiber (⋃ i, realPartCuts (c i)) p =
      ⋃ i, projectionFiber (realPartCuts (c i)) p := by
    ext w
    simp [projectionFiber]
  rw [h]
  exact finite_iUnion fun i => realPartCuts_finite (c i) p

/-- Endpoints and all interior real parts of the complex roots of a supplied
finite family of real polynomials, indexed in nondecreasing Borel order.
The coefficients are only assumed measurable. Their degrees may drop and
a specialization to the zero polynomial contributes no cut. -/
theorem indexed_real_part_cuts (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hQE : PublishedRealSemialgebraicity) {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {d : ℕ} (coeff : ι → Fin d → Ω → ℝ) (hcoeff : ∀ i j, Measurable (coeff i j))
    (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b) :
    ∃ n, ∃ cut : Fin (n+2) → Ω → ℝ, (∀ j, Measurable (cut j)) ∧
      (∀ ω, Monotone (fun j => cut j ω)) ∧
      ∀ ω t, (∃ j, cut j ω = t) ↔ t = a ω ∨ t = b ω ∨
        (t ∈ Ioo (a ω) (b ω) ∧ ∃ i, ∃ z ∈
          (∑ j : Fin d, Polynomial.monomial j.val (coeff i j ω : ℂ)).roots, z.re = t) := by
  classical
  let ρ := (ι × Fin d) ⊕ Bool
  let param (ω : Ω) : ρ → ℝ := Sum.elim (fun (i,j) => coeff i j ω) (fun tag => if tag then b ω else a ω)
  have hp : Measurable param := by
    apply measurable_pi_iff.mpr
    rintro (⟨i,j⟩ | tag)
    · exact hcoeff i j
    · cases tag
      · exact ha
      · exact hb
  let c (i : ι) (j : Fin d) : MvPolynomial ρ ℝ := X (Sum.inl (i,j))
  let l (v : ρ → ℝ) := v (.inr false)
  let r (v : ρ → ℝ) := v (.inr true)
  obtain ⟨n, u, hum, huo, hu⟩ := RegularCutFamily.indexed_cuts_of_semialgebraic_relation
    hCAD hQE univ (⋃ i, realPartCuts (c i)) ⟨_, polynomialSignDetermined_univ⟩
    (realPartCuts_family_sign hQE c) (fun p _ => realPartCuts_family_finite c p)
    l r (measurable_pi_apply _) (measurable_pi_apply _)
  refine ⟨n, fun j ω => u j (param ω), fun j => (hum j).comp hp, fun ω => huo (param ω), ?_⟩
  intro ω t
  rw [hu (param ω) (mem_univ _) t]
  simp [l,r,param,projectionFiber,realPartCuts,specialized,c,Function.comp_def]

#print axioms realPartCuts_family_sign
#print axioms realPartCuts_family_finite
#print axioms indexed_real_part_cuts

end PaperI.RegularRootCut
