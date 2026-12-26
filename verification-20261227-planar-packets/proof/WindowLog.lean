import WindowCatalogue

/-! S132 and S720. The cost of the mesh is one extra power of K for
every fixed positive β. Its constant can depend on β, its exponent cannot. -/
noncomputable section
open PaperI.PlanarReconstruction Filter
open scoped Classical
namespace PaperI.PlanarPacket.Projected
open Retained

def overlap (κ η R ζ L K h : ℝ) (a b : ℝ) (k : Label) (ξ : Fin 9 → ℝ) : ℝ :=
  let l := κ/(2*R)
  ∑ i ∈ parentsAt l η ζ a b, if occurs l η ζ R L K h k ξ i then (1:ℝ) else 0

theorem log_overlap
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    {L A η CX c₁ c₂ eps : ℝ} (ha : 0 < A) (hη : 0 < η) (hx : 2 ≤ CX)
    (h₁ : 0 < c₁) (h₂ : 0 < c₂) (he : 0 < eps) :
    ∃ E : ℝ, 0 < E ∧ ∀ β : ℝ, 0 < β → ∃ B : ℝ, 0 < B ∧
    ∀ {T : Finset Label} {M h κ R : ℝ} (a b : ℝ) (k : Label) (ξ : Fin 9 → ℝ),
      let ζ := c₂*(c₁*(eps/(Real.log (CX*R))^2))
      0 < κ → 2 ≤ R → SourceCatalogueGeometry κ η R ζ →
      0 < a → a ≤ b → b ≤ 1 → 2 ≤ R^β → 0 < ζ → ζ ≤ 1 →
      Enlarged T M (1/4) h A → k ∈ keep T M (1/4) h b →
      overlap κ η R ζ L (R^β) h a b k ξ ≤ B * (R^β)^E := by
  obtain ⟨D,E,hD,hE,ho⟩ := catalogue_overlap qe pc L A η ha hη
  refine ⟨E+1,by linarith,?_⟩
  intro β hβ
  let P := (c₂*c₁*eps)⁻¹
  let e : ℝ := β / ((2*3:ℕ) + (1:ℝ))
  have hp : 0 < P := by unfold P; positivity
  have he' : 0 < e := by unfold e; positivity
  have hc : 0 < CX := by linarith
  refine ⟨D * P^3 * (CX^e/e)^(2*3:ℕ),by positivity,?_⟩
  intro T M h κ R a b k ξ ζ hκ hR hg hpa hab hb hk hζ hζ' hen hm
  have hmesh : ζ⁻¹ ≤ P * Real.log (CX*R)^2 := by
    unfold P ζ
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    exact le_of_eq (by ring)
  have h0 : overlap κ η R ζ L (R^β) h a b k ξ ≤ D * (ζ⁻¹)^3 * (R^β)^E := by
    refine (ho a b _ k ξ hκ hR hg hpa hab hb hk hζ hζ' hen hm).trans_eq ?_
    rw [inv_pow,div_eq_mul_inv]; ring
  exact overlap_exponent 3 (by linarith : 1 ≤ R) (by linarith : 1 ≤ CX)
    hβ hζ hp.le hD.le rfl hmesh h0

#print axioms log_overlap
end PaperI.PlanarPacket.Projected
