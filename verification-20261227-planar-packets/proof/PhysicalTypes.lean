import PacketOwners

/-! S123–132 and S720. Keep a type exactly when the short side is in
the retained range and its cell is kept at the actual long side. All
types and cardinality estimates precede the frequency parameter. -/
noncomputable section
open PaperI.PlanarReconstruction PaperI.PlanarRegularized
open scoped Classical
namespace PaperI.PlanarPacket.Projected
open Retained

def types (κ η R ζ D : ℝ) (T : Finset Label) (M h : ℝ) : Finset ((ℝ × ℝ) × Label) :=
  ((sourceCatalogueAxisPairs κ η R ζ) ×ˢ T).filter
    (fun t => shortRange D R t.1.1 ∧ t.2 ∈ keep T M (1/4) h t.1.2)

variable {κ η R ζ D M h a b Ccount CX : ℝ} {T : Finset Label} {k : Label}

theorem mem_types {t : (ℝ × ℝ) × Label} :
    t ∈ types κ η R ζ D T M h ↔
      (t.1 ∈ sourceCatalogueAxisPairs κ η R ζ ∧ t.2 ∈ T) ∧
      shortRange D R t.1.1 ∧ t.2 ∈ keep T M (1/4) h t.1.2 := by
  simp only [types, Finset.mem_filter, Finset.mem_product]

theorem types_count (D : ℝ) (T : Finset Label) (M h : ℝ)
    (hc : ((sourceCatalogueAxisPairs κ η R ζ).card : ℝ) ≤ Ccount*(sourceLogScale CX R)^2) :
    ((types κ η R ζ D T M h).card : ℝ) ≤ (Ccount*T.card)*(sourceLogScale CX R)^2 := by
  have hu : (types κ η R ζ D T M h).card ≤ ((sourceCatalogueAxisPairs κ η R ζ) ×ˢ T).card :=
    Finset.card_filter_le _ _
  rw [Finset.card_product] at hu
  have hr : ((types κ η R ζ D T M h).card : ℝ) ≤
      ((sourceCatalogueAxisPairs κ η R ζ).card : ℝ) * T.card := by exact_mod_cast hu
  exact hr.trans ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans_eq (by ring))

theorem type_axes (hg : SourceCatalogueGeometry κ η R ζ)
    (ht : ((a,b),k) ∈ types κ η R ζ D T M h) :
    κ/(2*R) ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ shortRange D R a ∧ k ∈ keep T M (1/4) h b := by
  obtain ⟨⟨hp,_⟩,hs,hk⟩ := mem_types.mp ht
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
  change catalogueAxes (κ/(2*R)) (η/240) i = (a,b) at he
  obtain ⟨hl,hab,hb,_⟩ := hg.1 i hi
  rw [he] at hl hab hb
  exact ⟨hl,hab,hb,hs,hk⟩

theorem type_state_count (hg : SourceCatalogueGeometry κ η R ζ)
    (ht : ((a,b),k) ∈ types κ η R ζ D T M h) (ha : 0 < a) :
    ((catalogueAxisFibre (κ/(2*R)) (η/240) ζ a b).card : ℝ) ≤
      (576*Real.pi/(η/240))*ζ⁻¹^2*(a/b)⁻¹*(a*b)⁻¹ := by
  obtain ⟨_,hab,hb,_⟩ := type_axes hg ht
  exact hg.2.2 a b ha hab hb

theorem type_state_log (hg : SourceCatalogueGeometry κ η R ζ)
    (ht : ((a,b),k) ∈ types κ η R ζ D T M h) (ha : 0 < a)
    {eps c₁ c₂ : ℝ} (hz : ζ = c₂*(c₁*(eps/(Real.log (CX*R))^2))) :
    ((catalogueAxisFibre (κ/(2*R)) (η/240) ζ a b).card : ℝ) ≤
      (576*Real.pi/(η/240)*(c₂*c₁*eps)⁻¹^2)*(sourceLogScale CX R)^4*(a/b)⁻¹*(a*b)⁻¹ := by
  refine (type_state_count hg ht ha).trans_eq ?_
  rw [hz]
  unfold sourceLogScale
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_pow]
  ring

#print axioms mem_types
#print axioms types_count
#print axioms type_axes
#print axioms type_state_count
#print axioms type_state_log
end PaperI.PlanarPacket.Projected
