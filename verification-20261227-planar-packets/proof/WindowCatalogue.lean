import WindowCount
import PhysicalCatalogue
import PacketOwners

/-! S125 and S595–602 on the actual axis fiber of the finite catalogue.
Empty fibers, closed faces of enlarged cells, and the cap boundary are allowed. -/
noncomputable section
open PaperI.PlanarReconstruction Set
open scoped Classical
namespace PaperI.PlanarPacket.Projected
open Retained

def parentsAt (l η ζ a b : ℝ) : Finset (Catalogue l η ζ) :=
  Finset.univ.filter (fun i => catalogueAxes l (η/240) i.val = (a,b))

def occurs (l η ζ R L K h : ℝ) (k : Label) (ξ : Fin 9 → ℝ)
    (i : Catalogue l η ζ) :=
  packetWindow R L K h k (catalogueCenter l (η/240) (η/240) ζ i.val)
    (catalogueFrame l (η/240) (η/240) i.val) ξ

theorem parentsAt_mem {l η ζ a b : ℝ} {i : Catalogue l η ζ}
    (hi : i ∈ parentsAt l η ζ a b) :
    i.val ∈ catalogueAxisFibre l (η/240) ζ a b :=
  Finset.mem_filter.mpr ⟨i.property,(Finset.mem_filter.mp hi).2⟩

theorem catalogue_overlap
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    (L A η : ℝ) (ha : 0 < A) (hη : 0 < η) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧
    ∀ {T : Finset Label} {M h κ R ζ : ℝ} (a b K : ℝ) (k : Label) (ξ : Fin 9 → ℝ),
      0 < κ → 2 ≤ R → SourceCatalogueGeometry κ η R ζ →
      0 < a → a ≤ b → b ≤ 1 → 2 ≤ K → 0 < ζ → ζ ≤ 1 →
      Enlarged T M (1/4) h A → k ∈ keep T M (1/4) h b →
      let l := κ/(2*R)
      (∑ i ∈ parentsAt l η ζ a b, if occurs l η ζ R L K h k ξ i then (1:ℝ) else 0)
        ≤ D * K^E / ζ^3 := by
  obtain ⟨D,E,hD,hE,hov⟩ := window_overlap qe pc L A 3 (η/480) ha
    (by norm_num) (by positivity)
  refine ⟨D,E,hD,hE,?_⟩
  intro T M h κ R ζ a b K k ξ hκ hR hg h₁ hab h₂ hK hζ hζ' he hk l
  obtain ⟨hr,hs,hij,hx,hf,hc⟩ := axis_geometry hκ hη hR hg h₁ hab
  let S := (parentsAt l η ζ a b).filter (occurs l η ζ R L K h k ξ)
  let i : S → LibraryIndex := fun x => x.val.val
  have hi (x : S) : i x ∈ catalogueAxisFibre l (η/240) ζ a b :=
    parentsAt_mem (Finset.mem_filter.mp x.property).1
  have hbp := h₁.trans_le hab
  have ht : 0 < a/b := div_pos h₁ hbp
  have hd : a ≤ a/b := (le_div_iff₀ hbp).mpr (mul_le_of_le_one_right h₁.le h₂)
  have hk' : k ∈ keep T M (1/4) h (a/(a/b)) := by
    rwa [show a/(a/b) = b by field_simp]
  let ann := {q : Fin 9 → ℝ | R ≤ 1 + coordinateL2Norm q ∧ 1 + coordinateL2Norm q < 2*R}
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  change (S.card : ℝ) ≤ _
  rw [← Fintype.card_coe]
  refine hov a (a/b) K ζ k ann ξ (fun x : S => catalogueAngle l (η/240) (i x))
    (fun x => (i x).2.2) he hk' ht ((div_le_one hbp).mpr hab) hd hK hζ hζ'
    (fun x => hr _ (hi x)) (fun x y => hs _ (hi x) _ (hi y))
    (fun x y e f => Subtype.ext (Subtype.ext (hij _ (hi x) _ (hi y) e f))) ?_ ?_
  · intro x
    exact (congrArg norm (hc _ (hi x))).symm.trans_le (hx _ (hi x))
  · intro x
    dsimp only
    rw [← hc _ (hi x),← hf _ (hi x)]
    exact (Finset.mem_filter.mp x.property).2

#print axioms parentsAt_mem
#print axioms catalogue_overlap
end PaperI.PlanarPacket.Projected
