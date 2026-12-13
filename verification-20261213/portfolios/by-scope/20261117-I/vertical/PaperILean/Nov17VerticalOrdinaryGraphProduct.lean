import PaperILean.VerticalRibbonBoxes
import PaperILean.GraphIndexSums
import PaperILean.SurfaceExponentMargins
import PaperILean.StrongAtlasLiteralCounts

/-! I2576, the graph factor on the literal ordinary output roster. -/

noncomputable section
namespace PaperI.VerticalRibbon

open Set StrongAtlas StrongAtlasFixedInjectivity StrongAtlasFixedQuotientInterfaces
open StrongAtlasOutputCount DerivativeAtlasLayerIndex WideRibbon
open scoped BigOperators

local instance ordinaryGraphProductFintype (d : ℕ) : Fintype (GraphIndex false d) :=
  Fintype.ofEquiv _ (ordinaryGraphEquiv d).symm

theorem ordinaryGraphRows_eq_literal (D : ℕ) :
    ordinaryGraphRows D = GraphIndexSums.ordinaryGraph D := by
  ext p
  simp only [ordinaryGraphRows,GraphIndexSums.ordinaryGraph,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton]
  have he : ordinaryRows (D-3) = GraphIndexSums.grid (D-3) := rfl
  rw [he]
  tauto

theorem ordinaryGraphWidthProduct_filter (D : ℕ) (L W e : ℝ) :
    (∏ a : GraphIndex false D, graphVerticalWidth false D L W e a.val.1 a.val.2) =
      ∏ p ∈ GraphIndexSums.ordinaryExtra D, L^(-(p.1:ℝ))*W^(2-(p.2:ℝ)) := by
  rw [← Finset.prod_subtype (ordinaryGraphRows D)
    (fun a => graph_rows_match_atlas (D:=D) (i:=a.1) (j:=a.2))
    (fun a => graphVerticalWidth false D L W e a.1 a.2),
    ordinaryGraphRows_eq_literal, GraphIndexSums.ordinaryExtra,Finset.sdiff_eq_filter,
    Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p.1+p.2 ≤ D-2
  · simp [graphVerticalWidth, h]
  · simp [graphVerticalWidth, h]

theorem ordinaryGraphWidthProduct_exact {D : ℕ} (hD : 6≤D) {L W : ℝ}
    (hL : 0<L) (hW : 0<W) (e : ℝ) :
    (∏ a : GraphIndex false D, graphVerticalWidth false D L W e a.val.1 a.val.2) =
      L^(-SurfaceExponentMargins.x D) *
        W^(-SurfaceExponentMargins.x D+2*SurfaceExponentMargins.e D) := by
  rw [ordinaryGraphWidthProduct_filter,Finset.prod_mul_distrib,
    ← Real.rpow_sum_of_pos hL,← Real.rpow_sum_of_pos hW,Finset.sum_neg_distrib]
  change L ^ (-SurfaceExponentMargins.x D) *
      W ^ (∑ p ∈ GraphIndexSums.ordinaryExtra D, (2-(p.2:ℝ))) = _
  obtain ⟨_,_,hc,hx,_,hy,_⟩ := GraphIndexSums.graph_index_sums_stage D hD
  have hz : (∑ p ∈ GraphIndexSums.ordinaryExtra D, (2-(p.2:ℝ))) =
      -SurfaceExponentMargins.x D+2*SurfaceExponentMargins.e D := by
    have h₀ : (∑ p ∈ GraphIndexSums.ordinaryExtra D, (2-(p.2:ℝ))) =
        -(∑ p ∈ GraphIndexSums.ordinaryExtra D, ((p.2:ℝ)-2)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [h₀,hy,SurfaceExponentMargins.x,SurfaceExponentMargins.e,hx,hc]
    ring
  rw [hz]

end PaperI.VerticalRibbon
