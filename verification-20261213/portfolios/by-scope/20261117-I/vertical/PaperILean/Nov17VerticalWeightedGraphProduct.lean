import PaperILean.Nov17VerticalOrdinaryGraphProduct

/-! The literal weighted graph contribution to the vertical coefficient box. -/

noncomputable section
namespace PaperI.VerticalRibbon

open StrongAtlas StrongAtlasFixedInjectivity StrongAtlasFixedQuotientInterfaces
open scoped BigOperators

local instance weightedGraphProductFintype (D : ℕ) : Fintype (GraphIndex true D) :=
  Fintype.ofEquiv _ (weightedGraphEquiv D).symm

private theorem weighted_graph_rows_match_atlas (D : ℕ) (p : ℕ × ℕ) :
    p ∈ GraphIndexSums.weightedGraph D ↔ graphBound true D p.1 p.2 := by
  change p ∈ (GraphIndexSums.weightedGraph D : Set (ℕ × ℕ)) ↔ _
  rw [GraphIndexSums.weightedGraph_eq_saved]
  exact ⟨fun hp => ((weightedGraphEquiv D).symm ⟨p,hp⟩).property,
    fun hp => ((weightedGraphEquiv D) ⟨p,hp⟩).property⟩

theorem weightedGraphWidthProduct_filter (D : ℕ) (L W e : ℝ) :
    (∏ a : GraphIndex true D, graphVerticalWidth true D L W e a.val.1 a.val.2) =
      ∏ p ∈ GraphIndexSums.weightedExtra D, (1+|e|)^(p.1:ℝ) := by
  rw [← Finset.prod_subtype (GraphIndexSums.weightedGraph D) (weighted_graph_rows_match_atlas D)
    (fun a => graphVerticalWidth true D L W e a.1 a.2),
    GraphIndexSums.weightedExtra,Finset.sdiff_eq_filter,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h : p.1+p.2≤D-2
  · simp [graphVerticalWidth,h]
  · simp [graphVerticalWidth,h,Real.rpow_natCast]

theorem weightedGraphWidthProduct_exact (D : ℕ) (L W e : ℝ) :
    (∏ a : GraphIndex true D, graphVerticalWidth true D L W e a.val.1 a.val.2) =
      (1+|e|)^(SurfaceExponentMargins.sigma D) := by
  have he : 0<1+|e| := by positivity
  rw [weightedGraphWidthProduct_filter,← Real.rpow_sum_of_pos he]
  rfl

theorem weightedGraphExponent_closed {D : ℕ} (hD : 6≤D) :
    SurfaceExponentMargins.sigma D =
      GraphIndexSums.s (D-3)+GraphIndexSums.t (D-3)+1-GraphIndexSums.t (D-2) :=
  (GraphIndexSums.graph_index_sums_stage D hD).2.2.2.2.1

end PaperI.VerticalRibbon
