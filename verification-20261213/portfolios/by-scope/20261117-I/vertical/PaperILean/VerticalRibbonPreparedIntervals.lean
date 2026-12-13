import PaperILean.VerticalRibbonNativeIntervals
import PaperILean.VerticalRibbonTagMatrix
import PaperILean.VerticalRibbonRoundedReadouts

noncomputable section
namespace PaperI.VerticalRibbon

open WideRibbon NullSlice MvPolynomial Matrix
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open scoped Matrix

private theorem ordinary_graph_extra_short {D i j : ℕ}
    (h : graphBound false D i j) (hExtra : ¬i+j≤D-2) : 2≤j := by
  simp only [graphBound,indexBound,Bool.false_eq_true,if_false] at h
  rcases h with h | h | h
  · omega
  · omega
  · omega

theorem vertical_fixed_tag_intervals {k D : ℕ} (hD : 6≤D) (hDk : D≤k) (w : Bool)
    (hJ : 1≤(if w then 2*D else k))
    {W L K K0 : ℝ} (hW : 0<W) (hL : 0<L) (hK : 0≤K) (hK0 : 0≤K0)
    (hOrig : K0≤K) (hLin : (2:ℝ)^(2*D)*(((2*D).factorial:ℝ)^2*K0)≤K)
    (F : CoefficientSpace k) (c : Tangent → ℝ)
    (hc : ContDiffAt ℝ (2*k : ℕ) c 0)
    (a : SeedOrder (if w then 2*D else k) → ℤ)
    (hG : ∀ i j, i+j≤2*D → |spatialTaylorCoeff i j c|≤K0)
    (hRead : VerticalRoundedReadouts (if w then 2*D else k) F c
      (fixedWideSeedPolynomial 1 W L a 0) W L K) :
    let p := fixedWideSeedPolynomial 1 W L a 0
    let e := rounded 1 W L a (.inl ()) + 0*W/L
    (∀ n i j, n≤k → i+j≤2*k → i≤(if w then 2*D else k) →
      |spatialTaylorCoeff i j (graphRestriction F c n ∘ verticalCoordinates p)| ≤
        K*(if n=0 then parentVerticalWidth L W i j else boundedVerticalWidth L W i j)) ∧
    (∀ b : GraphRows w D, |(verticalTagMatrix D w p e *ᵥ
      graphTaylorReadout (c ∘ verticalCoordinates p)) b|≤
      K*graphVerticalWidth w D L W e b.val.val.2.1 b.val.val.2.2) := by
  dsimp only
  let p := fixedWideSeedPolynomial 1 W L a 0
  let e := rounded 1 W L a (.inl ()) + 0*W/L
  have hp : coeff 0 p=0 := fixedWideSeedPolynomial_center 1 W L a 0
  constructor
  · intro n i j hn hOrder hi
    have hSmall : ContDiffAt ℝ (i+j : ℕ) c 0 := hc.of_le (by exact_mod_cast hOrder)
    have hf := graphRestriction_contDiffAt F n hSmall
    by_cases hn0 : n=0
    · subst n
      simp only [if_pos rfl]
      exact vertical_parent_taylor_width i j hp hf hL hW hK (hRead.parent j i (by omega) hi)
    · simp only [if_neg hn0]
      exact vertical_bounded_taylor_width i j hp hf hL hW hK
        (hRead.scalar n (by omega) hn j i (by omega) hi)
  · intro b
    let i := b.val.val.2.1
    let j := b.val.val.2.2
    have ht : i+j≤2*D := selectedRow_tangent_order_le D hD w b.val
    have hi : i≤(if w then 2*D else k) := vertical_selected_longitudinal_order hD hDk b.val
    have hD2 : ContDiffAt ℝ (2*D : ℕ) c 0 := hc.of_le (by exact_mod_cast Nat.mul_le_mul_left 2 hDk)
    have hM := congrFun (verticalTagMatrix_readout hD w hJ 1 W L a 0 c hD2) b
    rw [hM]
    change |if restoreVerticalLowerRow b then spatialTaylorCoeff j i c
      else if w then graphTaylorReadout (c ∘ verticalTangentEquiv e) b
      else graphTaylorReadout (c ∘ verticalCoordinates p) b| ≤ K*graphVerticalWidth w D L W e i j
    have hRest : restoreVerticalLowerRow b = decide (i+j≤D-2) := by
      simp [restoreVerticalLowerRow,verticalGraphIndex,(rowExponent_coordinates _ _).1,
        (rowExponent_coordinates _ _).2,i,j,add_comm]
    rw [hRest]
    by_cases hLower : i+j≤D-2
    · simp only [hLower,decide_true,if_true,graphVerticalWidth,mul_one]
      exact (hG j i (by omega)).trans hOrig
    · simp only [hLower,decide_false,Bool.false_eq_true,if_false,graphVerticalWidth]
      cases w
      · have hj2 : 2≤j := ordinary_graph_extra_short (by
          have hg := graphIndex_bound b
          simpa [graphIndex,(rowExponent_coordinates _ _).1,(rowExponent_coordinates _ _).2,i,j]
            using hg) hLower
        simp only [Bool.false_eq_true,if_false]
        change |spatialTaylorCoeff i j (c ∘ verticalCoordinates p)|≤ K*(L^(-(i:ℝ))*W^(2-(j:ℝ)))
        have hSmall : ContDiffAt ℝ (i+j : ℕ) c 0 :=
          hc.of_le (by exact_mod_cast (show i+j≤2*k by omega))
        have hh := vertical_curved_graph_width hj2 hp hSmall hL hW hK
          (hRead.curvature (j-2) i (by omega) hi)
        exact hh.trans_eq (by ring)
      · simp only [if_true]
        change |spatialTaylorCoeff i j (c ∘ verticalTangentEquiv e)|≤K*(1+|e|)^i
        exact (linear_vertical_graph_width e hD2 ht hK0 hG).trans
          (mul_le_mul_of_nonneg_right hLin (by positivity))

end PaperI.VerticalRibbon
