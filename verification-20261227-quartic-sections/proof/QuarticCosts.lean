import QuarticProducts

/-! II2397–2401, II2871–2880, II2897–2906. Combine the respective
jet nets, conditional frame and coefficient factors, and good-area
ratios with the products computed from the two output row sets. -/
noncomputable section
namespace PaperII.Quartic

variable {h L W : ℝ}

theorem gauss_costs (hL : 0 < L) (hW : 0 < W) :
    let K := L/W
    let S := L*W
    widthProduct weightedRows 1 L W * K^9 = 1 / (S^38 * K^15) ∧
    widthProduct gridRows 1 L W * K^5 = 1 / (S^38 * K^3) := by
  dsimp only
  rw [(width_products 1 L W).1,(width_products 1 L W).2]
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem slope_cost (hh : 0 < h) (hL : 0 < L) (hW : 0 < W) :
    let K := L/W
    let S := L*W
    h^4 * widthProduct weightedRows h L W * (h*K)^8 * (h*K) * K^2 =
      1 / (S^38 * K^4 * (h*K)^9) := by
  dsimp only
  rw [(width_products h L W).1]
  field_simp
  ring

theorem curvature_cost (hh : 0 < h) (hL : 0 < L) (hW : 0 < W) :
    let K := L/W
    let S := L*W
    h^5 * widthProduct gridRows h L W * (h*K)^4 * K^2 = h^7 / (S^38 * K^2) := by
  dsimp only
  rw [(width_products h L W).2]
  field_simp
  ring

#print axioms gauss_costs
#print axioms slope_cost
#print axioms curvature_cost
end PaperII.Quartic
