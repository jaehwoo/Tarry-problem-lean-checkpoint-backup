import PaperILean.OrderMHaarFibers
import PaperILean.BufferedComponentIndexPacking

/-! The Gauss right-coset Haar estimate with the literal original window. -/

noncomputable section
namespace PaperI.GaussVolume

open Set OrderMIncidence OriginalHaarWindowMeasures
open scoped ENNReal

theorem gauss_haar_window_uniform (k s D c : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity)
    (hPiece : PublishedPiecewiseNashExtensions) :
    ∃ hp : ℕ, ∀ {P : ℝ}, 2≤P → ∀ (A : Finset (MvPolynomial (MonomialIndex k) ℝ))
      (W : Set (CoefficientSpace k)), A.card≤s → (∀ q∈A,q.totalDegree≤D) → PolynomialSignDetermined A W →
      (∀ F∈W, coefficientEuclideanNorm F≤P^(c:ℝ)) →
      (∀ F∈W, P^(-(c:ℝ))≤originalHaarPhysicalLeastSingularValue .H F) →
      ∀ J g₀, subgroupHaar .H (orbitCosetWindow .H W J g₀ true)≤ENNReal.ofReal (P^hp) := by
  obtain ⟨A₀,b,_,_,h⟩ := exact_haar_window_bounds hCell hPath hHardt hQE hNash hPiece k s D c
  obtain ⟨e,hA⟩ := uniform_constant_le_power A₀
  obtain ⟨l,hl⟩ := exists_nat_ge b
  refine ⟨e+l,?_⟩
  intro P hP A W hS hD hW hF hB J g₀
  have hW₀ := h .H A W hS hD hW P hP hF hB J g₀ true (fun _ => rfl)
  exact hW₀.trans (ENNReal.ofReal_le_ofReal (by
    rw [pow_add]
    exact mul_le_mul (hA P hP) (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hl)
      (by positivity) (by positivity)))

end PaperI.GaussVolume
