import PaperILean.OriginalGaussRQOriginalBall
import PaperILean.OriginalGaussPackingFromRootBalls

/-! I1323 local packing from the actual original RQ branch, with the fixed
indexed family and the original anchor comparisons throughout. -/
noncomputable section
namespace PaperI
open Set Metric SectionIntervalTransport FixedDRelativeStage

theorem gauss_original_RQ_indexed_packing (k : ℕ) (hBez : PublishedBivariateNonsingularBezout) :
    ∃ C L A : ℝ, 1 ≤ C ∧ 1 ≤ L ∧ 1 ≤ A ∧
    ∀ (m : ℕ), 2 ≤ m → m ≤ k/2 →
    ∀ (F : CoefficientSpace k) (q : PhysicalSpace) (B : PositiveFrame) (d : Fin 3 → ℝ)
      (s : OriginalGaussWindowBounds) (K δ : ℝ) (models : Set (CoefficientSpace k)),
    (∀ i, 0 < d i) → 1 ≤ K → 0 < δ → K⁻¹ ≤ δ → OriginalGaussWindowMargins s δ →
    ∀ {ι : Type*} (J : Finset ι) (a w : ι → OriginalGaussPlane) (fixed : ι → Fin 6 → ℝ)
      (u : OriginalGaussPlane) (width : ℝ),
    width < gaussRQRadius C L A s K δ →
    (∀ j ∈ J, gaussOriginalInner F (m-1) q B d s models (a j) (w j)) →
    (∀ j ∈ J, (WithLp.equiv 2 (Fin 2 → ℝ)).symm (a j) ∈ planarSquare u width) →
    ∀ (P e Λ exponent : ℝ), 2 ≤ P → 0 ≤ Λ → 2 ≤ P^(2*e+14) →
    (∀ j ∈ J, relativeMatrixSize (originalGaussLiftFrame (n := m-1) F (a j) (w j)) (fixed j) ≤ P^e) →
    (∀ i ∈ J, ∀ S : ℝ, 2 ≤ S →
      ((J.filter (fun j => ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S)).card : ℝ)
        ≤ Λ*S^exponent) →
    (J.card : ℝ) ≤ (((k-m+1)*((k-m+1)-1) : ℕ) : ℝ) * (Λ * (P^(2*e+14))^exponent) := by
  classical
  obtain ⟨C,L,A,hC,hL,hA,_,hBall⟩ := gauss_actual_inner_original_ball k
  refine ⟨C,L,A,hC,hL,hA,?_⟩
  intro m hm hmk F q B d s K δ models hd hK hδ hKδ hgap ι J a w fixed u width hwidth hInner hSquare
    P e Λ exponent hP hΛ hscale hnorm hpack
  apply originalGauss_square_packing_of_actual_root_balls hBez F hm hmk J u width
    (gaussRQRadius C L A s K δ) hwidth fixed
    (fun j => originalGaussLiftFrame (n := m-1) F (a j) (w j)) a hSquare ?_
    P e Λ exponent hP hΛ hscale hnorm hpack
  intro j hj z hz
  obtain ⟨b,hb,_,hR⟩ := hBall m hm hmk F q B d s K δ models (a j) (w j) hd hK hδ hKδ hgap
    (hInner j hj)
  have h := hR z hz
  exact ⟨_,_,(hb.2.2 z hz).1,h.1,h.2.1.trans (by norm_num)⟩

end PaperI
