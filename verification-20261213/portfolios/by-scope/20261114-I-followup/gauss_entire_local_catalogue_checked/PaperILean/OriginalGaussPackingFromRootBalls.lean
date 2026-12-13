import PaperILean.OriginalGaussFixedLabelPacking
import PaperILean.OriginalGaussLiftRootRegularity
import PaperILean.PlanarMeshSquares

/-! I1323: obtain the packing bound for unchanged source indices directly
from transports to the same intrinsic square corner. Matching transported
roots give exactly the same actual frame. -/
noncomputable section
namespace PaperI
open Set Metric SectionIntervalTransport FixedDRelativeStage

private theorem gauss_comp_cancel_left (g h : Fin 6 → ℝ) :
    originalUpperRelativeFrame g (originalUpperAffineComp g h) = h := by
  unfold originalUpperRelativeFrame
  rw [← originalUpperAffineComp_assoc,(originalUpperAffineComp_inv g).1]
  ext i
  fin_cases i <;> simp [originalUpperAffineComp]

theorem originalGauss_relativeMatrixSize_small_right_comp (g h : Fin 6 → ℝ)
    (hh : ‖h‖ ≤ 1) :
    relativeMatrixSize g (originalUpperAffineComp g h) ≤ 112 := by
  have h1 := gauss_comp_cancel_left g h
  have h2 := originalUpperRelativeFrame_reverse g (originalUpperAffineComp g h)
  rw [h1] at h2
  unfold relativeMatrixSize
  rw [h1,h2]
  have hinv : ‖originalUpperAffineInv h‖ ≤ 4 := by
    simpa only [one_add_one_eq_two,show (2:ℝ)^2=4 by norm_num,one_mul] using
      originalUpperAffineInv_norm_bound h 1 (by norm_num) hh
  have ha := homogeneous_matrix_HS_bound h 2 (by linarith)
  have hb := homogeneous_matrix_HS_bound (originalUpperAffineInv h) 5 (by linarith)
  linarith

theorem originalGauss_same_transport_frame_comparison
    (g h dg dh t : Fin 6 → ℝ)
    (hg : t = originalUpperAffineComp g dg) (hh : t = originalUpperAffineComp h dh)
    (hdg : ‖dg‖ ≤ 1) (hdh : ‖dh‖ ≤ 1) :
    relativeMatrixSize g h ≤ (112:ℝ)^2 := by
  have h₁ := originalGauss_relativeMatrixSize_small_right_comp g dg hdg
  have h₂ := originalGauss_relativeMatrixSize_small_right_comp h dh hdh
  rw [← hg] at h₁
  rw [← hh,relativeMatrixSize_symm h t] at h₂
  exact (relativeMatrixSize_comp_le g t h).trans
    ((mul_le_mul h₁ h₂ (relativeMatrixSize_nonneg t h) (by norm_num)).trans_eq (by ring))

/-- Transfer the old packing hypothesis of I321–324 to a true intrinsic
Gauss square using the actual continuations. The hypotheses about each
root ball are supplied by the selected-branch continuation, and no
connection assumption between different original normalized labels remains. -/
theorem originalGauss_square_packing_of_actual_root_balls
    (hBezout : PublishedBivariateNonsingularBezout) {k m : ℕ}
    (F : CoefficientSpace k) (hm : 2 ≤ m) (hmk : m ≤ k/2)
    {ι : Type*} (J : Finset ι) (u : OriginalGaussPlane) (w R : ℝ)
    (hwr : w < R)
    (fixed normalized : ι → Fin 6 → ℝ) (a : ι → OriginalGaussPlane)
    (hSquare : ∀ j ∈ J, (WithLp.equiv 2 (Fin 2 → ℝ)).symm (a j) ∈ planarSquare u w)
    (hBall : ∀ j ∈ J, ∀ v ∈ ball (a j) R, ∃ b : OriginalGaussPlane, ∃ d : Fin 6 → ℝ,
      b ∈ originalGaussRegularRootSet F (m-1) (v 0) (v 1) ∧
      originalGaussLiftFrame (n := m-1) F v b = originalUpperAffineComp (normalized j) d ∧ ‖d‖ ≤ 1)
    (P e Λ exponent : ℝ) (hP : 2 ≤ P) (hΛ : 0 ≤ Λ)
    (hscale : 2 ≤ P^(2*e+14))
    (hnorm : ∀ j ∈ J, relativeMatrixSize (normalized j) (fixed j) ≤ P^e)
    (hpack : ∀ i ∈ J, ∀ S : ℝ, 2 ≤ S →
      ((J.filter (fun j => ExceptionalFiberPackingStage.relativeNeighborhoodRadius (fixed i) (fixed j) ≤ S)).card : ℝ)
        ≤ Λ*S^exponent) :
    (J.card : ℝ) ≤ (((k-m+1)*((k-m+1)-1) : ℕ) : ℝ) * (Λ * (P^(2*e+14))^exponent) := by
  classical
  have hu (j : ι) (hj : j ∈ J) : u ∈ ball (a j) R := by
    apply mem_ball.mpr
    rw [dist_pi_lt_iff (by
      have h := (mem_planarSquare_iff _ _ _).mp (hSquare j hj) 0
      linarith)]
    intro i
    have hi := (mem_planarSquare_iff _ _ _).mp (hSquare j hj) i
    change u i ≤ a j i ∧ a j i ≤ u i+w at hi
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hi.1,hi.2,hwr]
  choose b d hroot hframe hd using fun j : {j // j ∈ J} => hBall j j.property u (hu j j.property)
  let root : ι → OriginalGaussPlane := fun j => if hj : j ∈ J then b ⟨j,hj⟩ else 0
  have hP14 : (112:ℝ)^2 ≤ P^(14:ℝ) := by
    rw [show (14:ℝ)=((14:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact (by norm_num : (112:ℝ)^2 ≤ (2:ℝ)^14).trans (pow_le_pow_left₀ (by norm_num) hP _)
  apply originalGauss_square_packing_at_fixed_labels hBezout F hm hmk J u fixed normalized root
    P e 14 Λ exponent hP hΛ hscale
  · intro j hj
    simpa only [root,dif_pos hj] using hroot ⟨j,hj⟩
  · exact hnorm
  · intro i hi j hj hij
    simp only [root,dif_pos hi,dif_pos hj] at hij
    have hfi := hframe ⟨i,hi⟩
    have hfj := hframe ⟨j,hj⟩
    rw [hij] at hfi
    exact (originalGauss_same_transport_frame_comparison _ _ _ _ _ hfi hfj
      (hd ⟨i,hi⟩) (hd ⟨j,hj⟩)).trans hP14
  · exact hpack

end PaperI
