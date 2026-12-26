import DNormalize

/-! II837. Carry an error in the coordinates before removing the
conditioned scale. The radius is independent of the scale and row. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.DChart

theorem normalize_error {A P : ℝ} (K : ℕ) (hP : 2 ≤ P) (hA : 0 ≤ A)
    (s : Fin 3 → ℝ) (hs : ∀ i, TwoSidedPowerBound P A (s i))
    (x y : Gp) (hxy : ∀ j, |x j - diagonalState s y j| ≤ P ^ (-(2*A + K))) :
    ∀ j, |diagonalState (fun i => (s i)⁻¹) x j - y j| ≤ P ^ (-(K:ℝ)) := by
  have hp : 0 < P := by linarith
  have hh := diagonalState_error (by linarith : 1 ≤ P) hA _ (fun i => (hs i).inv)
    x (diagonalState s y) hxy
  rw [diagonalState_inverse s (fun i => (hs i).1) y,← Real.rpow_add hp,
    show 2*A + -(2*A + K) = -(K:ℝ) by ring] at hh
  exact hh

theorem perturbed (r : Row) {K : ℕ} {P A H V W : ℝ}
    (hP : 2 ≤ P) (hA : 0 ≤ A) (s : Fin 3 → ℝ)
    (hs : ∀ i, TwoSidedPowerBound P A (s i)) (p x : Fin r.cert.m → Gp)
    (hx : ∀ i j, |x i j - diagonalState s (modelStates r.cert i) j| ≤ P ^ (-(2*A + K)))
    (hp : LinearAgreement r.cert p
      (fun i => diagonalState ![r.sx H V W,r.sy H W,r.sz H W] (x i))) :
    Normal r K P A H V W p := by
  refine ⟨s,fun i => diagonalState (fun j => (s j)⁻¹) (x i),hs,
    fun i => normalize_error K hP hA s hs (x i) _ (hx i),?_⟩
  simp only [diagonalState_inverse_reverse s (fun j => (hs j).1)]
  exact hp

theorem rate_tolerance {A P b δ err : ℝ} (K : ℕ)
    (hP : 2 ≤ P) (hd : δ ≤ P ^ (-(b + 2*A + K))) (hr : err ≤ P^b * δ) :
    err ≤ P ^ (-(2*A + K)) := by
  have hp : 0 < P := by linarith
  refine hr.trans ((mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hp.le b)).trans_eq ?_)
  rw [← Real.rpow_add hp]
  congr 1
  ring

#print axioms normalize_error
#print axioms perturbed
#print axioms rate_tolerance
end PaperII.DChart
