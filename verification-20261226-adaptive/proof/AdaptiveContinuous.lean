import AdaptiveTest
open PaperI PaperII.DifferentialWeight
open scoped Matrix.L2OpNorm
noncomputable section
namespace PaperII.Adaptive

theorem continuous_param (B : PositiveFrame) :
    Continuous (symmetricFrameParam B) :=
  (contDiff_symmetricFrameParam B).continuous

#print axioms continuous_param

theorem continuous_joint (n : ℕ) :
    Continuous (fun p : (CoefficientSpace 3 × PhysicalSpace) × Matrix (Fin 3) (Fin 3) ℝ =>
      jetTensorHSNorm p.1.1 p.1.2 p.2 n ^ 2) :=
  (contDiff_jetTensorHSNorm_sq_joint (k := 3) n).continuous

#print axioms continuous_joint

theorem minimizing_chart (lam : ℝ) (hlam : 0 < lam) (F : CoefficientSpace 3) (c : PhysicalSpace) :
    ∃ f : CoefficientSpace 3 × PhysicalSpace → PositiveFrame,
      ContinuousAt (fun p => (f p).val) (F,c) ∧
      ∀ᶠ p in nhds (F,c), ∀ D : PositiveFrame,
        FrameEnergy p.1 p.2 lam (f p).val ≤ FrameEnergy p.1 p.2 lam D.val := by
  let B := minimizingFrame F c lam hlam
  have h := exists_analytic_minimizing_coordinates F c lam hlam B
    (minimizingFrame_is_minimum F c lam hlam)
  refine h.elim (fun s hs => ?_)
  refine ⟨(fun p => ⟨symmetricFrameParam B (s p), symmetricFrameParam_det_pos B (s p)⟩),
    ?_,hs.2.2⟩
  exact ContinuousAt.comp (f := s) (g := symmetricFrameParam B)
    (continuous_param B).continuousAt hs.2.1.continuousAt

#print axioms minimizing_chart

theorem positive_square_continuity {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (G : X × Y → ℝ) (f : X → Y) (q : X)
    (hg : ∀ p, 0 ≤ G p) (hs : Continuous (fun p => G p ^ 2)) (hf : ContinuousAt f q) :
    ContinuousAt (fun x => G (x,f x)) q := by
  have h : Continuous G := by
    have he : (fun p => Real.sqrt (G p ^ 2)) = G :=
      funext (fun p => Real.sqrt_sq (hg p))
    have H := hs.sqrt
    rw [he] at H
    exact H
  exact h.continuousAt.comp (continuousAt_id.prodMk hf)

#print axioms positive_square_continuity

theorem local_jet_norm (n : ℕ) (q : CoefficientSpace 3 × PhysicalSpace)
    (f : CoefficientSpace 3 × PhysicalSpace → PositiveFrame)
    (hf : ContinuousAt (fun p => (f p).val) q) :
    ContinuousAt (fun p => jetTensorHSNorm p.1 p.2 (f p).val n) q :=
  positive_square_continuity
    (fun p : (CoefficientSpace 3 × PhysicalSpace) × Matrix (Fin 3) (Fin 3) ℝ =>
      jetTensorHSNorm p.1.1 p.1.2 p.2 n)
    (fun p => (f p).val) q
    (fun p => jetTensorHSNorm_nonneg p.1.1 p.1.2 p.2 n) (continuous_joint n) hf

#print axioms local_jet_norm

theorem continuous_minimizingNorm (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    Continuous (minimizingNorm lam hlam n) := by
  refine continuous_iff_continuousAt.mpr (fun p => ?_)
  obtain ⟨f,hf,hmin⟩ := minimizing_chart lam hlam p.1 p.2
  exact ContinuousAt.congr (g := minimizingNorm lam hlam n) (local_jet_norm n p f hf)
    (hmin.mono fun q hq => (minimizingNorm_eq lam hlam n q (f q) hq).symm)

theorem continuous_radius (lam : ℝ) (hlam : 0 < lam) (η b : ℝ) (hη : 0 < η)
    (c : PhysicalSpace) : Continuous (fun P => radius lam hlam η b P c) := by
  refine continuous_const.div (continuous_const.add
    ((continuous_minimizingNorm lam hlam 3).comp (continuous_id.prodMk continuous_const))) ?_
  intro P
  exact (add_pos_of_pos_of_nonneg hη (jetTensorHSNorm_nonneg P c (minimizingFrame P c lam hlam).val 3)).ne'

theorem closed_passes (lam : ℝ) (hlam : 0 < lam) (η b δ D : ℝ) (hη : 0 < η)
    (j : Label) : IsClosed {P | passes lam hlam η b δ D j P} := by
  have hr := continuous_radius lam hlam η b hη j.c
  exact (isClosed_minimizerSelectionSet (k := 3) lam hlam j.c δ j.B).inter
    ((isClosed_le (continuous_const.mul hr) continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul hr)))

#print axioms continuous_minimizingNorm
#print axioms continuous_radius
#print axioms closed_passes
end PaperII.Adaptive
