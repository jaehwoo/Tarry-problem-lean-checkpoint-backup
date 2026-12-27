import YBlock
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.YChart.Swap
attribute [local instance] PaperII.DChart.instDecidableEqMonomialIndex_dSampleData
open PaperI.OriginalSamplingComparisons

theorem sum_square {m : ℕ} {x y : Fin m → ℝ} {D : ℝ}
    (hx : ∀ t, 0 ≤ x t) (hb : ∀ t, x t ≤ D*y t) :
    ∑ t, (x t)^2 ≤ D^2*∑ t, (y t)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hx t) (hb t) _

theorem right_comparison :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m : ℕ} (h : Fin m → Op) (r : Fin m → ℝ)
      (T : ℝ), 1 ≤ T → (∀ i, |r i| ≤ T) →
      let D := C*(6*T)^8
      (∀ t i j, |LinearMap.toMatrix' (rightOp (r t)) i j| ≤ D) ∧
      ∀ F : CoefficientSpace 4,
        let E := energy (fun t => (rightOp (r t)).comp (h t)) F
        let A := energy h F
        E ≤ D^2*A ∧ A ≤ D^2*E := by
  obtain ⟨C,hC,hc⟩ := right_norm
  refine ⟨C,hC,?_⟩
  intro m h r T hT hr D
  refine ⟨fun t => right_entries (r:=r t) (D:=D) (fun G => (hc T (r t) hT (hr t) G).1),?_⟩
  intro F E A
  let x t := coefficientEuclideanNorm (rightOp (r t) (h t F))
  let y t := coefficientEuclideanNorm (h t F)
  have hb (i : Fin m) : x i ≤ D*y i ∧ y i ≤ D*x i := hc T (r i) hT (hr i) (h i F)
  have hx : ∀ i, 0 ≤ x i := fun _ => Real.sqrt_nonneg _
  have hy : ∀ i, 0 ≤ y i := fun _ => Real.sqrt_nonneg _
  exact ⟨sum_square (D:=D) (y:=y) hx (fun i => (hb i).1),
    sum_square (D:=D) (y:=x) hy (fun i => (hb i).2)⟩

#print axioms sum_square
#print axioms right_comparison
end PaperII.YChart.Swap
