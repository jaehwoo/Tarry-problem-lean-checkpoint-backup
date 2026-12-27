import AMinor

/-! II1039. Expand complete right changes multilinearly, retaining all
input columns. In each of the original blocks a row may now be chosen
independently, at a cost depending only on dimension and the right bound. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.YChart.Swap

def loss (ι : Type) [Fintype ι] (B : ℝ) :=
  (Fintype.card (ι → ι) : ℝ)*B^Fintype.card ι

theorem selection {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (A : ι → ι → ι → ℝ) (W : ι → ι → ℝ)
    {B : ℝ} (hw : ∀ i k, |W i k| ≤ B)
    (hm : ∀ i j, M i j = ∑ k, W i k*A i k j) :
    ∃ s : ι → ι, |M.det| ≤ loss ι B * |(Matrix.of fun i j => A i (s i) j).det| := by
  let N (s : ι → ι) := Matrix.of fun i j => A i (s i) j
  let g : ι → ι → ι → ℝ := fun i k => W i k • A i k
  let D := (Matrix.detRowAlternating (n:=ι) (R:=ℝ)).toMultilinearMap
  have he : M = fun i => ∑ k, g i k := by
    funext i j
    simp only [Finset.sum_apply,g,Pi.smul_apply,smul_eq_mul]
    exact hm i j
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ
    (fun s => |(N s).det|) ⟨id,Finset.mem_univ _⟩
  refine ⟨s,?_⟩
  change |D M| ≤ _ * |(N s).det|
  rw [he,D.map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : ι → ι, B^Fintype.card ι * |(N s).det| := by
      apply Finset.sum_le_sum
      intro r hr
      have heq : D (fun i => g i (r i)) = (∏ i, W i (r i))*(N r).det :=
        Matrix.det_mul_column (fun i => W i (r i)) (N r)
      rw [heq,abs_mul,Finset.abs_prod]
      refine mul_le_mul ?_ (hs r hr) (abs_nonneg _) ?_
      · simpa using Finset.prod_le_prod (s:=Finset.univ)
          (fun i _ => abs_nonneg (W i (r i))) (fun i _ => hw i (r i))
      · simpa using Finset.prod_nonneg (s:=Finset.univ)
          (f:=fun _ : ι => B) (fun i _ => (abs_nonneg _).trans (hw i i))
    _ = _ := by simp [loss,mul_assoc]

#print axioms selection
end PaperII.YChart.Swap

