import CubicSumGrid
import CubicSumApplication
import TailSelection

/-! Paper II II624–635 and II668–698. Both grouped sums from the
adaptive tail, with their own linear threshold and a common selection. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.CubicLocalComparison MeasureTheory
open scoped Classical Matrix.L2OpNorm
namespace PaperII.CubicSum

variable {θ l u : ℝ} {X : Set PhysicalSpace}

/-- True indexes the class above η, false the class at or below η. -/
def grouped (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b : ℝ) (above : Bool) (d : Fin 3 → ℝ)
    (P : CoefficientSpace 3) : ℂ :=
  let s := chosen g L hL K b P
  let p := parents g U a s
  let J := g.family.filter (fun i => i.2.1.val = d)
  if above then
    ∑ i ∈ J, if i ∈ s ∧ eta K < (p i).u P ∧ (p i).ell P ≤ K then (p i).value P else 0
  else
    ∑ i ∈ J, if i ∈ s ∧ (p i).u P ≤ eta K ∧ (p i).ell P ≤ small K then (p i).value P else 0

theorem grouped_eq (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b : ℝ) (P : CoefficientSpace 3) :
    let s := chosen g L hL K b P
    fullGroups g.family s (fun i => i.2.1) (parents g U a s) K P =
      ∑ d ∈ coarseDyadicShapes g.L g.hL,
        (grouped g U a L hL K b true d P + grouped g U a L hL K b false d P) := by
  intro s
  unfold fullGroups
  rw [Finset.sum_subtype (coarseDyadicShapes g.L g.hL)
    (p := fun d => d ∈ coarseDyadicShapes g.L g.hL) (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro d _
  have e : g.family.filter (fun i => i.2.1 = d) =
      g.family.filter (fun i => i.2.1.val = d.val) :=
    Finset.filter_congr (fun _ _ => Subtype.ext_iff)
  rw [e]
  rfl

theorem grouped_active (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b R : ℝ) (hK : 1 ≤ K) (hθ : θ ≤ 1) (C : ℕ → ℝ)
    (hres : Resolution g U a C R L hL (cubicThreshold K) b)
    (P : CoefficientSpace 3) (hP : coefficientEuclideanNorm P ≤ 2*R)
    (ht : ∀ x ∈ X, total P x (minimizingFrame P x L hL) ≤ 20)
    (above : Bool) (d : Fin 3 → ℝ)
    (hg : grouped g U a L hL K b above d P ≠ 0) :
    ∃ c B, Active X ((9*2)^3*20) K (d 0) P c B := by
  let s := chosen g L hL K b P
  let p := parents g U a s
  let j := g.label bump
  have hk : small K ≤ K := by
    exact (Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq
      (Real.rpow_one K)
  have hi : ∃ i ∈ g.family.filter (fun i => i.2.1.val = d), i ∈ s ∧ (p i).ell P ≤ K := by
    by_contra h
    apply hg
    cases above
    · apply Finset.sum_eq_zero
      intro i hi
      split
      · next h' => exact (h ⟨i,hi,h'.1,h'.2.2.trans hk⟩).elim
      · rfl
    · apply Finset.sum_eq_zero
      intro i hi
      split
      · next h' => exact (h ⟨i,hi,h'.1,h'.2.2⟩).elim
      · rfl
  obtain ⟨i,hi,hs,hell⟩ := hi
  obtain ⟨hJ,he⟩ := Finset.mem_filter.mp hi
  obtain ⟨hloc,_,_,_,hr⟩ := hres
  obtain ⟨_,_,hf,_⟩ := (hr P hP).1 i hs
  have rel := relative_of_operator (by norm_num : (1:ℝ) ≤ 2) _ _
    (relative_two _ _ (hf.trans (by norm_num)))
  have hsum := total_relative P (j i).c _ (j i).B (by norm_num : (1:ℝ) ≤ 2)
    rel (ht _ (hloc i hJ).1)
  rw [total_eq] at hsum
  rw [← he]
  exact ⟨(j i).c,(j i).B,active_of_grid g hθ bump i hJ _ _ P hell
    ((le_add_of_nonneg_right (jetTensorHSNorm_nonneg ..)).trans hsum)
    ((le_add_of_nonneg_left (jetTensorHSNorm_nonneg ..)).trans hsum)⟩

#print axioms grouped_eq
#print axioms grouped_active
end PaperII.CubicSum
