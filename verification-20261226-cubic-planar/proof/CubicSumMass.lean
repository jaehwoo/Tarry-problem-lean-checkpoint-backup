import CubicSumGroups

/-! Paper II II677–679. Unmodified fixed weights with constant one on
both low-linear branches of the same selected resolution. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum

variable {θ l u : ℝ} {X : Set PhysicalSpace}

def volumeFactor (d : Fin 3 → ℝ) := d 0 * d 1 * d 2

theorem determinant_comparable (g : Grid θ l u X) (hθ : θ ≤ 1)
    (φ : PhysicalSpace → ℝ) (i : g.Key) :
    (g.label φ i).B.val.det ≤ volumeFactor i.2.1.val ∧
    volumeFactor i.2.1.val ≤ 64*(g.label φ i).B.val.det := by
  let d := i.2.1.val
  let e := i.2.2.1.val
  let O := i.2.2.2.1
  have hside := (coarseDyadicShapes_admissible g.L g.hL d i.2.1.property).2.2
  have he := fineShapeMesh_pos g.L 1 θ d e g.hL i.2.2.1.property
  have hcmp := fineShapeMesh_coordinate_comparable g.L 1 θ d e g.hθ hθ
    (fun j => (hside j).1) i.2.2.1.property
  have hu (j) : d j ≤ 4*e j := by linarith [(hcmp j).1]
  have ho : (rotationMatrix O).det = 1 := O.property
  have hdet : (g.label φ i).B.val.det = e 0 * e 1 * e 2 := by
    change (coarseIndexFrame g.L θ g.hL i.2).val.det = _
    rw [coarseIndexFrame,affineIndexFrame_val,fineShapeFrame_val, Matrix.det_mul,
      Matrix.det_diagonal, Fin.prod_univ_three, ho, one_mul]
  rw [hdet]
  constructor
  · exact mul_le_mul (mul_le_mul (hcmp 0).2 (hcmp 1).2 (he 1).le (hside 0).1.le)
      (hcmp 2).2 (he 2).le (mul_nonneg (hside 0).1.le (hside 1).1.le)
  · calc
      _ ≤ 4*e 0 * (4*e 1) * (4*e 2) :=
        mul_le_mul (mul_le_mul (hu 0) (hu 1) (hside 1).1.le ((hside 0).1.le.trans (hu 0)))
          (hu 2) (hside 2).1.le (mul_nonneg ((hside 0).1.le.trans (hu 0))
            ((hside 1).1.le.trans (hu 1)))
      _ = _ := by ring

def hit (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b : ℝ) (above : Bool) (i : g.Key) : Set (CoefficientSpace 3) :=
  {P | let s := chosen g L hL K b P
       let p := parents g U a s i
       if above then i ∈ s ∧ eta K < p.u P ∧ p.ell P ≤ K
       else i ∈ s ∧ p.u P ≤ eta K ∧ p.ell P ≤ small K}

def incidence (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b : ℝ) (above : Bool) (d : Fin 3 → ℝ)
    (P : CoefficientSpace 3) :=
  mass (g.family.filter fun i => i.2.1.val = d) (fun i => (g.label bump i).weight a 1)
    (hit g U a L hL K b above) P

theorem weight_pos (g : Grid θ l u X) (a : PhysicalSpace → ℂ) (i : g.Key) :
    0 ≤ (g.label bump i).weight a 1 :=
  affineMassWeight_nonneg 1 zero_le_one a bump
    (fun x => fixedPhysicalBump_nonneg _ _ _ _ x) _ _ _

theorem low_support (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b : ℝ) (above : Bool) (d : Fin 3 → ℝ)
    (P : CoefficientSpace 3) :
    grouped g U a L hL K b above d P =
      ∑ i ∈ g.family.filter (fun i => i.2.1.val = d),
        if P ∈ hit g U a L hL K b above i then
          (parents g U a (chosen g L hL K b P) i).value P else 0 := by
  cases above <;> simp [grouped, hit]

/-- II677–679. Both sums use the same supplied cutoffs, centers, frames
and coefficient selection as the tail. -/
theorem grouped_le_mass (g : Grid θ l u X) (hθ : θ ≤ 1) (U : Set PhysicalSpace)
    (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a)
    (L : ℝ) (hL : 0 < L) (K b R : ℝ) (C : ℕ → ℝ)
    (hres : Resolution g U a C R L hL (cubicThreshold K) b)
    (above : Bool) (d : Fin 3 → ℝ)
    (P : CoefficientSpace 3) (hP : coefficientEuclideanNorm P ≤ 2*R) :
    ‖grouped g U a L hL K b above d P‖ ≤
      volumeFactor d * incidence g U a L hL K b above d P := by
  let j := g.label bump
  let s := chosen g L hL K b P
  obtain ⟨_,_,_,_,hr⟩ := hres
  obtain ⟨_,hp,_⟩ := hr P hP
  have hvalue (i : g.Key) :
      ‖(parents g U a s i).value P‖ ≤ (j i).B.val.det * (j i).weight a 1 := by
    have hb : Continuous bump := (fixedPhysicalBump_contDiff 1 2 (by norm_num) (by norm_num)).continuous
    have h := affineMassWeight_dominates_integral 1 le_rfl a ha bump hb
      (fun x => fixedPhysicalBump_nonneg _ _ _ _ x) (j i).c (j i).ρ (j i).B
      (piece U a j s i) (hp.domination i) P
    rw [abs_of_pos (j i).B.property] at h
    exact h
  rw [low_support, incidence, mass, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have he := (Finset.mem_filter.mp hi).2
  by_cases hhit : P ∈ hit g U a L hL K b above i
  · rw [if_pos hhit, Set.indicator_of_mem hhit]
    exact (hvalue i).trans (mul_le_mul_of_nonneg_right
      ((determinant_comparable g hθ bump i).1.trans_eq (congrArg volumeFactor he))
      (weight_pos g a i))
  · simp [hhit]

#print axioms determinant_comparable
#print axioms grouped_le_mass
end PaperII.CubicSum
