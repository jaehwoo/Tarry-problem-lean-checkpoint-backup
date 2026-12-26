import CubicSumMass

/-! Paper II II681–683. Combine the two weighted inputs at the same
coarse shape and the same radius bins. All moment integrals are real. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}

def resource (g : Grid θ l u X) (a : PhysicalSpace → ℂ) (p : ℝ) (d : Fin 3 → ℝ) :=
  let j := g.label bump
  ∑ i ∈ g.family.filter (fun i => i.2.1.val = d),
    (j i).weight a 1 * (j i).B.val.det ^ (p-15)

theorem volume_factor_pos {L : ℝ} {hL : 0 < L} {d : Fin 3 → ℝ}
    (hd : d ∈ coarseDyadicShapes L hL) : 0 < volumeFactor d := by
  have h := (coarseDyadicShapes_admissible L hL d hd).2.2
  exact mul_pos (mul_pos (h 0).1 (h 1).1) (h 2).1

theorem density_transfer (g : Grid θ l u X) (hθ : θ ≤ 1)
    (a : PhysicalSpace → ℂ) (p : ℝ) (hp : 0 ≤ p)
    (d : Fin 3 → ℝ) (hd : d ∈ coarseDyadicShapes g.L g.hL) :
    volumeFactor d ^ p * Z (g.family.filter (fun i => i.2.1.val = d))
      (g.label bump) a 1 ≤ (64:ℝ)^p * resource g a p d := by
  let j := g.label bump
  unfold Z resource
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  let v := (j i).B.val.det
  let w := (j i).weight a 1
  have hv : 0 < v := (j i).B.property
  have hw : 0 ≤ w := weight_pos g a i
  have hh : volumeFactor d ≤ 64*v :=
    (congrArg volumeFactor he.symm).trans_le (determinant_comparable g hθ bump i).2
  change volumeFactor d ^ p * (w * (v^15)⁻¹) ≤ (64:ℝ)^p * (w * v^(p-15))
  calc
    _ ≤ (64*v)^p * (w * (v^15)⁻¹) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (volume_factor_pos hd).le hh hp) (by positivity)
    _ = _ := by
      have hr : v ^ (p-15) = v^p / v^15 := by
        simpa only [Nat.cast_ofNat] using (Real.rpow_sub_natCast hv.ne' p 15)
      rw [hr, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 64) hv.le]
      ring

/-- The bounds at II610 and II639 include all common losses in B and A,
respectively. The measurable function hypothesis refers to the grouped
integral itself. The mass and its selector are the actual ones from II624. -/
theorem shape_integral (g : Grid θ l u X) (hθ : θ ≤ 1)
    (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a)
    (L : ℝ) (hL : 0 < L) (K b R : ℝ) (C : ℕ → ℝ)
    (hres : Resolution g U a C R L hL (cubicThreshold K) b)
    (above : Bool) (d : Fin 3 → ℝ) (hd : d ∈ coarseDyadicShapes g.L g.hL)
    (p : ℝ) (hp : 18 < p) (A B : ℝ) (hA : 0 ≤ A) :
    let J := g.family.filter (fun i => i.2.1.val = d)
    let M := incidence g U a L hL K b above d
    let G := grouped g U a L hL K b above d
    let S := coefficientAnnulus 3 R
    let μ := coefficientMeasure 3
    AEMeasurable G (μ.restrict S) →
    IntegrableOn (fun P => M P ^ p) S μ →
    (∫ P in S, M P ^ p ∂μ) ≤ A * Z J (g.label bump) a 1 →
    resource g a p d ≤ B * W p d →
    IntegrableOn (fun P => ‖G P‖^p) S μ ∧
    moment p R G ≤ (A * (64:ℝ)^p * B) * W p d := by
  intro J M G S μ hm hi hM hB
  have hp' : 0 ≤ p := by linarith
  have hv := (volume_factor_pos hd).le
  have hvp := Real.rpow_nonneg hv p
  have hmaj := hi.const_mul (volumeFactor d ^ p)
  have hpt : ∀ᵐ P ∂μ.restrict S, ‖G P‖^p ≤ volumeFactor d ^ p * M P ^ p := by
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_coefficientAnnulus 3 R)] with P hP
    have hmn : 0 ≤ M P := mass_nonneg J _ P (fun i _ => weight_pos g a i)
    rw [← Real.mul_rpow hv hmn]
    exact Real.rpow_le_rpow (norm_nonneg _) (grouped_le_mass g hθ U a ha L hL K b R C
      hres above d P hP.2) hp'
  have hig : IntegrableOn (fun P => ‖G P‖^p) S μ := by
    apply hmaj.mono' (hm.norm.pow_const p).aestronglyMeasurable
    filter_upwards [hpt] with P hP
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hP
  refine ⟨hig,?_⟩
  calc
    _ ≤ ∫ P in S, volumeFactor d ^ p * M P ^ p ∂μ :=
      integral_mono_ae hig hmaj hpt
    _ ≤ volumeFactor d ^ p * (A * Z J (g.label bump) a 1) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hM hvp
    _ = A * (volumeFactor d ^ p * Z J (g.label bump) a 1) := by ring
    _ ≤ A * ((64:ℝ)^p * resource g a p d) :=
      mul_le_mul_of_nonneg_left (density_transfer g hθ a p hp' d hd) hA
    _ ≤ A * ((64:ℝ)^p * (B * W p d)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) hA
    _ = _ := by ring

#print axioms density_transfer
#print axioms shape_integral
end PaperII.CubicSum
