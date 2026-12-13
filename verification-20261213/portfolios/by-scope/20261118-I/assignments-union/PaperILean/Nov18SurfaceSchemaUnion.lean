import PaperILean.Nov18SurfaceScaleTransfer
import PaperILean.GeneralAffineCharacter
import PaperILean.CoefficientChange

noncomputable section
namespace PaperI.SurfaceAssembly

open Set MeasureTheory CommonNullAssignment
open scoped ENNReal BigOperators

/-- A finite schema of normal orders, real signs and charts. Each component is
the pooled coefficient set for the *fixed* original label and scale. -/
theorem surface_schema_union {ι : Type*} [Fintype ι] {k : ℕ} (E : Set (CoefficientSpace k))
    (B : ι→Set (CoefficientSpace k)) (c : ι→ℕ) (A : NullScale) {P : ℝ} (hP : 2≤P)
    (hCover : E⊆⋃ i,B i)
    (hVol : ∀ i,volume (B i)≤ENNReal.ofReal (P^(c i)*A.S^(-((chi k:ℝ)+4)))) :
    let C := (∑ i,c i)+Fintype.card ι
    volume E≤ENNReal.ofReal (P^C*A.S^(-((chi k:ℝ)+4))) ∧
      volume E≤ENNReal.ofReal (P^C*A.S^(-(chi k:ℝ)-7/2)*A.K^(-(1/2:ℝ))) := by
  classical
  let d := ∑ i,c i
  have hp : 1≤P := by linarith
  have hdn (i : ι) : c i≤d := Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
  have hN : (Fintype.card ι:ℝ)≤P^(Fintype.card ι) := by
    have h : (Fintype.card ι:ℝ)≤(2:ℝ)^(Fintype.card ι) := by exact_mod_cast (Nat.lt_two_pow_self (n:=Fintype.card ι)).le
    exact h.trans (pow_le_pow_left₀ (by norm_num) hP _)
  have hs : 0≤A.S := zero_le_one.trans A.S_one
  let s := A.S^(-((chi k:ℝ)+4))
  have hn : 0≤s := Real.rpow_nonneg hs _
  have hpd : 0≤P^d*s := mul_nonneg (pow_nonneg (zero_le_one.trans hp) _) hn
  have ha : volume E≤ENNReal.ofReal (P^(d+Fintype.card ι)*s) := by
    calc
      _ ≤ ∑ i,volume (B i) := (measure_mono hCover).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _i : ι,ENNReal.ofReal (P^d*s) := Finset.sum_le_sum fun i _ =>
        (hVol i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp (hdn i)) hn))
      _ = ENNReal.ofReal ((Fintype.card ι:ℝ)*(P^d*s)) := by
        rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => hpd)]; simp [nsmul_eq_mul]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [pow_add]
        calc
          _ ≤ P^(Fintype.card ι)*(P^d*s) := mul_le_mul_of_nonneg_right hN hpd
          _ = _ := by ring
  refine ⟨ha,ha.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (assigned_aspect A.W_one A.ordered k) (by positivity)

/-- Pull the normalized physical label event back on the original polynomial
space. The original and normalized sets may be arbitrary. -/
theorem original_surface_frame_measure {k : ℕ} (p : PhysicalSpace)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.det≠0) (E : Set (CoefficientSpace k)) :
    volume ((affineCoefficientMap k p M) ⁻¹' E) =
      ENNReal.ofReal (|M.det|^(-(chi k:ℝ))) * volume E := by
  have he : MeasurableEmbedding (affineCoefficientMap k p M) :=
    (affineCoefficientEquiv k p M hM).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h := map_affineCoefficientMeasure k p M hM
  rw [coefficientMeasure_eq_volume,affineCoefficientMap_abs_det] at h
  rw [←he.map_apply,h,Measure.smul_apply,Real.rpow_neg (abs_nonneg _),Real.rpow_natCast]
  rfl

end PaperI.SurfaceAssembly
