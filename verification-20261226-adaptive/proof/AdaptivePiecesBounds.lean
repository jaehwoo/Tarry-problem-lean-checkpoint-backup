import AdaptivePieces
import AdaptiveCarrier

/-! II576 and II599. Derivative estimates on the actual scaled carriers.
The common bump is fixed before the number, sizes and aspect ratios of
the labels are chosen. -/
noncomputable section
open PaperI PaperII.DifferentialWeight
open scoped Classical Matrix.L2OpNorm
namespace PaperII.Adaptive

def chartAt (j : Label) (v : PhysicalSpace) : PhysicalSpace :=
  j.c + j.ρ • j.B.val.mulVec v

theorem smooth_chartAt (j : Label) :
    ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (chartAt j) :=
  physicalAffineMap_contDiff _ _ _

theorem chartAt_carrier (j : Label) (hr : 0 < j.ρ) :
    chartAt j = fun v => j.c + (carrier j).val.mulVec v := by
  funext v
  rw [carrier_val j hr, Matrix.smul_mulVec_assoc]
  rfl

theorem piece_scale {ι : Type*} (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (j : ι → Label) (s : Finset ι) (i : ι) (A : ℝ) (x : PhysicalSpace) :
    piece U (fun y => A • a y) j s i x = A • piece U a j s i x := by
  by_cases hx : x ∈ U
  · by_cases hi : i ∈ s
    · simp only [piece,finiteNormalizedAmplitude,if_pos hx,if_pos hi]
      exact smul_comm _ _ _
    · simp [piece,finiteNormalizedAmplitude,hx,hi]
  · simp [piece,finiteNormalizedAmplitude,hx]

theorem cutoff_carrier {ι : Type*} (j : ι → Label) (i : ι) (hi : 0 < (j i).ρ) :
    cutoff j i = affineBump (j i).φ (j i).c 1 (carrier (j i)) := by
  letI := invertibleOfNonzero hi.ne'
  funext x
  simp only [cutoff,affineBump,normalizedFrameCoordinates,inv_one,one_smul,carrier_val _ hi,
    Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr (j i).B.property.ne'),invOf_eq_inv,
    Matrix.smul_mulVec_assoc]

/-- Derivatives of S in each selected chart. Only cutoffs meeting that
point are charged. No factor depending on the catalogue size occurs. -/
theorem denominator_derivatives (φ : PhysicalSpace → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ) (hc : HasCompactSupport φ)
    (N : ℕ) (K M : ℝ) (hK : 1 ≤ K) :
    ∃ D : ℝ, ∀ {ι : Type} (j : ι → Label) (s : Finset ι) (L : ℝ), 0 < L →
      (∀ i ∈ s, (j i).φ = φ) → (∀ i ∈ s, Bump L (j i)) →
      (∀ x, ((s.filter fun i => x ∈ tsupport (cutoff j i)).card : ℝ) ≤ M) →
      (∀ k ∈ s, ∀ i ∈ s,
        (frameBall (j k).c L (carrier (j k)).val ∩
         frameBall (j i).c L (carrier (j i)).val).Nonempty →
        ‖(carrier (j k)).val⁻¹ * (carrier (j i)).val‖ ≤ K) →
      ∀ i ∈ s, ∀ u, chartAt (j i) u ∈ tsupport (cutoff j i) →
        ∀ n ≤ N, ‖iteratedFDeriv ℝ n (fun v => finiteBumpSum s (cutoff j)
          (chartAt (j i) v)) u‖ ≤ D := by
  obtain ⟨C,hC,hbound⟩ := affineBump_uniform_mixed_derivatives φ hφ hc N K hK
  refine ⟨M*C,?_⟩
  intro ι j s L hL he hb hov hcmp i hi u hu n hn
  have sub (k : ι) (hk : k ∈ s) :
      tsupport (cutoff j k) ⊆ frameBall (j k).c L (carrier (j k)).val := by
    rw [carrier_ball _ _ (hb k hk).pos]
    exact affineBump_tsupport_subset _ L hL (hb k hk).support _ _ (hb k hk).pos _
  have sm (k : ι) (hk : k ∈ s) :
      ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (cutoff j k) := by
    rw [cutoff, he k hk]
    exact affineBump_contDiff _ hφ _ _ _
  refine norm_iteratedFDeriv_finite_sum_le_local_count s (cutoff j)
    (fun k => tsupport (cutoff j k)) (fun _ _ => Set.Subset.rfl) _
    (smooth_chartAt (j i)) sm n u C M hC.le (hov _) ?_
  intro k hk hx
  have hrel := hcmp k hk i hi ⟨_,sub k hk hx,sub i hi hu⟩
  rw [cutoff_carrier j k (hb k hk).pos, he k hk, chartAt_carrier _ (hb i hi).pos]
  simpa only [one_smul] using
    hbound n hn (j i).c (j k).c 1 one_ne_zero _ _ hrel u

/-- Upper bound for the physical C^N norm in the default coordinates. -/
def CN (a : PhysicalSpace → ℂ) (N : ℕ) (A : ℝ) : Prop :=
  ∀ n ≤ N, ∀ x, ‖iteratedFDeriv ℝ n a x‖ ≤ A

theorem affine_unit_derivatives (a : PhysicalSpace → ℂ)
    (ha : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) a)
    (N : ℕ) (ha1 : CN a N 1) (i : Label) (hi : 0 < i.ρ)
    (hsize : i.ρ * ‖i.B.val‖ ≤ 1) :
    ∀ n ≤ N, ∀ u, ‖iteratedFDeriv ℝ n (fun v => a (chartAt i v)) u‖ ≤ (3:ℝ)^N := by
  have hmap : ‖frameLinearMap (carrier i).val‖ ≤ 3 := by
    refine (frameLinearMap_norm_le_three_opNorm _).trans ?_
    rw [carrier_norm i hi]
    exact mul_le_of_le_one_right (by norm_num) hsize
  intro n hn u
  rw [chartAt_carrier i hi]
  have h := norm_iteratedFDeriv_affine_comp_le a ha i.c (frameLinearMap (carrier i).val) n u
  simp only [frameLinearMap_apply] at h
  exact h.trans ((mul_le_of_le_one_left (by positivity) (ha1 n hn _)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) hmap n).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hn)))

#print axioms cutoff_carrier
#print axioms denominator_derivatives
#print axioms affine_unit_derivatives
end PaperII.Adaptive
