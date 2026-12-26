import AdaptivePiecesBounds

/-! Paper II II576. Conversion of finite derivative estimates into the
homogeneous C^N bound of the proposition, including the zero amplitude. -/

noncomputable section
open PaperI PaperII.DifferentialWeight
open scoped Classical Matrix.L2OpNorm
namespace PaperII.Adaptive

theorem rescale_unit {a : PhysicalSpace → ℂ}
    (ha : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) a)
    {N : ℕ} {A : ℝ} (hA : 0 < A) (hmax : CN a N A) :
    CN (fun v => A⁻¹ • a v) N 1 := by
  intro n hn x
  rw [iteratedFDeriv_const_smul_apply',norm_smul A⁻¹ (iteratedFDeriv ℝ n a x),Real.norm_of_nonneg (inv_pos.mpr hA).le]
  · exact (mul_le_mul_of_nonneg_left (hmax n hn x) (inv_pos.mpr hA).le).trans_eq
      (inv_mul_cancel₀ hA.ne')
  · exact ha.contDiffAt.of_le (mod_cast le_top)

/-- The comparison of intersecting dilates, size and overlap are the geometric
inputs. The denominator derivative, reciprocal and quotient estimates are
conclusions of the argument. The amplitude bound A is arbitrary, so one may
take the C^N norm. The constant precedes all adaptive data, including A. -/
theorem piece_derivatives (φ : PhysicalSpace → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ) (hc : HasCompactSupport φ)
    (N : ℕ) (K M : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (j : ι → Label) (s : Finset ι) (L : ℝ), 0 < L →
      (∀ i ∈ s, (j i).φ = φ) → (∀ i ∈ s, Bump L (j i)) →
      (∀ x, ((s.filter fun i => x ∈ tsupport (cutoff j i)).card : ℝ) ≤ M) →
      (∀ k ∈ s, ∀ i ∈ s,
        (frameBall (j k).c L (carrier (j k)).val ∩
         frameBall (j i).c L (carrier (j i)).val).Nonempty →
        ‖(carrier (j k)).val⁻¹ * (carrier (j i)).val‖ ≤ K) →
      (∀ i ∈ s, (j i).ρ * ‖(j i).B.val‖ ≤ 1) →
      ∀ (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ) (A : ℝ),
      (∀ x ∈ U, 1 ≤ finiteBumpSum s (cutoff j) x) →
      SmoothCompactAmplitude a → tsupport a ⊆ U → CN a N A →
      ∀ i ∈ s, CN (fun v => piece U a j s i (chartAt (j i) v)) N (C*A) := by
  obtain ⟨D,hD⟩ := denominator_derivatives φ hφ hc N K M hK
  obtain ⟨B,hB,hbump⟩ := affineBump_uniform_scaled_derivatives φ hφ hc N
  obtain ⟨C,hC,hquot⟩ := finiteNormalizedAmplitude_uniform_scaled_derivatives N B
    ((3:ℝ)^N) D hB (by positivity)
  refine ⟨C,hC,?_⟩
  intro ι j s L hL he hb hov hcmp hsize U a A hlower ha haU hmax i hi n hn u
  have sm (k : ι) (hk : k ∈ s) :
      ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) (cutoff j k) := by
    rw [cutoff, he k hk]
    exact affineBump_contDiff _ hφ _ _ _
  have G := smooth_chartAt (j i)
  have hs : SmoothCompactAmplitude (piece U a j s i) :=
    finiteNormalizedAmplitude_smoothCompact U a s (cutoff j) ha haU sm
      (fun x hx => (zero_lt_one.trans_le (hlower x hx)).ne') i
  by_cases hA : 0 < A
  · let b : PhysicalSpace → ℂ := fun x => A⁻¹ • a x
    have hbs : ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) b := ha.1.const_smul _
    have hbU : tsupport b ⊆ U := (tsupport_smul_subset_right (fun _ => A⁻¹) a).trans haU
    have bump (k : ℕ) (hk : k ≤ N) (v : PhysicalSpace) :
        ‖iteratedFDeriv ℝ k (fun w => cutoff j i (chartAt (j i) w)) v‖ ≤ B := by
      rw [cutoff, he i hi]
      exact hbump k hk _ _ (hb i hi).pos.ne' _ v
    have hden := hD j s L hL he hb hov hcmp i hi
    have hunit := affine_unit_derivatives b hbs N (rescale_unit ha.1 hA hmax)
      (j i) (hb i hi).pos (hsize i hi)
    have hr := hquot ι s (cutoff j) U b hbs hbU sm hlower _ G i hi _
      Set.Subset.rfl bump hunit (fun v hv => hden v hv.2) n hn u
    change ‖iteratedFDeriv ℝ n (fun v => piece U (fun y => A⁻¹ • a y) j s i
      (chartAt (j i) v)) u‖ ≤ C at hr
    simp only [piece_scale] at hr
    have hs' : ContDiffAt ℝ (↑n) (fun v => piece U a j s i (chartAt (j i) v)) u :=
      (hs.1.comp G).contDiffAt.of_le (mod_cast le_top)
    rw [iteratedFDeriv_const_smul_apply' hs',
      norm_smul A⁻¹ (iteratedFDeriv ℝ n (fun v => piece U a j s i (chartAt (j i) v)) u),
      Real.norm_of_nonneg (inv_pos.mpr hA).le, inv_mul_le_iff₀ hA] at hr
    exact hr.trans_eq (mul_comm _ _)
  · have hzero (x : PhysicalSpace) : a x = 0 := by
      have hx := hmax 0 (Nat.zero_le N) x
      rw [norm_iteratedFDeriv_zero] at hx
      exact norm_le_zero_iff.mp (hx.trans (le_of_not_gt hA))
    have hA0 : A = 0 := by
      have ht := hmax 0 (Nat.zero_le N) 0
      rw [norm_iteratedFDeriv_zero, hzero, norm_zero] at ht
      exact le_antisymm (le_of_not_gt hA) ht
    have hp0 : (fun v => piece U a j s i (chartAt (j i) v)) = fun _ => (0 : ℂ) := by
      funext v
      simp [piece,finiteNormalizedAmplitude,hzero]
    rw [hp0,iteratedFDeriv_zero_fun,Pi.zero_apply,norm_zero,hA0,mul_zero]

#print axioms rescale_unit
#print axioms piece_derivatives
end PaperII.Adaptive
