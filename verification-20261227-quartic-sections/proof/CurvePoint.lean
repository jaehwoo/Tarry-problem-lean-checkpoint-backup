import PaperILean.OriginalMiddleCutoff
import IncPhysSingular

/-! I3247–3254 at a single corrected point. The path through the
identity only realizes the measured tangent. No global reparametrization
of the algebraic section is needed to use its actual derivative. -/
noncomputable section
open PaperI PaperI.RegularSectionDifferential PaperI.PreparedBodyNormalization Matrix
namespace PaperII.CurveSection

noncomputable local instance : NormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.normedAddCommGroup
noncomputable local instance : NormedSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.normedSpace

private theorem identity_state {k : ℕ} (S : AugmentedState k) :
    augmentedPullback S 0 = S := by
  have h0 : originalUpperLinearMatrix 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [originalUpperLinearMatrix,Matrix.one_apply]
  have hv : (![0,0,0] : Fin 3 → ℝ) = 0 := by
    funext i
    fin_cases i <;> rfl
  simp [augmentedPullback, originalUpperCoefficientPullback, physicalPullback,h0,hv,
    affineCoefficientMap_identity]

theorem point_cutoff (qe : PublishedRealSemialgebraicity) (k : ℕ) (hk : 2 ≤ k) (w n : ℕ) :
    ∃ E : ℕ, ∀ (P H : ℝ) (d : Fin 3 → ℝ) (S : AugmentedState k) (v : Fin 6 → ℝ),
    2 ≤ P → 0 < H → 0 < d 0 → Monotone d → d 2 ≤ 1 →
    AugmentedTranslationStopped (2 * P^w) S → (∃ i, v i = 1) →
    coordinateL2Norm (augmentedOrbitMatrix k S *ᵥ v) ≤ P^n / H →
    (∀ i : Fin 3, P^(-(14:ℝ)) * d i ≤ descendingSingularValues S.2.2 (Fin.rev i) ∧
      descendingSingularValues S.2.2 (Fin.rev i) ≤ P^(14:ℝ) * d i) →
    H ≤ P^E / d 1 := by
  obtain ⟨C,_,hc⟩ := OriginalMiddleCutoff.original_middle_cutoff qe k hk n 0
    ((w:ℝ)+1) ((w:ℝ)+1) 14
  refine ⟨⌈C⌉₊,?_⟩
  intro P H d S v hP hH hd hm hu hs hv hder hc'
  have hP1 : 1 ≤ P := by linarith
  have hp : 0 < P := by linarith
  have hW : 0 < 2 * P^w := by positivity
  have hW' : 2 * P^w ≤ P^((w:ℝ)+1) := by
    rw [Real.rpow_add_one hp.ne',Real.rpow_natCast,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have hn : 1 ≤ coordinateL2Norm v := by
    obtain ⟨i,hi⟩ := hv
    have ha := abs_le_sqrt_sum_sq v i
    rw [hi,abs_one] at ha
    exact ha
  have hn' := zero_lt_one.trans_le hn
  let u := normalizedBody v
  let g : ℝ → Fin 6 → ℝ := fun s => s • u
  have hg : HasDerivAt g u 0 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id (0:ℝ)).smul_const u
  have hg0 : g 0 = 0 := zero_smul _ _
  have hξ : originalAffineBodyCoordinates (g 0) u = u := by
    rw [hg0]
    funext i
    fin_cases i <;> simp [originalAffineBodyCoordinates]
  have hnorm : coordinateL2Norm u = 1 := by
    rw [show u = (coordinateL2Norm v)⁻¹ • v by rfl,coordinateL2Norm_smul,
      abs_of_pos (inv_pos.mpr hn'),inv_mul_cancel₀ hn'.ne']
  have he : augmentedPullback S (g 0) = S := by rw [hg0,identity_state]
  have hb : augmentedStateNorm (deriv (fun s => augmentedPullback S (g s)) 0) ≤ P^(n:ℝ)/H := by
    rw [(augmentedPullback_hasDerivAt_body S g u 0 hg).deriv,he,hξ,Real.rpow_natCast]
    rw [augmentedOrbitMatrix_mulVec] at hder
    change augmentedStateNorm (augmentedOrbitDifferential k S v) ≤ _ at hder
    rw [show u = (coordinateL2Norm v)⁻¹ • v by rfl,map_smul,augmentedStateNorm_smul,
      abs_of_pos (inv_pos.mpr hn')]
    exact (mul_le_of_le_one_left (augmentedStateNorm_nonneg _) (inv_le_one_of_one_le₀ hn)).trans hder
  have hh := hc P H d S g u 0 (2*P^w)⁻¹ hP hH hd hm hu hg
    (by rw [he];exact hs.1.trans hW')
    (by rw [Real.rpow_neg hp.le];exact (inv_le_inv₀ (Real.rpow_pos_of_pos hp _) hW).mpr hW')
    (by intro z;rw [he,inv_pow];simpa only [_root_.zpow_neg,_root_.zpow_ofNat] using hs.2 z)
    (by rw [hξ,hnorm];simp) hb (by rw [he];exact hc')
  refine hh.trans (div_le_div_of_nonneg_right ?_ (hd.trans_le (hm (by decide : (0:Fin 3) ≤ 1))).le)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hP1 (Nat.le_ceil _)

#print axioms point_cutoff
end PaperII.CurveSection
