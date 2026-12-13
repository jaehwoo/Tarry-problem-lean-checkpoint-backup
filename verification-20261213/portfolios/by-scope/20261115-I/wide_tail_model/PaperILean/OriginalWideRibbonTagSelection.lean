import PaperILean.OriginalWideRibbonTagMembership

/-! Use a single finite slope grid independent of all actual endpoint
coefficients. Its height loss is exactly the ordinary determinant loss. -/

noncomputable section
namespace PaperI.WideRibbon
open Set StrongAtlas StrongAtlasActualConstantColumn NullSlice ParentLift

theorem uniform_wide_tag_slopes (D : ℕ) (hD : 7≤D) (se sp : ℕ) :
    ∃ b q : ℕ, ∀ (P : ℝ), 2≤P → ∃ T : Finset ℝ,
      (∀ t∈T, |t|≤1) ∧ (T.card:ℝ)≤P^b ∧
      ∀ w H r B e : ℝ, H≤w → 1≤H → |r|+|B|≤P^sp → (P^sp)⁻¹≤|B| → |e|≤P^(se+1)*w →
        ∃ t∈T, P^(-(q:ℝ))*H^(-(determinantLoss D:ℝ))≤
          |quadraticDet D (by omega) false (r/2) (B+r*(e+t*w/H))
            (B*(e+t*w/H)+(r/2)*(e+t*w/H)^2)| := by
  let C := max sp (se+1)
  obtain ⟨N,hN⟩ := original_wide_atlas_slope_grid D hD
  obtain ⟨b,hb⟩ := uniform_constant_le_power ((tD D+2:ℕ):ℝ)
  refine ⟨b,N+C*determinantLoss D+C*tD D,?_⟩
  intro P hP
  have hp : 0<P := by linarith
  have h1 : 1≤P := by linarith
  obtain ⟨T,hT,hcard,hroot⟩ := hN P C 0 1 hP (by positivity) le_rfl (by norm_num) le_rfl
    (by rw [neg_zero,Real.rpow_zero])
  refine ⟨T,fun t ht => ?_,(by exact_mod_cast hcard : (T.card:ℝ)≤(tD D+2:ℕ)).trans (hb P hP),?_⟩
  · have hh := hT t ht
    rw [abs_of_nonneg hh.1]
    exact hh.2
  · intro w H r B e hWH hH hrs hB hE
    have hPsp : P^sp≤P^C := pow_le_pow_right₀ h1 (le_max_left _ _)
    have hPe : P^(se+1)≤P^C := pow_le_pow_right₀ h1 (le_max_right _ _)
    have hBn : P^(-(C:ℝ))≤|B| := by
      rw [Real.rpow_neg hp.le,Real.rpow_natCast]
      exact (inv_anti₀ (pow_pos hp _) hPsp).trans hB
    have hRs : |r|+|B| ≤ P^(C:ℝ) := hrs.trans (by simpa only [Real.rpow_natCast] using hPsp)
    have hEs : |e| ≤ P^(C:ℝ)*w := hE.trans (mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_natCast] using hPe) (by linarith))
    obtain ⟨t,ht,_,hQ⟩ := hroot w H r B e hWH hH hRs hBn hEs
    refine ⟨t,ht,?_⟩
    have hH0 : 0≤H := by linarith
    simpa only [zero_add,Nat.cast_add,Nat.cast_mul,← Real.rpow_intCast H,Int.cast_neg,Int.cast_natCast] using hQ

theorem uniform_wide_seed_constant (k e : ℕ) :
    ∃ a : ℕ, ∀ P : ℝ, 2≤P → (2*(P^e/1)+3)^k≤P^a := by
  obtain ⟨b,hb⟩ := uniform_constant_le_power 5
  refine ⟨(b+e)*k,?_⟩
  intro P hP
  have h1 : 1≤P^e := one_le_pow₀ (by linarith)
  have h5 := hb P hP
  rw [div_one,pow_mul P (b+e) k,pow_add]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 5*P^e := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)

theorem uniform_fixed_normalization {k r : ℕ} (hr : 1≤r) :
    ∃ s : ℕ, ∀ P : ℝ, 2≤P →
      (P^s)⁻¹ ≤ |DerivativeAtlasClosure.normalizationConstant k r hr| := by
  let C := |DerivativeAtlasClosure.normalizationConstant k r hr|
  have hC : 0<C := abs_pos.mpr (DerivativeAtlasClosure.normalizationConstant_ne_zero k r hr)
  obtain ⟨s,hs⟩ := uniform_constant_le_power C⁻¹
  refine ⟨s,fun P hP => ?_⟩
  simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hC) (hs P hP)

end PaperI.WideRibbon
