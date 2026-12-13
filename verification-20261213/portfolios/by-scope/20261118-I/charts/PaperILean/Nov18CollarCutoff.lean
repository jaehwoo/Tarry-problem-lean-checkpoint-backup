import PaperILean.Nov18CollarRaw

noncomputable section
namespace PaperI.CollarVolume

open Filter ParentLift StrongAtlas StrongAtlasActualConstantColumn NullSlice WideRibbon CollarNet
open DerivativeAtlasClosure (normalizationConstant)
open scoped Topology Matrix

private theorem cutoff_product {P K J N Q t : ℝ} {p b a e d : ℕ}
    (hP : 2≤P) (hJ : 0≤J) (hK : |K|≤P^p) (hN : (P^a)⁻¹≤N)
    (hQ : (P^b)⁻¹≤Q) (ht : 1/2≤t) (h : |K|^e*J=N*Q*t^d) :
    (P^(a+b+d+p*e))⁻¹≤J := by
  have hP0 : 0<P := by linarith
  have ht0 : 0≤t := by linarith
  have ha : 0≤N := (by positivity : 0≤(P^a)⁻¹).trans hN
  have hb : 0≤Q := (by positivity : 0≤(P^b)⁻¹).trans hQ
  have hd : (P^d)⁻¹≤t^d := by
    rw [← inv_pow]
    have hInv : P⁻¹≤(1/2:ℝ) := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hP
    exact pow_le_pow_left₀ (by positivity) (hInv.trans ht) d
  have hh : (P^a)⁻¹*(P^b)⁻¹*(P^d)⁻¹≤(P^p)^e*J := calc
    _ ≤ N*Q*t^d := mul_le_mul (mul_le_mul hN hQ (by positivity) ha) hd (by positivity) (mul_nonneg ha hb)
    _ = _ := h.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hK e) hJ
  apply le_of_mul_le_mul_right _ (pow_pos (pow_pos hP0 p) e)
  calc
    _ = (P^a)⁻¹*(P^b)⁻¹*(P^d)⁻¹ := by
      rw [pow_add,pow_add,pow_add,pow_mul]
      field_simp
      ring
    _ ≤ _ := hh.trans_eq (mul_comm _ _)

theorem baseRaw_cutoff {k : ℕ} (hk : 6≤k) (p b : ℕ) {P : ℝ} (hP : 2≤P)
    {S : Seed} (hS : S.Smooth (2*k+1)) (hS0 : S.Centered) (hJ : 1/2≤S.jac 0)
    (F : CoefficientSpace k) (c : Tangent → ℝ) (hc : ContDiffAt ℝ 2 c 0) (hc0 : c 0=0)
    (hc1 : HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0) (hzz : wideGraphZZ c=0)
    (hRoot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F 1 ![c v,v 0,v 1]=0)
    (hκ : originalNormalPhase F 2 0≠0) (hp : |originalNormalPhase F 2 0|≤P^p)
    (hQ : (P^b)⁻¹≤|seedQuadratic k hk S c|) :
    ContDiffAt ℝ 1 (baseRaw k hk S) F ∧
      (P^(b+chi k+p*((k-2)^2+2)))⁻¹≤|(fderiv ℝ (baseRaw k hk S) F).det| := by
  obtain ⟨hSm,he⟩ := baseRaw_det hk hS hS0 (by linarith) F c hc hc0 hc1 hzz hRoot hκ
  have hz : (P^0)⁻¹≤(1:ℝ) := by simp
  have hJ' := hJ.trans (le_abs_self _)
  refine ⟨hSm,?_⟩
  simpa only [zero_add] using (cutoff_product hP (abs_nonneg _) hp hz hQ hJ'
    (by simpa only [one_mul] using he))

theorem liftedRaw_cutoff {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (p b : ℕ) :
    ∃ q : ℕ, ∀ {P : ℝ}, 2≤P → ∀ {S : Seed}, S.Smooth (2*(k-r)+1) → S.Centered → 1/2≤S.jac 0 →
      ∀ (F : CoefficientSpace k) (c : Tangent → ℝ), ContDiffAt ℝ 2 c 0 → c 0=0 →
      HasFDerivAt c (0 : Tangent →L[ℝ] ℝ) 0 → wideGraphZZ c=0 →
      (∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1]=0) →
      originalNormalPhase F (r+2) 0≠0 → |originalNormalPhase F (r+2) 0|≤P^p →
      (P^b)⁻¹≤|seedQuadratic (k-r) hD S c| →
      ContDiffAt ℝ 1 (liftedRaw k r hr hrk hD S) F ∧
        (P^q)⁻¹≤|(fderiv ℝ (liftedRaw k r hr hrk hD S) F).det| := by
  let C := |normalizationConstant k r hr|
  have hc : 0<C := abs_pos.mpr (DerivativeAtlasClosure.normalizationConstant_ne_zero k r hr)
  obtain ⟨a,ha⟩ := uniform_constant_le_power C⁻¹
  refine ⟨a+b+chi k+p*((k-r-2)^2+2),?_⟩
  intro P hP S hS hS0 hJ F G hG hG0 hG1 hzz hRoot hκ hp hQ
  obtain ⟨hSm,he⟩ := liftedRaw_det hr hrk hD hord hS hS0 (by linarith) F G hG hG0 hG1 hzz hRoot hκ
  have hc' : (P^a)⁻¹≤C := (inv_le_comm₀ (by positivity) hc).2 (ha P hP)
  exact ⟨hSm,cutoff_product hP (abs_nonneg _) hp hc' hQ (hJ.trans (le_abs_self _)) he⟩

end PaperI.CollarVolume
