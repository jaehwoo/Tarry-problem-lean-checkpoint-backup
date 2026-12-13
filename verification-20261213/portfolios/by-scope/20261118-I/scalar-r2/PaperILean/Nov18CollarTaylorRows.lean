import PaperILean.Nov18CollarSameTag
noncomputable section
namespace PaperI.CollarScalar
open CollarVolume CollarNet CommonNullAssignment WideRibbon StrongAtlas StrongAtlasActualConstantColumn NullSlice
open Preparation Filter Set
open scoped ContDiff

private theorem physical_composition (f : Tangent → ℝ) (T : Seed) :
    (f ∘ tangentMap T) ∘ tangentOfPlane = (f ∘ tangentOfPlane) ∘ T.map := by
  funext x
  simp [Function.comp_apply,tangentMap_apply]

theorem scalar_taylor_of_retained {k : ℕ} (J : CoefficientSpace k) (G : Tangent → ℝ)
    (hG : ContDiffAt ℝ (2*k:ℕ) G 0) (hG₀ : G 0=0)
    {T : Seed} (hT : T.Smooth (2*k)) (hT0 : T.Centered) {L A : ℝ} (hL : 1≤L) (hA : 0≤A)
    (hB : ∀ n, 0 < n → n≤k →
      retainedBoundedWidth k ((graphRestriction J G n ∘ tangentOfPlane) ∘ T.map) L A)
    (hC : retainedCriticalWidth k ((graphRestriction J G 0 ∘ tangentOfPlane) ∘ T.map) L A) :
    ScalarTaylorBounds J G T L A := by
  intro n hn i j hi hij
  have hLpos : 0 < L := by linarith
  let f := graphRestriction J G n
  have hT0' := tangentMap_center hT0
  have ht : ContDiffAt ℝ (2*k:ℕ) (f ∘ tangentMap T) 0 :=
    (show ContDiffAt ℝ (2*k:ℕ) f (tangentMap T 0) by
      rw [hT0']; exact graphRestriction_contDiffAt J n hG).comp 0 (tangentMap_smooth hT)
  have ht' : ContDiffAt ℝ (2*k:ℕ) ((f ∘ tangentOfPlane) ∘ T.map) 0 := by
    rw [←physical_composition]
    exact (show ContDiffAt ℝ (2*k:ℕ) (f ∘ tangentMap T) (tangentOfPlane 0) by rwa [map_zero]).comp 0
      tangentOfPlane.contDiff.contDiffAt
  have hW : 0 ≤ (if n=0 then parentWidth L i j else scalarWidth L i j) := by
    unfold parentWidth scalarWidth parentNativeWidth boundedNativeWidth
    split <;> positivity
  apply spatialTaylorCoeff_le_of_mixedJet i j (ht.of_le (coe_order_le hij)) (mul_nonneg hA hW)
  rw [physical_composition]
  by_cases hz : n=0 ∧ i+j=0
  · obtain ⟨rfl,hz⟩ := hz
    have hi0 : i=0 := by omega
    have hj0 : j=0 := by omega
    subst i; subst j
    have hval : graphRestriction J G 0 0 = 0 := by
      simp [graphRestriction,originalNormalPhase,hG₀,iteratedFDeriv_zero_apply,
        show (![0,0,0] : Fin 3 → ℝ)=0 by ext x; fin_cases x <;> rfl,phase_zero]
    simpa only [mixedJet_zero_right,horizontalJet_zero,Function.comp_apply,Seed.centered_map hT0,
      map_zero,f,hval,abs_zero] using (mul_nonneg hA hW)
  have hwt := rounded_scalar_rows (n:=n) ht' (fun h => hB n (by omega) hn) (fun h => by simpa [f,h] using hC)
    i j hij hi (by omega)
  have he : (if n=0 then parentWidth L i j else scalarWidth L i j) =
      (L^(if n=0 ∧ j=0 then i-1 else i))⁻¹ := by
    unfold parentWidth scalarWidth parentNativeWidth boundedNativeWidth
    by_cases hn₀ : n=0 <;> by_cases hj₀ : j=0
    · have hip : 1 ≤ i := by omega
      simp only [hn₀,hj₀,if_true,and_self,Real.one_rpow,one_mul]
      rw [show -(i:ℝ)+1 = -((i-1:ℕ):ℝ) by rw [Nat.cast_sub hip]; push_cast; ring,
        Real.rpow_neg hLpos.le,Real.rpow_natCast]
    · simp [hn₀,hj₀,Real.rpow_neg hLpos.le]
    · simp [hn₀,hj₀,Real.rpow_neg hLpos.le]
    · simp [hn₀,hj₀,Real.rpow_neg hLpos.le]
  rw [he,←div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hLpos _)).mpr hwt

end PaperI.CollarScalar
