import WindowFrames
import WindowFixed

/-! I3001–3014. The original frame and determinant remain fixed through
coefficient integration. The right correction multiplies the stopping
window and the packing constant by uniform constants. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace PaperI.Incidence
open OriginalNets GlobalChart

theorem estimate_enlarge {k : ℕ} {κ : Type} [Fintype κ] {vol : κ → ℝ}
    {sel : CoefficientSpace k → κ → Prop} {U : Set (CoefficientSpace k)}
    {p T S : ℝ} (h : Estimate vol sel U p T) (hv : ∀ j, 0 < vol j) (ht : T ≤ S) :
    Estimate vol sel U p S := by
  intro b hb
  refine (h b hb).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ht ?_))
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (Real.rpow_nonneg (hb j) _) (Real.rpow_nonneg (hv j).le _)

theorem frame_budget {p C D : ℝ} (hC : 0 < C) (hD : 1 ≤ D) (e A B : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ P d Λ : ℝ, 2 ≤ P → 0 < d → d ≤ 1 → 0 ≤ Λ →
    C*(D*P^e)^A*(Λ*2^24)^(p-1)*(1+Real.log (D*P^e)+Real.log d⁻¹)^B ≤
      C'*P^(e*A)*Λ^(p-1)*(1+Real.log P+Real.log d⁻¹)^B := by
  have hD' := zero_lt_one.trans_le hD
  have hl := Real.log_nonneg hD
  let T := 1+Real.log D+(e:ℝ)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨C*D^A*((2:ℝ)^24)^(p-1)*T^B,by positivity,?_⟩
  intro P d Λ hP hd hd1 hΛ
  have hp : 1 ≤ P := by linarith
  have hp0 := zero_lt_one.trans_le hp
  have h1 := Real.log_nonneg hp
  have h2 := Real.log_nonneg ((one_le_inv₀ hd).mpr hd1)
  have hlog : 1+Real.log (D*P^e)+Real.log d⁻¹ ≤ T*(1+Real.log P+Real.log d⁻¹) := by
    rw [Real.log_mul hD'.ne' (pow_pos hp0 e).ne', Real.log_pow]
    unfold T
    have he : 0 ≤ (e:ℝ) := by positivity
    nlinarith only [he,h1,mul_nonneg hl h1,mul_nonneg hl h2,mul_nonneg he h2]
  have h0 := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hp (n:=e)))
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hlog B) (by positivity)) (le_of_eq ?_)
  rw [Real.mul_rpow hΛ (by positivity), mul_pow, mul_pow, pow_mul P]
  ring

def RawIncidence (k : ℕ) (p : ℝ) : Prop :=
  ∀ e : ℕ, 1 ≤ e → ∃ (C : ℝ) (A B : ℕ), 0 < C ∧
    ∀ (P : ℝ) (d : Fin 3 → ℝ) (Λ : ℝ), 2 ≤ P → (∀ i, 0 < d i) → (∀ i, d i ≤ 1) → 0 ≤ Λ →
    ∀ {κ : Type} [Fintype κ] (c : κ → PhysicalSpace) (L : κ → PositiveFrame),
      (∀ j, OriginalShape d (L j)) → OriginalPacking c L Λ →
    ∀ sub : CoefficientSpace k → κ → Prop,
      (∀ F j, sub F j → AugmentedTranslationStopped (P^e)
        (affineCoefficientMap k (c j) (L j).val F, c j, (L j).val)) →
      Estimate (fun j => |(L j).val.det|) sub univ p
        (C*P^A*Λ^(p-1)*(1+Real.log P+Real.log (d 0)⁻¹)^B)

theorem FixedIncidence.raw {k : ℕ} {p : ℝ} (h : FixedIncidence k p) : RawIncidence k p := by
  obtain ⟨C,A,B,hC,bound⟩ := h
  obtain ⟨D,hD,transfer⟩ := IncReg.stopped_rq k
  intro e he
  obtain ⟨C',hC',cost⟩ := frame_budget (p:=p) hC hD e A B
  refine ⟨C',e*A,B,hC',?_⟩
  intro P d Λ hP hd hd1 hΛ α _ c L hshape hpack sub hs
  have hp : 1 ≤ P := by linarith
  have hp0 := zero_lt_one.trans_le hp
  have he' : P ≤ P^e := by simpa only [pow_one] using pow_le_pow_right₀ hp he
  have hD' := (hP.trans he').trans (le_mul_of_one_le_left (pow_pos hp0 e).le hD)
  obtain ⟨q,g,U,hf⟩ := original_bins hd hd1 c L hshape
  have hb := hpack.bins q (diagonal (d 0) 2) g U hf
  have hv : ∀ j, 0 < |(L j).val.det| := fun j => abs_pos.mpr (L j).property.ne'
  refine estimate_enlarge ?_ hv (cost P (d 0) Λ hP (hd 0) (hd1 0) hΛ)
  refine bound _ d _ hD' hd hd1 (by positivity) q g
    (fun j => (hshape j).representative (hf j)) hb _ hv ?_ sub ?_
  · intro j
    exact (hf j).ratio
  · intro F j hj
    exact transfer _ (pow_pos hp0 e) _ _ _ _ _ (hf j) F (hs F j hj)

#print axioms FixedIncidence.raw
end PaperI.Incidence
