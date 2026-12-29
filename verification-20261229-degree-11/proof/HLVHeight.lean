import HLVReceive

/-! II1592–1632. The regular assignment has its own tail exponent 1139.
Only nonnegative dyadic levels occur. In particular this sum is
independent of both the middle side and the surface exponent. -/
noncomputable section
open PaperI PaperII.LowDegrees PaperII.Anchors MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.LVChart

theorem degree11_powers (p η : ℝ) (hp : (chi 11 : ℝ)+3 < p) :
    let γ := middleLoss 11 ((1+η)*(p-1))
    1 < p ∧ 0 ≤ γ ∧ 0 < p-(chi 11 : ℝ)-3 ∧
      0 < p-(chi 11 : ℝ)-1-γ ∧ 0 < p-(chi 11 : ℝ)+1 := by
  norm_num [middleLoss,show chi 11 = 1001 by decide] at *
  all_goals repeat' apply And.intro
  all_goals linarith

theorem degree11_cost {q : ℝ} (hq : q < 1139) (I : Finset ℕ) :
    ∑ n ∈ I, ((2:ℝ)^n)^q * ((2:ℝ)^n)^(-(1139:ℝ)) ≤ dyadicSummationConstant (1139-q) := by
  have h := paid_decreasing (I.image Nat.cast) (1139-q) 1 (sub_pos.mpr hq) one_pos (by
    intro i hi
    obtain ⟨n,_,rfl⟩ := mem_image.mp hi
    rw [shell,zpow_natCast]
    exact one_le_pow₀ (by norm_num))
  rw [sum_image (show Set.InjOn ((↑) : ℕ → ℤ) (↑I) from Nat.cast_injective.injOn),Real.one_rpow,mul_one] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun n _ => ?_
  rw [shell,zpow_natCast,← Real.rpow_add (by positivity)]
  congr 1
  ring

theorem degree11_levels (t : ℕ) (p η : ℝ)
    (hp : (chi 11 : ℝ)+3 < p) (hη : 0 < η) (hs : (1+η)*(p-1) < 1139) :
    let q := (1+η)*(p-1)
    ∃ A : ℝ, ∃ b m : ℕ, 0 < A ∧
    ∀ (P Λ d₁ d₂ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < d₁ → d₁ ≤ 1 →
    ∀ {κ : Type} [Fintype κ] (c : κ → PhysicalSpace) (B : κ → Matrix (Fin 3) (Fin 3) ℝ)
      (sel : CoefficientSpace 11 → κ → Prop) (U : Set (CoefficientSpace 11)),
      (∀ j, (B j).det ≠ 0) →
      (∃ X, coefficientMeasure 11 X ≤ ENNReal.ofReal (P^t) ∧
        ∀ F ∈ U, ∀ j, sel F j → affineCoefficientMap 11 (c j) (B j) F ∈ X) →
      Levels c B sel U t P Λ d₁ →
      Dominated (vol B) sel U p
        ((P^t*Λ*(P^m*(1+Real.log P+Real.log d₁⁻¹)^m))^(p-1) *
          (P^t*(A*P^b*d₂^(-middleLoss 11 q)))) := by
  intro q
  obtain ⟨m,hres⟩ := resource_bound 11 t η hη
  let A := dyadicSummationConstant (1139-q)
  have hA : 0 < A := dyadicSummationConstant_pos _ (sub_pos.mpr hs)
  refine ⟨A,0,m,hA,?_⟩
  intro P Λ d₁ d₂ hP hΛ hd hd' κ _ c B sel U hB hbox h
  obtain ⟨X,hX,hin⟩ := hbox
  obtain ⟨E,ht,hg⟩ := h
  have hp1 := (degree11_powers p η hp).1
  have hP0 : 0 < P := by linarith
  have hL : 0 ≤ 1+Real.log P+Real.log d₁⁻¹ :=
    zero_le_one.trans (PaperII.Quartic.lg_one hP hd hd')
  let Y (j : κ) (n : ℕ) := if 0 < n then E j n else X
  let event (j : κ) (n : ℕ) := (affineCoefficientMap 11 (c j) (B j)) ⁻¹' Y j n
  rw [show middleLoss 11 q = 0 by rfl,neg_zero,Real.rpow_zero,pow_zero,mul_one,mul_one]
  refine unbanded hp1 (by positivity) (by positivity) (by positivity) hA.le
    (fun j => abs_pos.mpr (hB j)) (fun n : ℕ => (2:ℝ)^n)
    (fun n => ((2:ℝ)^n)^(-(1139:ℝ))) (fun _ => by positivity) (fun _ => by positivity)
    event ?_ ?_ (degree11_cost hs)
  · intro j n
    have hy : coefficientMeasure 11 (Y j n) ≤ ENNReal.ofReal (P^t * ((2:ℝ)^n)^(-(1139:ℝ))) := by
      by_cases hn : 0 < n
      · simpa only [Y,if_pos hn] using ht j n hn
      · simp [Y,Nat.eq_zero_of_not_pos hn,hX]
    refine (RateSix.original_anchor 11 (c j) (B j) (hB j) _ hy).trans_eq ?_
    unfold vol
    congr 1
    ring
  · intro F hF
    obtain ⟨f,z,hj,hpck,hm⟩ := hg F hF
    refine ⟨f,z,?_,hpck,hres P d₁ _ _ hP hd hd' hm⟩
    intro j hmem
    change affineCoefficientMap 11 (c j) (B j) F ∈ Y j (z (f j))
    unfold Y
    split
    · exact hj j hmem ‹_›
    · exact hin F hF j (mem_filter.mp hmem).2

#print axioms degree11_powers
#print axioms degree11_cost
#print axioms degree11_levels
end PaperII.LVChart
