import RUVReceive
import RUVHeight

/-! II1425–1439, II1560–1562. Absorb the logarithm of the preparation scale
into a power of that same scale. The physical middle side drops out. -/
noncomputable section
open PaperI PaperII.LowDegrees PaperII.Anchors PaperII.Quartic MeasureTheory
open scoped Classical ENNReal
namespace PaperII.UVChart

theorem printed_log {P d : ℝ} (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) :
    1 + Real.log P + Real.log d⁻¹ ≤ P*(1 + Real.log d⁻¹) := by
  have hl := Real.log_nonneg ((one_le_inv₀ hd).mpr hd')
  have hp := Real.log_le_sub_one_of_pos (by linarith : 0 < P)
  nlinarith

theorem printed_budget {P d : ℝ} (s : ℕ) (hP : 2 ≤ P) (hd : 0 < d) (hd' : d ≤ 1) :
    (budget P d)^s ≤ P^(2*s)*(1+Real.log d⁻¹)^s := by
  have hP0 : 0 ≤ P := by linarith
  have hlo := zero_le_one.trans (lg_one hP hd hd')
  refine (pow_le_pow_left₀ (mul_nonneg hP0 hlo)
    (mul_le_mul_of_nonneg_left (printed_log hP hd hd') hP0) s).trans_eq ?_
  rw [mul_pow,mul_pow,two_mul,pow_add]
  ring

theorem printed_price {C p P Λ d d₂ : ℝ} (u w : ℕ)
    (hC : 0 ≤ C) (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hd : 0 < d) (hd' : d ≤ 1) :
    price C u w p P Λ d d₂ 0 ≤ C*P^(u+w)*Λ^(p-1)*(1+Real.log d⁻¹)^w := by
  rw [price,neg_zero,Real.rpow_zero,mul_one]
  have hP0 : 0 ≤ P := by linarith
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (lg_one hP hd hd')) (printed_log hP hd hd') w)
    (by positivity : 0 ≤ C*P^u*Λ^(p-1))).trans_eq ?_
  rw [mul_pow,pow_add]
  ring

theorem printed_bound {κ : Type} [Fintype κ] {B : κ → Matrix (Fin 3) (Fin 3) ℝ}
    {e : CoefficientSpace 7 → κ → Prop} {S : Set (CoefficientSpace 7)}
    {C p P Λ d d₂ : ℝ} {u w : ℕ}
    (hC : 0 ≤ C) (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hd : 0 < d) (hd' : d ≤ 1)
    (h : Dominated (vol B) e S p (price C u w p P Λ d d₂ 0))
    (b : κ → ℝ) (hb : ∀ j, 0 ≤ b j) :
    (∫⁻ Y in S, (ENNReal.ofReal (∑ j, if e Y j then b j * |(B j).det| else 0))^p
      ∂coefficientMeasure 7) ≤
    ENNReal.ofReal (C*P^(u+w)*Λ^(p-1)*(1+Real.log d⁻¹)^w *
      ∑ j, b j^p * |(B j).det|^(p-210)) := by
  have h' := DChart.dom_mono (fun j => abs_nonneg ((B j).det))
    (printed_price u w hC hP hΛ hd hd') h
  have h'' := h'.estimate b hb
  rw [show chi 7 = 210 by decide,Nat.cast_ofNat] at h''
  exact h''

#print axioms printed_log
#print axioms printed_budget
#print axioms printed_price
#print axioms printed_bound
end PaperII.UVChart
end

/-! II1425–1439, II1560–1562. Apply the ordinary estimate to the regular d-chart
selection only. The short levels use the original stopped window. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors MeasureTheory
open scoped Classical ENNReal
open PaperII.Quartic (budget budget_ge lg lg_one double_cost)
namespace PaperII.UVChart

theorem branch_majorant (p η : ℝ)
    (hp : (chi 7 : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < 243) :
    let γ := middleLoss 7 ((1+η)*(p-1))
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t → ∃ C : ℝ, ∃ m n : ℕ, 0 < C ∧
    ∀ (P Λ d₁ d₂ : ℝ), 2 ≤ P → 0 ≤ Λ → 0 < d₁ → d₁ ≤ 1 → 0 < d₂ → d₂ ≤ 1 →
    ∀ {κ : Type} [Fintype κ] (c : κ → PhysicalSpace) (B A : κ → Matrix (Fin 3) (Fin 3) ℝ)
      (ℓ : κ → Fin 3 → ℝ) (g : κ → Gp) (sel : CoefficientSpace 7 → κ → Prop)
      (U : Set (CoefficientSpace 7)),
      (∀ j, (B j).det ≠ 0) → (∀ j, IncFrame.Data (ℓ j) (c j) (B j) (g j) (A j)) →
      (∀ Y ∈ U, ∀ j, sel Y j → AugmentedTranslationStopped P
        (augmentedPullback (FollowLabel.diagonalState (ℓ j) Y) (g j))) →
      Levels c B sel U t (budget P d₁) Λ d₁ →
      Dominated (vol B) sel U p (price C m n p P Λ d₁ d₂ γ) := by
  intro γ
  obtain ⟨t₀,hbox⟩ := anchor_box 7
  refine ⟨t₀,?_⟩
  intro t ht
  obtain ⟨A,b,l,hA,hu⟩ := degree7_levels t p η hp hη hs
  obtain ⟨hp1,hγ,_⟩ := degree7_powers p η hp
  obtain ⟨C,m,n,hC,hcost⟩ := double_cost t l b A p γ hA hp1 hγ
  refine ⟨C,m,n,hC,?_⟩
  intro P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂' κ _ c B A' ℓ g sel U hB hf hstop hr
  have hPQ := budget_ge hP hd hd'
  have hQ := hP.trans hPQ
  have h0 : 0 < budget P d₁ := by linarith
  have hL : 0 ≤ 1+Real.log (budget P d₁)+Real.log d₁⁻¹ := zero_le_one.trans (lg_one hQ hd hd')
  obtain ⟨W,_,hw,hin⟩ := hbox P hP
  have hw' := hw.trans (ENNReal.ofReal_le_ofReal
    ((pow_le_pow_right₀ (by linarith : 1 ≤ P) ht).trans (pow_le_pow_left₀ (by linarith) hPQ _)))
  have ha := hu _ Λ d₁ d₂ hQ hΛ hd hd' c B sel U hB
    ⟨W,hw',fun Y hY j hj => hin (hf j) Y (hstop Y hY j hj)⟩ hr
  have hprice := hcost P Λ d₁ d₂ hP hΛ hd hd' hd₂ hd₂'
  dsimp only at hprice
  refine DChart.dom_mono (fun _ => abs_nonneg _) (le_trans ?_ hprice) ha
  have hn : 0 ≤ lg (budget P d₁) d₁ := hL
  have hx : 0 ≤ ((budget P d₁)^t*Λ*((budget P d₁)^l*lg (budget P d₁) d₁^l))^(p-1) *
      ((budget P d₁)^t*(A*(budget P d₁)^b*d₂^(-γ))) := by positivity
  exact (le_add_of_nonneg_right hx).trans
    (le_mul_of_one_le_left (add_nonneg hx hx) (Real.one_le_rpow (by norm_num) (by linarith)))

#print axioms branch_majorant
end PaperII.UVChart
end

/-! II1425–1439, II1560–1562. The allocation in the regular estimate is exactly
the allocation in the original-label coefficient event. No upper cutoff is needed. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperII.LowDegrees PaperII.Anchors Finset
open PaperII.Quartic (height budget budget_ge)
open scoped Classical
namespace PaperII.UVChart

variable {κ ρ : Type} {r N n l t : ℕ} {K M W D P Λ d₁ : ℝ}
    {F : ∀ z : Five 7, Family z K M r N W}

def assigned (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (Y : CoefficientSpace 7) :=
  receiveBin A q (fun j => input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j))

theorem height_length (z : PaperI.GlobalChart.Piece F) :
    height (level z) = GlobalChart.length z := by
  unfold GlobalChart.length
  cases level z <;> simp [height]

theorem regular_levels [Fintype κ] {c : κ → PhysicalSpace}
    {B : κ → Matrix (Fin 3) (Fin 3) ℝ} {sel : CoefficientSpace 7 → κ → Prop}
    {U : Set (CoefficientSpace 7)}
    (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hd : 0 < d₁) (hd' : d₁ ≤ 1)
    (hcnt : BinCounts (ρ:=ρ) A P d₁ 24 n l) (hp : BinPacking q g univ Λ 24)
    (hn : n ≤ t) (hl : l ≤ t)
    (hcov : ∀ Y ∈ U, ∀ j, sel Y j → ∃ i, assigned A q ℓ g Y i j)
    (htail : Tails c B sel U (assigned A q ℓ g) (fun i => level i.2) (budget P d₁) t) :
    Levels c B sel U t (budget P d₁) Λ d₁ := by
  have hPQ := budget_ge hP hd hd'
  have hQ := hP.trans hPQ
  have hQ' : 1 ≤ budget P d₁ := by linarith
  have hpow {m : ℕ} (hm : m ≤ t) : P^m ≤ (budget P d₁)^t :=
    (pow_le_pow_left₀ (by linarith) hPQ _).trans (pow_le_pow_right₀ hQ' hm)
  apply received_levels hQ hd hd' htail hcov
  · intro Y _ i
    refine (hcnt.count q (fun v => FollowLabel.diagonalState (ℓ v) Y) g univ Λ hΛ hp i).trans ?_
    rw [← height_length]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hpow hn) hΛ)
      (by unfold height; positivity)
  · intro Y _ e
    have he := hcnt.scale q (fun j => input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j)) e
    refine ⟨he.1,he.2.trans ?_⟩
    have hh := pow_le_pow_right₀ hQ' hl
    rw [budget,mul_pow] at hh
    exact hh

#print axioms height_length
#print axioms regular_levels
end PaperII.UVChart
end
