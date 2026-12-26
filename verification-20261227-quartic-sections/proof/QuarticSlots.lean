import CurveCatalogue
import QuarticReceive

/-! II5160–5165. The allocation in the regular estimate is exactly
the allocation in the cutoff and the original-label coefficient event. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperII.LowDegrees PaperII.Anchors Finset
open scoped Classical
namespace PaperII.Quartic

variable {κ ρ : Type} {r N n l b t : ℕ} {K M W D P Λ d₁ d₂ : ℝ}
    {F : ∀ z : Five 4, Family z K M r N W}

def assigned (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (Y : CoefficientSpace 4) :=
  receiveBin A q (fun j => input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j))

theorem height_length (z : PaperI.GlobalChart.Piece F) :
    height (level z) = GlobalChart.length z := by
  unfold GlobalChart.length
  cases level z <;> simp [height]

theorem regular_ordinary [Fintype κ] {c : κ → PhysicalSpace}
    {B : κ → Matrix (Fin 3) (Fin 3) ℝ} {sel : CoefficientSpace 4 → κ → Prop}
    {U : Set (CoefficientSpace 4)}
    (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (hP : 2 ≤ P) (hΛ : 0 ≤ Λ) (hd : 0 < d₁) (hd' : d₁ ≤ 1) (hd₂ : 0 < d₂)
    (hcnt : BinCounts (ρ:=ρ) A P d₁ 24 n l) (hp : BinPacking q g univ Λ 24)
    (hn : n ≤ t) (hl : l ≤ t) (hb : b ≤ t)
    (hcut : ∀ Y i j, assigned A q ℓ g Y i j → GlobalChart.length i.2 ≤ P^b / d₂)
    (hcov : ∀ Y ∈ U, ∀ j, sel Y j → ∃ i, assigned A q ℓ g Y i j)
    (htail : Tails c B sel U (assigned A q ℓ g) (fun i => level i.2) (budget P d₁) t) :
    Ordinary c B sel U t (budget P d₁) Λ d₁ d₂ := by
  have hPQ := budget_ge hP hd hd'
  have hQ := hP.trans hPQ
  have hQ' : 1 ≤ budget P d₁ := by linarith
  have hpow {m : ℕ} (hm : m ≤ t) : P^m ≤ (budget P d₁)^t :=
    (pow_le_pow_left₀ (by linarith) hPQ _).trans (pow_le_pow_right₀ hQ' hm)
  apply received_ordinary hQ hd hd' htail hcov
  · intro Y _ j _ i hi
    constructor
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hQ' (by simp)).trans
        (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)))
    · rw [height_length,Real.rpow_natCast]
      exact (hcut Y i j hi).trans (div_le_div_of_nonneg_right (hpow hb) hd₂.le)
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
#print axioms regular_ordinary
end PaperII.Quartic
