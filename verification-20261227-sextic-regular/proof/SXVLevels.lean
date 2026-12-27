import SXVReceive

/-! II1285–1301 and II1407. The allocation in the regular estimate is exactly
the allocation in the original-label coefficient event. No upper cutoff is needed. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperII.LowDegrees PaperII.Anchors Finset
open PaperII.Quartic (height budget budget_ge)
open scoped Classical
namespace PaperII.SVChart

variable {κ ρ : Type} {r N n l t : ℕ} {K M W D P Λ d₁ : ℝ}
    {F : ∀ z : Five 6, Family z K M r N W}

def assigned (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (Y : CoefficientSpace 6) :=
  receiveBin A q (fun j => input (FollowLabel.diagonalState (ℓ (q j)) Y) (g j))

theorem height_length (z : PaperI.GlobalChart.Piece F) :
    height (level z) = GlobalChart.length z := by
  unfold GlobalChart.length
  cases level z <;> simp [height]

theorem regular_levels [Fintype κ] {c : κ → PhysicalSpace}
    {B : κ → Matrix (Fin 3) (Fin 3) ℝ} {sel : CoefficientSpace 6 → κ → Prop}
    {U : Set (CoefficientSpace 6)}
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
end PaperII.SVChart
