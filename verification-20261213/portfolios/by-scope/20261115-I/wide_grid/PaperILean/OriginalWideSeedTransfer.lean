import PaperILean.OriginalWideSeedInterpolation
import PaperILean.OriginalWideSeedNormalization
import PaperILean.OriginalWideSeedParent

namespace PaperI.WideRibbon

open PaperI.CollarNet
noncomputable section

theorem normalized_widths_of_shift {ι : Type*} {N : ℕ} {A B H Q : ℝ} {e : ℝ → ℝ}
    (he : ContDiffAt ℝ N e 0) (he₀ : e 0 = 0) (hQ : 0 ≤ Q) (hje : JetLE N e 0 Q)
    (hH : 1 ≤ H) (hA : 0 ≤ A)
    (f : ι → Plane → ℝ) (hf : ∀ i, ContDiffAt ℝ N (f i) 0) (hjf : ∀ i, JetLE N (f i) 0 B)
    (parent : Plane → ℝ) (hp : ContDiffAt ℝ N parent 0)
    (hpPure : ∀ n ≤ N, |axisJet parent n (fun _ => true)| ≤ A * H)
    (hpMixed : ∀ n ≤ N, ∀ v : Fin n → Bool, (∃ i, v i = false) → |axisJet parent n v| ≤ A) :
    let σ := shear e
    let C := partitionBound N * ((2:ℝ)^N * A) * (Q+2)^N
    (∀ i, ContDiffAt ℝ N (f i ∘ σ) 0 ∧ JetLE N (f i ∘ σ) 0 (partitionBound N * B * (Q+2)^N)) ∧
    (∀ n ≤ N, ∀ v : Fin n → Bool, |axisJet (parent ∘ σ) n v| ≤ ((2:ℝ)^N*A+C)*H) ∧
    (∀ n ≤ N, ∀ v : Fin n → Bool, (∃ i, v i = false) → |axisJet (parent ∘ σ) n v| ≤ C) := by
  obtain ⟨hps,hrs,hpj,hrj⟩ := normalized_parent_split hp hA hpPure hpMixed
  let p : ℝ → ℝ := fun t => parent (0,t)
  let r : Plane → ℝ := fun x => parent x - p x.2
  have heq : (fun x : Plane => p x.2 + r x) = parent := by funext x; dsimp [r]; ring
  have hA' : A * H ≤ ((2:ℝ)^N * A) * H := by
    have hpow : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
    exact mul_le_mul_of_nonneg_right
      ((one_mul A).symm.trans_le (mul_le_mul_of_nonneg_right hpow hA)) (by linarith)
  have hparents := shear_parent_normalized_jet he he₀ hQ hje
    (p:=p) (r:=r) hps hrs hH (hpj.mono hA') hrj
  dsimp only at hparents ⊢
  rw [heq] at hparents
  exact ⟨fun i => shear_bounded_normalized_jet he he₀ hQ hje (hf i) (hjf i), hparents⟩

/-- One rounded seed works for the whole prepared bounded-scalar roster
(including the curvature scalar) and the actual centered parent function.
All functions are already written in their stated normalized units. -/
theorem common_rounded_seed_widths {ι : Type*} {k N : ℕ} {M c w H A B : ℝ}
    (hk : 1 ≤ k) (hc : 0 < c) (hw : 0 < w) (hH : 1 ≤ H) (hA : 0 ≤ A)
    (u : SeedOrder k → ℝ) (hu : ∀ j, |u j| * H ^ derivativeOrder j ≤ M * w * H ^ countOrder j)
    (f : ι → Plane → ℝ) (hf : ∀ i, ContDiffAt ℝ N (f i) 0) (hjf : ∀ i, JetLE N (f i) 0 B)
    (parent : Plane → ℝ) (hp : ContDiffAt ℝ N parent 0)
    (hpPure : ∀ n ≤ N, |axisJet parent n (fun _ => true)| ≤ A * H)
    (hpMixed : ∀ n ≤ N, ∀ v : Fin n → Bool, (∃ i, v i = false) → |axisJet parent n v| ≤ A) :
    ∃ a ∈ seedGrid k M c H, ∃ e : ℝ → ℝ,
      e 0 = 0 ∧ ContDiff ℝ N e ∧
      (∀ j, iteratedDeriv (derivativeOrder j) e 0 =
        (rounded c w H a j - u j) * H ^ derivativeOrder j / w) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        let σ := shear (fun s => t * e s)
        let C := partitionBound N * ((2:ℝ)^N * A) * (c+2)^N
        (∀ i, ContDiffAt ℝ N (f i ∘ σ) 0 ∧
          JetLE N (f i ∘ σ) 0 (partitionBound N * B * (c+2)^N)) ∧
        (∀ n ≤ N, ∀ v : Fin n → Bool, |axisJet (parent ∘ σ) n v| ≤ ((2:ℝ)^N * A + C) * H) ∧
        (∀ n ≤ N, ∀ v : Fin n → Bool, (∃ i, v i = false) → |axisJet (parent ∘ σ) n v| ≤ C) := by
  obtain ⟨a,ha,e,he,hes,hej,hje⟩ := seedGrid_interpolate (N:=N) hk hc hw hH u hu
  refine ⟨a,ha,e,he,hes,hej,?_⟩
  intro t ht ht'
  obtain ⟨hts,htj⟩ := hje t ht ht'
  have ht0 : t * e 0 = 0 := by simp [he]
  exact normalized_widths_of_shift hts ht0 hc.le htj hH hA f hf hjf parent hp hpPure hpMixed

end
end PaperI.WideRibbon
