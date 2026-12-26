import PacketMasks

noncomputable section
open Finset
open scoped Classical
namespace PaperI.PlanarPacket

/-- Given the exact grouping and the aggregate tail estimate of S465,
the original product-cell windows recover the sum with arbitrary decay.
The coefficient-independent labels γ range over the fixed selected cells
for the shape of j, with empty cells allowed. -/
theorem rapid_reconstruction {J Γ H I : Type*} [Fintype J] [Fintype Γ] [Fintype I]
    {β M R X ρ K D : ℝ}
    (hR : 1 ≤ R) (hX : 1 ≤ X) (hβ : 0 < β)
    (hρ : 0 < ρ) (hD : 0 ≤ D) (hK : K = R^β)
    (hmesh : ρ⁻¹ ≤ D * Real.log (X*R)^2)
    (F : J → ℂ) (fine : I → J → ℂ) (E : ℂ)
    (L : J → ℝ) (T : J → H) (C : ℝ)
    (cell larger : J → Γ → Set H)
    (grouping : ∀ j, ∑ i, fine i j = F j)
    (total : E = ∑ j, F j)
    (inc : ∀ j γ, cell j γ ⊆ larger j γ)
    (partition : ∀ j, L j ≤ C*K → F j ≠ 0 → ∃! γ, T j ∈ cell j γ)
    (B : ℕ → ℝ) (hb : ∀ n, 0 ≤ B n)
    (tail : ∀ n : ℕ, (∑ j, if C*K < L j then ‖F j‖ else 0) ≤ B n * ((ρ*K)⁻¹)^n) :
    let piece := fun j γ => masked (T j ∈ cell j γ) (F j)
    ∃ e : ℂ,
      E = (∑ j, ∑ γ, masked (L j ≤ C*K ∧ T j ∈ larger j γ) (piece j γ)) + e ∧
      (∀ j γ, piece j γ = ∑ i, masked (T j ∈ cell j γ) (fine i j)) ∧
      (∀ n : ℕ, 2*M/β < n →
        ‖e‖ ≤ B n * (D*(X^(β/4)/(β/4))^2)^n * R^(-M)) := by
  obtain ⟨hf,_,he,herr⟩ := masked_reconstruction F fine E L T C K cell larger grouping total inc partition
  refine ⟨_,he,hf,?_⟩
  intro n hn
  have hexp : M ≤ β * n / 2 := by linarith [(div_lt_iff₀ hβ).mp hn]
  exact herr.trans ((tail n).trans
    (remove_mesh_loss n hR hX hβ hρ (hb n) hD hK hmesh hexp))

/-- S720, absorbing an arbitrary fixed natural mesh exponent. -/
theorem overlap_exponent {R X β K ζ D B A count : ℝ} (n : ℕ)
    (hR : 1 ≤ R) (hX : 1 ≤ X) (hβ : 0 < β)
    (hζ : 0 < ζ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hK : K = R^β) (hmesh : ζ⁻¹ ≤ D * Real.log (X*R)^2)
    (hcount : count ≤ B * (ζ⁻¹)^n * K^A) :
    let ε := β / ((2*n:ℕ) + (1:ℝ))
    count ≤ B * D^n * (X^ε/ε)^(2*n) * K^(A+1) := by
  let ε : ℝ := β / ((2*n:ℕ) + (1:ℝ))
  have hp : 0 < R := by linarith
  have hp' : 0 < K := by rw [hK]; positivity
  have hx : 0 < X := by linarith
  have he : 0 < ε := by unfold ε; positivity
  have hl : ε * ((2*n:ℕ):ℝ) ≤ β := by
    have t : ε * (((2*n:ℕ):ℝ) + 1) = β := div_mul_cancel₀ _ (by positivity)
    linarith
  have hlog : Real.log (X*R)^(2*n) ≤ (X^ε/ε)^(2*n) * K :=
    (log_power hR hX he (2*n)).trans (mul_le_mul_of_nonneg_left
      (by rw [hK]; exact Real.rpow_le_rpow_of_exponent_le hR hl) (by positivity))
  have hbound : (ζ⁻¹)^n ≤ D^n * ((X^ε/ε)^(2*n) * K) := by
    apply le_trans (pow_le_pow_left₀ (by positivity) hmesh n)
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  dsimp only
  refine hcount.trans (le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound hB) (by positivity)) ?_)
  rw [Real.rpow_add hp',Real.rpow_one]
  unfold ε
  exact le_of_eq (by ring)

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.rapid_reconstruction
#print axioms PaperI.PlanarPacket.overlap_exponent
