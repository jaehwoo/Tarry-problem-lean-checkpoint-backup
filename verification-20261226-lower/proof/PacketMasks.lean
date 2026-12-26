import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! S694–699, S711–718. Pointwise on the annulus, the mask uses
the original half-open cells. Only the containing windows are enlarged. -/
noncomputable section
open Finset
open scoped Classical
namespace PaperI.PlanarPacket

variable {J Γ H I : Type*} [Fintype J] [Fintype Γ] [Fintype I]

def masked (P : Prop) (w : ℂ) : ℂ := if P then w else 0

/-- Exact reconstruction after the linear truncation, at one frequency in
the annulus. H is the product space of the quadratic and cubic blocks.
Each γ labels a cell in that product. The family may depend on the shape
of the parent. No uniqueness or overlap assumption is made for the
enlarged cells. -/
theorem masked_reconstruction
    (F : J → ℂ) (fine : I → J → ℂ) (E : ℂ)
    (L : J → ℝ) (T : J → H) (C K : ℝ)
    (cell larger : J → Γ → Set H)
    (grouping : ∀ j, ∑ i, fine i j = F j)
    (total : E = ∑ j, F j)
    (inc : ∀ j γ, cell j γ ⊆ larger j γ)
    (partition : ∀ j, L j ≤ C*K → F j ≠ 0 → ∃! γ, T j ∈ cell j γ) :
    let piece := fun j γ => masked (T j ∈ cell j γ) (F j)
    let err := ∑ j, masked (C*K < L j) (F j)
    (∀ j γ, piece j γ = ∑ i, masked (T j ∈ cell j γ) (fine i j)) ∧
    (∀ j γ, ‖piece j γ‖ ≤ ‖F j‖) ∧
    (E = (∑ j, ∑ γ, masked (L j ≤ C*K ∧ T j ∈ larger j γ) (piece j γ)) + err) ∧
    ‖err‖ ≤ ∑ j, if C*K < L j then ‖F j‖ else 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro j γ
    by_cases h : T j ∈ cell j γ <;> simp [masked,h,grouping]
  · intro j γ
    by_cases h : T j ∈ cell j γ <;> simp [masked,h]
  · rw [total,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hL : L j ≤ C*K
    · by_cases hF : F j = 0
      · simp [masked,hF]
      obtain ⟨g,hg,huni⟩ := partition j hL hF
      rw [sum_eq_single g]
      · simp [masked,hg,inc j g hg,hL,not_lt_of_ge hL]
      · intro a _ hne
        have ha : T j ∉ cell j a := fun hm => hne (huni a hm)
        simp [masked,ha]
      · simp
    · simp [masked,hL,lt_of_not_ge hL]
  · refine le_trans (norm_sum_le _ _) ?_
    apply sum_le_sum
    intro j _
    by_cases h : C*K < L j <;> simp [masked,h]

theorem log_power {R X ε : ℝ} (hR : 1 ≤ R) (hX : 1 ≤ X) (hε : 0 < ε) (n : ℕ) :
    Real.log (X*R)^n ≤ (X^ε/ε)^n * R^(ε*(n:ℝ)) := by
  have hp : 0 < R := by linarith
  have hx : 0 < X := by linarith
  have h1 : 1 ≤ X*R := one_le_mul_of_one_le_of_one_le hX hR
  have hb := Real.log_le_rpow_div (mul_nonneg hx.le hp.le) hε
  rw [Real.mul_rpow hx.le hp.le,show X^ε*R^ε/ε = (X^ε/ε)*R^ε by ring] at hb
  rw [Real.rpow_mul_natCast hp.le,← mul_pow]
  exact pow_le_pow_left₀ (Real.log_nonneg h1) hb n

theorem remove_mesh_loss {β M R X ρ K B D : ℝ} (N : ℕ)
    (hR : 1 ≤ R) (hX : 1 ≤ X) (hβ : 0 < β)
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hK : K = R^β) (hmesh : ρ⁻¹ ≤ D * Real.log (X*R)^2)
    (hexp : M ≤ β * N / 2) :
    B * ((ρ*K)⁻¹)^N ≤ B * (D*(X^(β/4)/(β/4))^2)^N * R^(-M) := by
  have hp : 0 < R := by linarith
  have hp' : 0 < K := by rw [hK]; positivity
  let D' : ℝ := D*(X^(β/4)/(β/4))^2
  have hD' : 0 ≤ D' := mul_nonneg hD (sq_nonneg _)
  have hlog : ρ⁻¹ ≤ D' * R^(β/2) := by
    have ht := log_power hR hX (show 0 < β/4 by positivity) 2
    rw [show β/4*((2:ℕ):ℝ) = β/2 by norm_num;ring] at ht
    unfold D'
    rw [mul_assoc]
    exact hmesh.trans (mul_le_mul_of_nonneg_left ht hD)
  have hbase : (ρ*K)⁻¹ ≤ D' * R^(-(β/2)) := by
    calc
      (ρ*K)⁻¹ = ρ⁻¹ * K⁻¹ := by simp [mul_comm]
      _ ≤ (D' * R^(β/2)) * K⁻¹ := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = D' * R^(-(β/2)) := by
        rw [hK,← Real.rpow_neg hp.le,mul_assoc,← Real.rpow_add hp]
        rw [show β/2 + -β = -(β/2) by ring]
  calc
    B * ((ρ*K)⁻¹)^N ≤ B * (D' * R^(-(β/2)))^N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase N) hB
    _ = B * D'^N * R^(-(β/2)*(N:ℝ)) := by
      rw [mul_pow,← Real.rpow_mul_natCast hp.le, mul_assoc]
    _ ≤ B * D'^N * R^(-M) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) (by positivity)

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.masked_reconstruction
#print axioms PaperI.PlanarPacket.remove_mesh_loss
