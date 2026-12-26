import DBandSum
import DNetUnion
import DChartCost

/-! II839–868. Each net charges its own number of additional frames.
The band count includes all remaining chart, sign and sampling choices
at that displacement pair. A coefficient volume estimate for any branch
uses only a cover of that branch, with the same received level and label. -/
noncomputable section
open Finset PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel
open PaperII.Quartic
namespace PaperII.DChart

variable {ι : Type} {H A M D C P E : ℝ}

theorem band_sum (S : Finset ι) (r : ι → Row) (X Y cost : ι → ℝ)
    (hH : 1 ≤ H) (hA : 1 ≤ A) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hU : ∀ i ∈ S, 0 < (r i).a → 1 ≤ X i)
    (hW : ∀ i ∈ S, 0 < (r i).b → 1 ≤ Y i)
    (hcap : ∀ i ∈ S, r i = .mixedR ∨ r i = .mixedSmall → Y i ≤ A*H)
    (hcost : ∀ i ∈ S, cost i ≤ D * (r i).weight H (X i) (Y i))
    (hcount : ∀ z : Row × ℕ × ℕ,
      ((S.filter fun i => bandKey (r i) (X i) (Y i) = z).card : ℝ) ≤ M) :
    (∑ i ∈ S, cost i) ≤ 54*A*M*D * (H^36)⁻¹ := by
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hah := one_le_mul_of_one_le_of_one_le hA hH
  have hlog : 2 + ((index (A*H) : ℝ)+1) ≤ 3 * (A*H) := by linarith [log_count hah]
  refine (band_log S r X Y cost hH hM hD hU hW hcap hcost hcount).trans ?_
  calc
    _ ≤ M * (D * (H^38)⁻¹) * (9 * (2 * (3 * (A*H)))) := by gcongr
    _ = 54*A*M*D * (H^37)⁻¹ := by field_simp; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < H^36)
        (pow_le_pow_right₀ hH (by decide : 36 ≤ 37))

def key (b : DNet) (u w : ℝ) :=
  bandKey b.row (b.row.band u w) (max 1 w)

structure BandData (S : Finset ι) (B : ι → DNet) (u w : ι → ℝ) (H C : ℝ) : Prop where
  regimes : ∀ i ∈ S, (B i).row.regime C H (u i) (w i)
  displacement : ∀ i ∈ S, (B i).row = .mixedR ∨ (B i).row = .mixedSmall → w i ≤ C*H
  nets : ∀ i ∈ S, ((B i).frame.N : ℝ) ≤ C*(H^3*(max 1 (u i))^3*(max 1 (w i))^3)
  minors : ∀ i ∈ S, (B i).row.gain H ((B i).row.band (u i) (w i)) (max 1 (w i)) ≤
    C*(B i).frame.Δ
  multiplicity : ∀ z : Row × ℕ × ℕ, ((S.filter fun i => key (B i) (u i) (w i) = z).card : ℝ) ≤ C

theorem price_sum (S : Finset ι) (B : ι → DNet) (u w : ι → ℝ)
    (hH : 1 ≤ H) (hC : 1 ≤ C) (hP : 0 < P) (hE : P^E ≤ C)
    (hb : BandData S B u w H C) :
    (∑ i ∈ S, (B i).price P E) ≤ 54*C^32 * H^(-(36:ℝ)) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  let r := fun i => (B i).row
  let X := fun i => (r i).band (u i) (w i)
  let Y := fun i => max 1 (w i)
  have hcost (i) (hi : i ∈ S) :
      (B i).price P E ≤ C^30 * (r i).weight H (X i) (Y i) :=
    (r i).frame_cost hC hH0 (hb.regimes i hi) (Real.rpow_nonneg hP.le _) hE
      (Nat.cast_nonneg _) (hb.nets i hi) (B i).frame.pos (hb.minors i hi)
  refine (band_sum S r X Y _ hH hC hC0.le (by positivity : 0 ≤ C^30)
    (fun i hi _ => (r i).band_one (hb.regimes i hi)) (fun _ _ _ => le_max_left _ _)
    (fun i hi hr => max_le (one_le_mul_of_one_le_of_one_le hC hH)
      (hb.displacement i hi hr)) hcost hb.multiplicity).trans_eq ?_
  rw [Real.rpow_neg hH0.le,show (36:ℝ) = (↑(36:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  ring

theorem price_power (e : ℕ) (hP : 2 ≤ P) :
    54 * (P^e)^32 ≤ P^(6+e*32) := by
  rw [pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (54:ℝ) ≤ 2^6).trans
    (pow_le_pow_left₀ (by norm_num) hP _)) (by positivity)

variable {r N : ℕ} {K L V J t β : ℝ} {F : ∀ z : Five 4, Family z K L r N V}

theorem d_volume {A : Universal F J} (e : ℕ)
    (hv : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → Volume A P E t β m) (hP : 2 ≤ P) (hE : P^E ≤ P^e)
    (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ) (S : Finset ι) (B : ι → DNet) (u w : ι → ℝ)
    {U : Set (CoefficientSpace 4)} (hU : U ⊆ Fixed A ℓ g (some n))
    (hcov : ∀ Z ∈ U, ∃ i ∈ S, (B i).frame.covers P K t β Z)
    (hb : BandData S B u w ((2:ℝ)^n) (P^e)) :
    coefficientMeasure 4 U ≤ ENNReal.ofReal (P^(6+e*32) * ((2:ℝ)^n)^(-(36:ℝ))) := by
  have hP0 : 0 < P := by linarith
  refine (d_union_of_volume hv hP0 ℓ g n S B hU hcov).trans (ENNReal.ofReal_le_ofReal ?_)
  have hh : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ P^e := one_le_pow₀ (by linarith)
  refine (price_sum S B u w hh hc hP0 hE hb).trans ?_
  exact mul_le_mul_of_nonneg_right (price_power e hP) (by positivity)

#print axioms band_sum
#print axioms price_sum
#print axioms price_power
#print axioms d_volume
end PaperII.DChart
