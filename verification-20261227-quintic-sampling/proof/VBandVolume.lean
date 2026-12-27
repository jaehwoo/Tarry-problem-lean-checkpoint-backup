import VBandSum
import VNetUnion
import VChartCost

/-! II1130–1152. Each net charges its own number of additional frames.
The band count includes all remaining chart, sign and sampling choices
at that displacement pair. A coefficient volume estimate for any branch
uses only a cover of that branch, with the same received level and label. -/
noncomputable section
open Finset PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel
open PaperII.Quintic
namespace PaperII.VChart

variable {ι : Type} {H A M D C P E : ℝ}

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
    (∑ i ∈ S, (B i).price P E) ≤ 108*C^38 * H^(-(89:ℝ)) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  let r := fun i => (B i).row
  let X := fun i => (r i).band (u i) (w i)
  let Y := fun i => max 1 (w i)
  have hcost (i) (hi : i ∈ S) :
      (B i).price P E ≤ C^30 * (r i).weight H (X i) (Y i) :=
    (r i).frame_cost hC hH0 (hb.regimes i hi) (Real.rpow_nonneg hP.le _) hE
      (Nat.cast_nonneg _) (hb.nets i hi) (B i).frame.pos (hb.minors i hi)
  have hterm (i) (hi : i ∈ S) (ht : r i = .terminalQ) : H ≤ C*Y i := by
    have h : (r i).regime C H (u i) (w i) := hb.regimes i hi
    rw [ht] at h
    exact h
  refine (band_sum S r X Y _ hC hH hC0.le (by positivity : 0 ≤ C^30)
    (fun i hi => (r i).band_one (hb.regimes i hi)) (fun _ _ => le_max_left _ _)
    (fun i hi hr => max_le (one_le_mul_of_one_le_of_one_le hC hH)
      (hb.displacement i hi hr)) hterm hcost hb.multiplicity).trans_eq ?_
  rw [Real.rpow_neg hH0.le,show (89:ℝ) = (↑(89:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  ring

theorem price_power (e : ℕ) (hP : 2 ≤ P) :
    108 * (P^e)^38 ≤ P^(7+e*38) := by
  rw [pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (108:ℝ) ≤ 2^7).trans
    (pow_le_pow_left₀ (by norm_num) hP _)) (by positivity)

variable {r N : ℕ} {K L V J t β : ℝ} {F : ∀ z : Five 5, Family z K L r N V}

theorem d_volume {A : Universal F J} (e : ℕ)
    (hv : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → Volume A P E t β m) (hP : 2 ≤ P) (hE : P^E ≤ P^e)
    (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ) (S : Finset ι) (B : ι → DNet) (u w : ι → ℝ)
    {U : Set (CoefficientSpace 5)} (hU : U ⊆ Fixed A ℓ g (some n))
    (hcov : ∀ Z ∈ U, ∃ i ∈ S, (B i).frame.covers P K t β Z)
    (hb : BandData S B u w ((2:ℝ)^n) (P^e)) :
    coefficientMeasure 5 U ≤ ENNReal.ofReal (P^(7+e*38) * ((2:ℝ)^n)^(-(89:ℝ))) := by
  have hP0 : 0 < P := by linarith
  refine (d_union_of_volume hv hP0 ℓ g n S B hU hcov).trans (ENNReal.ofReal_le_ofReal ?_)
  have hh : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ P^e := one_le_pow₀ (by linarith)
  refine (price_sum S B u w hh hc hP0 hE hb).trans ?_
  exact mul_le_mul_of_nonneg_right (price_power e hP) (by positivity)

#print axioms price_sum
#print axioms price_power
#print axioms d_volume
end PaperII.VChart

