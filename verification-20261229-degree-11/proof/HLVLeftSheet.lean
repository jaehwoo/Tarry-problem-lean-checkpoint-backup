import DBandDisplacement
import HLVNetApplication
import SharpNetD
import HLVChartData
import HLVChartCost
import HLVNormalize
import HLVFrameCore
import PaperILean.GeneralAffineCharacter

section
/-! II1592–1632. The large-w rows all have negative powers of w,
including the u < 1 range whose first band labels the product uw. -/
noncomputable section
open Finset
namespace PaperII.LVChart

abbrev index := DChart.index
abbrev geo := DChart.geo
export DChart (index_bounds geo_sum geo_power geo_nonneg)

/-- Same interface for all physical cutoffs. The argument k is unnecessary
for the degree-11 sum, since a forward geometric bound suffices. -/
def tail (_k j : ℕ) := geo j

theorem geo_le_tail (k j : ℕ) : geo j ≤ tail k j := le_rfl

theorem tail_nonneg (k j : ℕ) : 0 ≤ tail k j := geo_nonneg _

theorem tail_sum (I : Finset ℕ) (k : ℕ) : ∑ j ∈ I, tail k j ≤ 6 := by
  exact (geo_sum I).trans (by norm_num)

#print axioms geo_le_tail
#print axioms tail_nonneg
#print axioms tail_sum
end PaperII.LVChart
end
end

section
/-! I1522 and II1592–1632. The levels q and the displacement widths
are fixed before varying J. The original coefficients see the clamped
widths, including the full b-width H on the small-u branch. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet PaperII.LVChart
namespace PaperII.ElevenD

structure DSheet where
  row : Row
  u : ℝ
  w : ℝ
  Δ : ℝ
  pos : 0 < Δ
  q : Fin (row.cert.m - 1) → ℝ

namespace DSheet

def box (s : DSheet) (H : ℝ) : Gp := DBox H (max 1 s.u) (max 1 s.w)

def visible (s : DSheet) (B H P K t β : ℝ) (J : CoefficientSpace 11) : Prop :=
  ∃ h : Tuple (s.row.cert.m - 1),
    Window K J h ∧ ‖h 0‖ ≤ P^t ∧
    (∀ i : Fin (s.row.cert.m - 1), Fits B (s.box H) (h i.succ) ∧ h i.succ 3 = s.q i) ∧
    OriginalNets.Alternative 11 P s.Δ β h

theorem small_widths (s : DSheet) (H : ℝ) (h : s.u ≤ 1) :
    s.box H 0 = 1 ∧ s.box H 1 = H ∧ s.box H 2 = H * max 1 s.w := by
  simp [box,DBox,max_eq_left h]

theorem slices {B H : ℝ} (hB : 1 ≤ B) (hH : 1 ≤ H) (s : DSheet) :
    ∃ (N : ℕ) (net : Fin (s.row.cert.m - 1) → Finset Gp),
      (N:ℝ) ≤ (128*B)^6 * (H^3 * (max 1 s.u)^3 * (max 1 s.w)^3) ∧
      (∀ i, (net i).card ≤ N) ∧
      (∀ i, ∀ g ∈ net i, g 3 = s.q i) ∧
      ∀ i x, Fits B (s.box H) x → x 3 = s.q i → Near (net i) x := by
  have h := fun i => d_net hB hH (le_max_left 1 s.u) (le_max_left 1 s.w) (s.q i)
  unfold Slice at h
  choose net hn using h
  refine ⟨⌊(128*B)^6 * (H^3 * (max 1 s.u)^3 * (max 1 s.w)^3)⌋₊,net,
    Nat.floor_le (by positivity),fun i => Nat.le_floor (hn i).1,fun i => (hn i).2.1,?_⟩
  exact fun i => (hn i).2.2.1

theorem realize {B H P t : ℝ} (hB : 1 ≤ B) (hH : 1 ≤ H) (ht : 1 ≤ P^t) (s : DSheet) :
    ∃ C : DNet, C.row = s.row ∧ C.frame.Δ = s.Δ ∧
      (C.frame.N:ℝ) ≤ (128*B)^6 * (H^3 * (max 1 s.u)^3 * (max 1 s.w)^3) ∧
      ∀ K β J, s.visible B H P K t β J → C.frame.covers P K t β J := by
  obtain ⟨N,net,hN,hcard,_,hnear⟩ := slices hB hH s
  refine ⟨⟨s.row,⟨s.Δ,s.pos,N,net,hcard⟩⟩,rfl,rfl,hN,?_⟩
  rintro K β J ⟨h,hwin,hinit,hbox,hcert⟩
  refine ⟨h,hwin,⟨hinit,?_⟩,hcert⟩
  intro i
  obtain ⟨g,hg,u,hu,hu'⟩ := hnear i _ (hbox i).1 (hbox i).2
  exact ⟨g,hg,u,hu,hu'.trans ht⟩

#print axioms small_widths
#print axioms slices
#print axioms realize
end DSheet
end PaperII.ElevenD
end

/-! II1592–1632. Sum over the actual displacement bands. In mixedSmall, the
first displacement is the product u w. In mixedR, u is unused. -/
noncomputable section
open Finset
namespace PaperII.LVChart

def first (r : Row) (U : ℝ) : ℕ :=
  if 0 < r.a then index U else 0

def second (r : Row) (W : ℝ) : ℕ :=
  if 0 < r.b ∨ r = .mixedR ∨ r = .mixedSmall then index W else 0

def bandKey (r : Row) (U W : ℝ) := (r,first r U,second r W)

theorem mixed_bands (u w : ℝ) :
    bandKey .mixedR u w = (.mixedR,0,index w) ∧
    bandKey .mixedSmall (u*w) w = (.mixedSmall,index (u*w),index w) ∧
    bandKey .mixedQ u w = (.mixedQ,index u,index w) := by
  simp [bandKey,first,second,Row.a,Row.b]

variable {U W H A : ℝ}

private theorem first_le (r : Row) (hu : 0 < r.a → 1 ≤ U) :
    (U^r.a)⁻¹ ≤ geo (first r U) := by
  by_cases h : 0 < r.a
  · rw [first,if_pos h]
    exact geo_power h (hu h)
  · simp [first,Nat.eq_zero_of_not_pos h,geo,DChart.geo]

private theorem outer_le (r : Row) (hh : 1 ≤ H) (ha : 1 ≤ A) (hw : 1 ≤ W)
    (_hcap : r = .mixedR ∨ r = .mixedSmall → W ≤ A*H)
    (htm : r = .terminalQ → H ≤ A*W) :
    W^r.extra / (H^r.n * W^r.b) ≤ A^150 * (H^1139)⁻¹ * tail (index (A*H)) (second r W) := by
  have hH : 0 < H := zero_lt_one.trans_le hh
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hW : 0 < W := zero_lt_one.trans_le hw
  by_cases ht : r = .terminalQ
  · subst r
    have hs := pow_le_pow_left₀ hH.le (htm rfl) 150
    have hg := (geo_power (show 0 < 793 by decide) hw).trans (geo_le_tail (index (A*H)) _)
    simp only [Row.extra,Row.n,Row.b,second,if_pos (show 0 < (943:ℕ) ∨
      Row.terminalQ = .mixedR ∨ Row.terminalQ = .mixedSmall from Or.inl (by decide)),pow_zero]
    calc
      _ = H^150 * (H^1139)⁻¹ * (W^943)⁻¹ := by field_simp; ring
      _ ≤ (A*W)^150 * (H^1139)⁻¹ * (W^943)⁻¹ := by gcongr
      _ = A^150 * (H^1139)⁻¹ * (W^793)⁻¹ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  have h0 : r.extra = 0 := rfl
  have hl : (H^r.n)⁻¹ ≤ A^150 * (H^1139)⁻¹ := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha))
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < H^1139)
      (pow_le_pow_right₀ hh (r.decay ht))
  have hu : (W^r.b)⁻¹ ≤ geo (second r W) := by
    by_cases h : 0 < r.b
    · rw [second,if_pos (Or.inl h)]
      exact geo_power h hw
    · have hn : r ≠ .mixedR := by rintro rfl; exact h (by decide)
      have hm : r ≠ .mixedSmall := by rintro rfl; exact h (by decide)
      simp [second,h,hn,hm,Nat.eq_zero_of_not_pos h,geo,DChart.geo]
  rw [h0,pow_zero,one_div,mul_inv]
  exact mul_le_mul hl (hu.trans (geo_le_tail _ _)) (by positivity) (by positivity)

theorem weight_le (r : Row) (hh : 1 ≤ H) (ha : 1 ≤ A) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (hcap : r = .mixedR ∨ r = .mixedSmall → W ≤ A*H)
    (htm : r = .terminalQ → H ≤ A*W) :
    r.weight H U W ≤ (A^150 * (H^1139)⁻¹) * geo (first r U) * tail (index (A*H)) (second r W) := by
  have hH : 0 < H := zero_lt_one.trans_le hh
  have hU : 0 < U := zero_lt_one.trans_le hu
  have hW : 0 < W := zero_lt_one.trans_le hw
  calc
    _ = (U^r.a)⁻¹ * (W^r.extra / (H^r.n * W^r.b)) := by
      simp only [Row.weight,div_eq_mul_inv,mul_inv]; ring
    _ ≤ geo (first r U) * (A^150 * (H^1139)⁻¹ * tail (index (A*H)) (second r W)) :=
      mul_le_mul (first_le r (fun _ => hu)) (outer_le r hh ha hw hcap htm)
        (by positivity) (geo_nonneg _)
    _ = _ := by ring

private theorem rows : (univ : Finset Row).card = 9 := by decide

private theorem rectangle (I J : Finset ℕ) (k : ℕ) :
    ∑ z ∈ (univ : Finset Row) ×ˢ (I ×ˢ J), geo z.2.1 * tail k z.2.2 ≤
      9 * (2 * 6) := by
  rw [sum_product]
  change ∑ _z : Row, ∑ y ∈ I ×ˢ J, geo y.1 * tail k y.2 ≤ _
  rw [sum_const,nsmul_eq_mul,rows,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_product]
  change ∑ i ∈ I, ∑ j ∈ J, geo i * tail k j ≤ _
  simp_rw [← mul_sum]
  rw [← sum_mul]
  exact mul_le_mul (geo_sum I) (tail_sum J k)
    (sum_nonneg fun _ _ => tail_nonneg _ _) (by norm_num)

variable {ι : Type} (S : Finset ι) (r : ι → Row) (X Y cost : ι → ℝ) {M D : ℝ}

theorem band_sum (ha : 1 ≤ A) (hH : 1 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hU : ∀ i ∈ S, 1 ≤ X i)
    (hW : ∀ i ∈ S, 1 ≤ Y i)
    (hcap : ∀ i ∈ S, r i = .mixedR ∨ r i = .mixedSmall → Y i ≤ A*H)
    (htm : ∀ i ∈ S, r i = .terminalQ → H ≤ A*Y i)
    (hcost : ∀ i ∈ S, cost i ≤ D * (r i).weight H (X i) (Y i))
    (hcount : ∀ z : Row × ℕ × ℕ, ((S.filter fun i => bandKey (r i) (X i) (Y i) = z).card : ℝ) ≤ M) :
    (∑ i ∈ S, cost i) ≤ M * (D * (A^150 * (H^1139)⁻¹)) * (9 * (2 * 6)) := by
  have hA' : 0 < A := zero_lt_one.trans_le ha
  have hH' : 0 < H := zero_lt_one.trans_le hH
  let T := fun i => bandKey (r i) (X i) (Y i)
  let I := S.image fun i => first (r i) (X i)
  let J := S.image fun i => second (r i) (Y i)
  let B := (univ : Finset Row) ×ˢ (I ×ˢ J)
  let f := fun z : Row × ℕ × ℕ => geo z.2.1 * tail (index (A*H)) z.2.2
  have hf (z) : 0 ≤ f z := mul_nonneg (geo_nonneg _) (tail_nonneg _ _)
  have hm (i) (hi : i ∈ S) : T i ∈ B := mem_product.mpr ⟨mem_univ _,
    mem_product.mpr ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩⟩
  rw [← sum_fiberwise_of_maps_to hm cost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rectangle I J (index (A*H))) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  let L := S.filter (fun i => T i = z)
  let C := D * (A^150 * (H^1139)⁻¹)
  change ∑ i ∈ L, cost i ≤ M * C * f z
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ _i ∈ L, C * f z := by
      refine sum_le_sum ?_
      intro i hi
      have his : i ∈ S := (mem_filter.mp hi).1
      have hiz : T i = z := (mem_filter.mp hi).2
      rw [← hiz]
      refine (hcost i his).trans ?_
      have h := weight_le (r i) hH ha (hU i his) (hW i his) (hcap i his) (htm i his)
      refine (mul_le_mul_of_nonneg_left h hD).trans_eq ?_
      change D * ((A^150 * (H^1139)⁻¹) * geo (first (r i) (X i)) * tail (index (A*H)) (second (r i) (Y i))) =
        D * (A^150 * (H^1139)⁻¹) * (geo (first (r i) (X i)) * tail (index (A*H)) (second (r i) (Y i)))
      simp only [mul_assoc]
    _ = (L.card:ℝ) * (C * f z) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ M * (C * f z) := mul_le_mul_of_nonneg_right (hcount z) (mul_nonneg hc (hf z))
    _ = _ := (mul_assoc _ _ _).symm

#print axioms mixed_bands
#print axioms weight_le
#print axioms band_sum
#print axioms rectangle
#print axioms rows
#print axioms outer_le
#print axioms first_le
end PaperII.LVChart
end

/-! II1592–1632. Each net charges its own number of additional frames.
The band count includes all remaining chart, sign and sampling choices
at that displacement pair. A coefficient volume estimate for any branch
uses only a cover of that branch, with the same received level and label. -/
noncomputable section
open Finset PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel
open PaperII.ElevenD
namespace PaperII.LVChart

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
    (∑ i ∈ S, (B i).price P E) ≤ 108*C^181 * H^(-(1139:ℝ)) := by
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
  rw [Real.rpow_neg hH0.le,show (1139:ℝ) = (↑(1139:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  ring

theorem price_power (e : ℕ) (hP : 2 ≤ P) :
    108 * (P^e)^181 ≤ P^(7+e*181) := by
  rw [pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (108:ℝ) ≤ 2^7).trans
    (pow_le_pow_left₀ (by norm_num) hP _)) (by positivity)

variable {r N : ℕ} {K L V J t β : ℝ} {F : ∀ z : Five 11, Family z K L r N V}

theorem d_volume {A : Universal F J} (e : ℕ)
    (hv : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → Volume A P E t β m) (hP : 2 ≤ P) (hE : P^E ≤ P^e)
    (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ) (S : Finset ι) (B : ι → DNet) (u w : ι → ℝ)
    {U : Set (CoefficientSpace 11)} (hU : U ⊆ Fixed A ℓ g (some n))
    (hcov : ∀ Z ∈ U, ∃ i ∈ S, (B i).frame.covers P K t β Z)
    (hb : BandData S B u w ((2:ℝ)^n) (P^e)) :
    coefficientMeasure 11 U ≤ ENNReal.ofReal (P^(7+e*181) * ((2:ℝ)^n)^(-(1139:ℝ))) := by
  have hP0 : 0 < P := by linarith
  refine (d_union_of_volume hv hP0 ℓ g n S B hU hcov).trans (ENNReal.ofReal_le_ofReal ?_)
  have hh : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ P^e := one_le_pow₀ (by linarith)
  refine (price_sum S B u w hh hc hP0 hE hb).trans ?_
  exact mul_le_mul_of_nonneg_right (price_power e hP) (by positivity)

#print axioms price_sum
#print axioms price_power
#print axioms d_volume
end PaperII.LVChart
end

/-! II1592–1632. A finite tag identifies any remaining choice within
the same displacement cell. Raw rates outside the active coordinates
do not occur in the code. -/
noncomputable section
open Finset PaperII.ElevenD
namespace PaperII.LVChart
variable {ι : Type} {C : ℝ}

/-- At a fixed row and displacement pair, only the finite choice of
sampling tags is charged. This also covers an empty set of sheets. -/
theorem tag_multiplicity {m : ℕ} (S : Finset ι) (k : ι → Row × ℕ × ℕ)
    (tag : ι → Fin m) (hm : (m:ℝ) ≤ C)
    (hu : ∀ i ∈ S, ∀ j ∈ S, k i = k j → tag i = tag j → i = j) :
    ∀ z : Row × ℕ × ℕ, ((S.filter fun i => k i = z).card : ℝ) ≤ C := by
  intro z
  let I := S.filter (fun i => k i = z)
  have hin : Set.InjOn tag (↑I) := by
    intro i hi j hj he
    have hi' : i ∈ S ∧ k i = z := mem_filter.mp hi
    have hj' : j ∈ S ∧ k j = z := mem_filter.mp hj
    exact hu i hi'.1 j hj'.1 (hi'.2.trans hj'.2.symm) he
  have h : I.card ≤ m := by
    rw [← card_image_of_injOn hin]
    simpa only [Fintype.card_fin] using card_le_univ (I.image tag)
  exact (Nat.cast_le.mpr h).trans hm

#print axioms tag_multiplicity

theorem sheet_multiplicity {n m e : ℕ} {Q : ℝ}
    (s : Fin n → DSheet) (tag : Fin n → Fin m) (hm : (m:ℝ) ≤ Q^e)
    (hu : ∀ i j,
      bandKey (s i).row ((s i).row.band (s i).u (s i).w) (max 1 (s i).w) =
      bandKey (s j).row ((s j).row.band (s j).u (s j).w) (max 1 (s j).w) →
      tag i = tag j → i = j) :
    ∀ z : Row × ℕ × ℕ, ((univ.filter fun i =>
      bandKey (s i).row ((s i).row.band (s i).u (s i).w) (max 1 (s i).w) = z).card : ℝ) ≤ Q^e :=
  tag_multiplicity univ
    (fun i => bandKey (s i).row ((s i).row.band (s i).u (s i).w) (max 1 (s i).w))
    tag hm (fun i _ j _ => hu i j)

#print axioms sheet_multiplicity
end PaperII.LVChart
end

/-! II1592–1632. Realize all fixed-d nets at a level before
taking a union. The only inputs on a long level are sampling witnesses,
regime bounds, multiplicity and the size of the minors. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel
open PaperII.ElevenD
namespace PaperII.LVChart

variable {ι : Type} {H C P B E t β K : ℝ}

def sheetKey (s : DSheet) := bandKey s.row (s.row.band s.u s.w) (max 1 s.w)

structure SheetData (S : Finset ι) (s : ι → DSheet) (H C : ℝ) : Prop where
  regimes : ∀ i ∈ S, (s i).row.regime C H (s i).u (s i).w
  displacement : ∀ i ∈ S, (s i).row = .mixedR ∨ (s i).row = .mixedSmall → (s i).w ≤ C*H
  minors : ∀ i ∈ S, (s i).row.gain H ((s i).row.band (s i).u (s i).w) (max 1 (s i).w) ≤
    C*(s i).Δ
  multiplicity : ∀ z : Row × ℕ × ℕ, ((S.filter fun i => sheetKey (s i) = z).card : ℝ) ≤ C

theorem realize_bands (S : Finset ι) (s : ι → DSheet)
    (hB : 1 ≤ B) (hcap : (128*B)^6 ≤ C) (hH : 1 ≤ H) (ht : 1 ≤ P^t)
    (h : SheetData S s H C) :
    ∃ D : ι → DNet, BandData S D (fun i => (s i).u) (fun i => (s i).w) H C ∧
      ∀ i K β J, (s i).visible B H P K t β J → (D i).frame.covers P K t β J := by
  choose D hr hd hn hw using fun i => DSheet.realize hB hH ht (s i)
  refine ⟨D,⟨?_,?_,?_,?_,?_⟩,hw⟩
  · intro i hi
    rw [hr i]
    exact h.regimes i hi
  · intro i hi
    rw [hr i]
    exact h.displacement i hi
  · intro i _
    exact (hn i).trans (mul_le_mul_of_nonneg_right hcap (by positivity))
  · intro i hi
    rw [hd i,hr i]
    exact h.minors i hi
  · intro z
    have he (i) : key (D i) (s i).u (s i).w = sheetKey (s i) := by
      rw [key,hr i,sheetKey]
    simpa only [he] using h.multiplicity z

variable {r N : ℕ} {L V J : ℝ} {F : ∀ z : Five 11, Family z K L r N V}

theorem sheet_volume {A : Universal F J} {Q : ℝ} (e : ℕ)
    (hv : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → Volume A P E t β m) (hP : 2 ≤ P) (hQ : P ≤ Q) (hE : P^E ≤ Q^e)
    (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ) (S : Finset ι) (s : ι → DSheet)
    {U : Set (CoefficientSpace 11)} (hU : U ⊆ Fixed A ℓ g (some n))
    (hB : 1 ≤ B) (hcap : (128*B)^6 ≤ Q^e) (ht : 1 ≤ P^t)
    (hcov : ∀ Z ∈ U, ∃ i ∈ S, (s i).visible B ((2:ℝ)^n) P K t β Z)
    (hb : SheetData S s ((2:ℝ)^n) (Q^e)) :
    coefficientMeasure 11 U ≤ ENNReal.ofReal (Q^(7+e*181) * ((2:ℝ)^n)^(-(1139:ℝ))) := by
  have hh : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ Q^e := one_le_pow₀ (by linarith)
  have hp : 0 < P := by linarith
  obtain ⟨D,hD,hw⟩ := realize_bands S s hB hcap hh ht hb
  refine (d_union_of_volume hv hp ℓ g n S D hU ?_).trans (ENNReal.ofReal_le_ofReal
    ((price_sum S D _ _ hh hc hp hE hD).trans
      (mul_le_mul_of_nonneg_right (price_power e (hP.trans hQ)) (by positivity))))
  intro Z hZ
  obtain ⟨i,hi,hvis⟩ := hcov Z hZ
  exact ⟨i,hi,hw i _ _ _ hvis⟩

def LongSheet (f b e : ℕ) (t β P Q H : ℝ) (U : Set (CoefficientSpace 11)) : Prop :=
  ∃ (w : ℕ) (s : Fin w → DSheet),
    (∀ Z ∈ U, ∃ i, (s i).visible (P^b) H P (P^f) t β Z) ∧
    SheetData Finset.univ s H (Q^e)

/-- The constants are chosen before the physical and coefficient variables.
The event can be restricted to the d-chart inside a common assignment. -/
theorem uniform_tail (f a b d₀ : ℕ) (t β : ℝ) (ht : 0 ≤ t) :
    ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
    ∀ {r N : ℕ} {L V : ℝ} {F : ∀ z : Five 11, Family z (P^f) L r N V}
      (A : Universal F (P^a)) (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ)
      (U : Set (CoefficientSpace 11)), U ⊆ Fixed A ℓ g (some n) →
      (P^d₀ < (2:ℝ)^n → LongSheet f b e t β P Q ((2:ℝ)^n) U) →
      coefficientMeasure 11 U ≤ ENNReal.ofReal (Q^(7+e*181) * ((2:ℝ)^n)^(-(1139:ℝ))) := by
  obtain ⟨E,_,hv⟩ := volume_common f t β
  refine ⟨⌈E⌉₊ + (7+b)*6 + (a+1)*dimension 11 + d₀*1139,?_⟩
  intro e he P Q hP hQ r' N' L' V' F' A ℓ g n U hU hl
  have hp : 1 ≤ P := by linarith
  have hq : 1 ≤ Q := hp.trans hQ
  have hn : 0 ≤ P := zero_le_one.trans hp
  have hPQ (k : ℕ) (hk : k ≤ e) : P^k ≤ Q^e :=
    (pow_le_pow_right₀ hp hk).trans (pow_le_pow_left₀ hn hQ e)
  rcases le_or_gt ((2:ℝ)^n) (P^d₀) with h|h
  · refine (MeasureTheory.measure_mono hU).trans ((fixed A ℓ g (some n)).2.2.trans
      ((SharpUnion.bounded hP A g _).trans ?_))
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg (by positivity),show (1139:ℝ) = ((1139:ℕ):ℝ) by norm_num,
        Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine le_trans ?_ ((hPQ ((a+1)*dimension 11 + d₀*1139) (by omega)).trans
      (pow_le_pow_right₀ hq (by omega)))
    rw [pow_add,pow_mul P d₀]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)
  · have hE : P^E ≤ Q^e := by
      refine le_trans ?_ (hPQ ⌈E⌉₊ (by omega))
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hp (Nat.le_ceil E)
    have hcap : (128 * P^b)^6 ≤ Q^e := by
      refine le_trans ?_ (hPQ ((7+b)*6) (by omega))
      rw [pow_mul,pow_add]
      have h128 : (128:ℝ) ≤ P^7 :=
        (by norm_num : (128:ℝ) ≤ 2^7).trans (pow_le_pow_left₀ (by norm_num) hP _)
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h128 (by positivity)) _
    obtain ⟨w,s,hcov,hdata⟩ := hl h
    refine sheet_volume e (hv P hP A) hP hQ hE ℓ g n Finset.univ s hU
      (one_le_pow₀ hp) hcap (Real.one_le_rpow hp ht) ?_ hdata
    intro Z hZ
    obtain ⟨i,hi⟩ := hcov Z hZ
    exact ⟨i,Finset.mem_univ _,hi⟩

#print axioms realize_bands
#print axioms sheet_volume
#print axioms uniform_tail
end PaperII.LVChart
end
end

section
/-! At a long level only the geometric realization of the samples is
needed. Neither a volume estimate nor a minor lower bound is a hypothesis. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet PaperII.ElevenD
namespace PaperII.LVChart

structure Choice where
  row : Row
  u : ℝ
  w : ℝ
  q : Fin (row.cert.m - 1) → ℝ

def Choice.V (d : Choice) := d.row.band d.u d.w
def Choice.W (d : Choice) := max 1 d.w
def Choice.key (d : Choice) := bandKey d.row d.V d.W

def Gram {r : ℕ} (P β : ℝ) (h g : Tuple r) : Prop :=
  ∀ F : CoefficientSpace 11,
    P ^ (-β) * coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 11 (r+1) g F)^2 ≤
      coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 11 (r+1) h F)^2 ∧
    coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 11 (r+1) h F)^2 ≤
      P^β * coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 11 (r+1) g F)^2

def Sampled (d : Choice) (K f b : ℕ) (A t β P H : ℝ) (Z : CoefficientSpace 11) : Prop :=
  ∃ (h : Tuple (d.row.cert.m - 1)) (p : Fin d.row.cert.m → Gp),
    Window (P^f) Z h ∧ ‖h 0‖ ≤ P^t ∧
    (∀ i, Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ) ∧ h i.succ 3 = d.q i) ∧
    Normal d.row K P A H d.V d.W p ∧
    (h = asTuple d.row.cert p ∨ Gram P β h (asTuple d.row.cert p))

def SamplingCover (K f b e : ℕ) (A t β P Q H : ℝ) (U : Set (CoefficientSpace 11)) : Prop :=
  ∃ (n m : ℕ) (d : Fin n → Choice) (tag : Fin n → Fin m),
    (m:ℝ) ≤ Q^e ∧
    (∀ i j, (d i).key = (d j).key → tag i = tag j → i = j) ∧
    (∀ i, (d i).row.regime (Q^e) H (d i).u (d i).w) ∧
    (∀ i, (d i).row = .mixedR ∨ (d i).row = .mixedSmall → (d i).w ≤ Q^e*H) ∧
    ∀ Z ∈ U, ∃ i, Sampled (d i) K f b A t β P H Z

theorem sampling_to_sheets {K f b e : ℕ} {A t β P Q H : ℝ} {U : Set (CoefficientSpace 11)}
    (st : Stable K) (hP : 2 ≤ P) (hQ : P ≤ Q) (hA : 0 ≤ A)
    (he : 3003*A + K ≤ (e:ℝ)) (hH : 0 < H)
    (hc : SamplingCover K f b e A t β P Q H U) :
    LongSheet f b e t β P Q H U := by
  obtain ⟨n,m,d,tag,hm,hu,hr,hw,hcov⟩ := hc
  have hq : 0 < Q := by linarith
  have hv (i) : 0 < (d i).V := zero_lt_one.trans_le ((d i).row.band_one (hr i))
  have hw' (i) : 0 < (d i).W := zero_lt_one.trans_le (le_max_left _ _)
  let s : Fin n → DSheet := fun i =>
    ⟨(d i).row,(d i).u,(d i).w,(d i).row.gain H (d i).V (d i).W / Q^e,
      div_pos (gain_pos _ hH (hv i) (hw' i)) (by positivity),(d i).q⟩
  refine ⟨n,s,?_,fun i _ => hr i,fun i _ => hw i,?_,sheet_multiplicity s tag hm hu⟩
  · intro Z hZ
    obtain ⟨i,h,p,hwin,h0,hfit,hp,heq⟩ := hcov Z hZ
    refine ⟨i,h,hwin,h0,hfit,?_⟩
    have hmin := normal_minor st _ hP hQ hA he hH (hv i) (hw' i) hp
    change OriginalNets.Alternative 11 P _ β h
    rcases heq with rfl|hg
    · exact Or.inl hmin
    · exact Or.inr ⟨_,hmin,hg⟩
  · intro i _
    change (d i).row.gain H (d i).V (d i).W ≤ Q^e *
      ((d i).row.gain H (d i).V (d i).W / Q^e)
    rw [mul_div_cancel₀ _ (by positivity : Q^e ≠ 0)]

#print axioms sampling_to_sheets
end PaperII.LVChart
end

/-! II1592–1632. The identity block belongs to the original coefficient
window. The minor is taken on a separate tuple, whose initial block may
be polynomially large. No estimate on a minor is assumed here. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.LVChart

theorem gram_at_identity (a : ℕ) :
    ∃ n : ℕ, ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ {r : ℕ} (h p : Tuple r), h 0 = 0 → ‖p 0‖ ≤ P^a →
      (∀ i : Fin r, RightMove (P^a) (h i.succ) (p i.succ)) → Gram P β h p := by
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨n,?_⟩
  intro P β hP hβ r h p hzero hp hm
  apply hn P β hP hβ h p
  intro i
  refine Fin.cases ?_ hm i
  exact Or.inr ⟨p 0,by rw [hzero,zero_comp],hp⟩

def FrameWitness (d : Choice) (K f b a : ℕ) (A P H : ℝ) (Z : CoefficientSpace 11) : Prop :=
  ∃ (h : Tuple (d.row.cert.m - 1)) (p : Fin d.row.cert.m → Gp),
    Window (P^f) Z h ∧ h 0 = 0 ∧
    (∀ i : Fin (d.row.cert.m - 1),
      Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ) ∧ h i.succ 3 = d.q i) ∧
    Normal d.row K P A H d.V d.W p ∧
    ‖asTuple d.row.cert p 0‖ ≤ P^a ∧
    ∀ i : Fin (d.row.cert.m - 1),
      RightMove (P^a) (h i.succ) (asTuple d.row.cert p i.succ)

theorem sampled_of_frames (a : ℕ) :
    ∃ n : ℕ, ∀ {K f b : ℕ} {A t β P H : ℝ} {Z : CoefficientSpace 11} {d : Choice},
      2 ≤ P → (n:ℝ) ≤ β → FrameWitness d K f b a A P H Z →
      Sampled d K f b A t β P H Z := by
  obtain ⟨n,hn⟩ := gram_at_identity a
  refine ⟨n,?_⟩
  rintro K f b A t β P H Z d hP hβ ⟨h,p,hwin,hzero,hfit,hmin,hp,hm⟩
  refine ⟨h,p,hwin,?_,hfit,hmin,Or.inr (hn P β hP hβ h _ hzero hp hm)⟩
  rw [hzero,norm_zero]
  exact Real.rpow_nonneg (by linarith) _

def frameNodes {m : ℕ} (j : Gp) (x u : ℝ → Gp) (times : Fin m → ℝ) : Tuple m :=
  Fin.cases 0 (fun i => originalUpperRelativeFrame j (originalUpperAffineComp (x (times i)) (u (times i))))

theorem frames_of_section {d : Choice} {K f b a : ℕ} {A P H : ℝ} {Z : CoefficientSpace 11}
    (j : Gp) (x u : ℝ → Gp) {span speed err spacing σ : ℝ} (hs : σ*σ = 1)
    (hspan : 0 < span) (hspeed : 0 < speed) (herr : 0 ≤ err) (hspacing : err < spacing)
    (hroom : ((d.row.cert.m - 1 : ℕ):ℝ)*spacing + err ≤ speed*span)
    (hu : ∀ t ∈ Set.Icc 0 span, u t 3 = 0)
    (hq : ContinuousOn (fun t => σ*(x t 3 - j 3)) (Set.Icc 0 span))
    (hstart : |σ*(x 0 3 - j 3)| ≤ err)
    (hslope : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc 0 span → t ∈ Set.Icc 0 span → s ≤ t →
      speed*(t-s) ≤ σ*(x t 3 - j 3) - σ*(x s 3 - j 3))
    (hlevels : ∀ i, d.q i = σ*((i.val:ℝ)+1)*spacing)
    (hpath : ∀ times : Fin (d.row.cert.m - 1) → ℝ, StrictMono times →
      (∀ i, 0 < times i ∧ times i ≤ span ∧ frameNodes j x u times i.succ 3 = d.q i) →
      let h := frameNodes j x u times
      ∃ p : Fin d.row.cert.m → Gp,
        Window (P^f) Z h ∧
        (∀ i : Fin (d.row.cert.m - 1), Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ)) ∧
        Normal d.row K P A H d.V d.W p ∧
        ‖asTuple d.row.cert p 0‖ ≤ P^a ∧
        ∀ i : Fin (d.row.cert.m - 1),
          RightMove (P^a) (h i.succ) (asTuple d.row.cert p i.succ)) :
    FrameWitness d K f b a A P H Z := by
  obtain ⟨times,hmono,he⟩ := section_levels (d.row.cert.m - 1) j x u hs hspan hspeed
    herr hspacing hroom hu hq hstart hslope
  have htimes (i : Fin (d.row.cert.m - 1)) :
      0 < times i ∧ times i ≤ span ∧ frameNodes j x u times i.succ 3 = d.q i := by
    refine ⟨(he i).1,(he i).2.1,?_⟩
    rw [hlevels]
    exact (he i).2.2
  obtain ⟨p,hw,hf,hp,hzero,hm⟩ := hpath times hmono htimes
  exact ⟨frameNodes j x u times,p,hw,rfl,fun i => ⟨hf i,(htimes i).2.2⟩,hp,hzero,hm⟩

def FrameCover (K f b e a : ℕ) (A P Q H : ℝ) (U : Set (CoefficientSpace 11)) : Prop :=
  ∃ (n m : ℕ) (d : Fin n → Choice) (tag : Fin n → Fin m),
    (m:ℝ) ≤ Q^e ∧
    (∀ i j, (d i).key = (d j).key → tag i = tag j → i = j) ∧
    (∀ i, (d i).row.regime (Q^e) H (d i).u (d i).w) ∧
    (∀ i, (d i).row = .mixedR ∨ (d i).row = .mixedSmall → (d i).w ≤ Q^e*H) ∧
    ∀ Z ∈ U, ∃ i, FrameWitness (d i) K f b a A P H Z

theorem cover_of_frames (a : ℕ) :
    ∃ n : ℕ, ∀ {K f b e : ℕ} {A t β P Q H : ℝ} {U : Set (CoefficientSpace 11)},
      2 ≤ P → (n:ℝ) ≤ β → FrameCover K f b e a A P Q H U →
      SamplingCover K f b e A t β P Q H U := by
  obtain ⟨n,hn⟩ := sampled_of_frames a
  refine ⟨n,?_⟩
  rintro K f b e A t β P Q H U hP hβ ⟨k,m,d,tag,hm,hu,hr,hw,hcov⟩
  refine ⟨k,m,d,tag,hm,hu,hr,hw,?_⟩
  intro Z hZ
  obtain ⟨i,hi⟩ := hcov Z hZ
  exact ⟨i,hn hP hβ hi⟩

#print axioms cover_of_frames
#print axioms gram_at_identity
#print axioms sampled_of_frames
#print axioms frames_of_section
end PaperII.LVChart
end

/-! I1454–1460, II1592–1632. The normalized model lives in the moving
frame at the corrected anchor. Restore the same left factor at every
sample before comparing the right factors at the individual samples. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.LVChart

def shiftedTuple (c : Cert) (l : Gp) (p : Fin c.m → Gp) : Tuple (c.m - 1) :=
  fun i => originalUpperAffineComp l (asTuple c p i)

/-- P4 has zero x weight. Only its y,z action is relevant. -/
def Compatible (c : Cert) (p q : Fin c.m → Gp) : Prop :=
  p = q ∨ (c = .P4 ∧ ∀ i, p i 3 = q i 3 ∧ p i 4 = q i 4 ∧ p i 5 = q i 5)

def LeftWitness (d : Choice) (K f b a : ℕ) (A P H : ℝ) (Z : CoefficientSpace 11) : Prop :=
  ∃ (l : Gp) (h : Tuple (d.row.cert.m - 1)) (p : Fin d.row.cert.m → Gp),
    Window (P^f) Z h ∧ h 0 = 0 ∧
    (∀ i : Fin (d.row.cert.m - 1),
      Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ) ∧ h i.succ 3 = d.q i) ∧
    (∃ p₀, Normal d.row K P A H d.V d.W p₀ ∧ Compatible d.row.cert p p₀) ∧
    ‖shiftedTuple d.row.cert l p 0‖ ≤ P^a ∧
    ∀ i : Fin (d.row.cert.m - 1),
      RightMove (P^a) (h i.succ) (shiftedTuple d.row.cert l p i.succ)

def LeftCover (K f b e a : ℕ) (A P Q H : ℝ) (U : Set (CoefficientSpace 11)) : Prop :=
  ∃ (n m : ℕ) (d : Fin n → Choice) (tag : Fin n → Fin m),
    (m:ℝ) ≤ Q^e ∧
    (∀ i j, (d i).key = (d j).key → tag i = tag j → i = j) ∧
    (∀ i, (d i).row.regime (Q^e) H (d i).u (d i).w) ∧
    (∀ i, (d i).row = .mixedR ∨ (d i).row = .mixedSmall → (d i).w ≤ Q^e*H) ∧
    ∀ Z ∈ U, ∃ i, LeftWitness (d i) K f b a A P H Z


theorem shiftedTuple_zero (c : Cert) (p : Fin c.m → Gp) :
    shiftedTuple c 0 p = asTuple c p := by
  funext i
  exact zero_comp _

#print axioms shiftedTuple_zero
end PaperII.LVChart
end

/-! The zero x weight of the terminal minor permits projection before
comparison. Only the two L certificates can forget independent translations. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LVChart

def active (c : Cert) (z : Gp) : Gp :=
  if c = .P4 then ![0,0,0,z 3,z 4,z 5] else z

def coarse (r : Row) (H V W : ℝ) : Fin 3 → ℝ :=
  ![r.sx H V W,r.sy H W,r.sz H W]

def scaled (r : Row) (H V W : ℝ) (s : Fin 3 → ℝ) (z : Gp) : Gp :=
  diagonalState (fun i => (s i)⁻¹)
    (diagonalState (fun i => (coarse r H V W i)⁻¹) (active r.cert z))

theorem coarse_ne (r : Row) {H V W : ℝ} (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) :
    ∀ i, coarse r H V W i ≠ 0 := by
  obtain ⟨hx,hy,hz,_⟩ := r.scale_pos hH hV hW
  intro i
  fin_cases i
  · exact hx.ne'
  · exact hy.ne'
  · exact hz.ne'

theorem active_deriv (c : Cert) {x : ℝ → Gp} {v : Gp} {t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t) :
    HasDerivWithinAt (fun y => active c (x y))
      (originalUpperBodyVelocity (active c (x t)) (active c v)) I t := by
  by_cases hc : c = .P4
  · apply hasDerivWithinAt_pi.mpr
    intro j
    fin_cases j
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_const t I (0:ℝ)
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_const t I (0:ℝ)
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_const t I (0:ℝ)
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_pi.mp hx 3
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_pi.mp hx 4
    · simpa [active,hc,originalUpperBodyVelocity] using hasDerivWithinAt_pi.mp hx 5
  · simpa [active,hc] using hx

theorem diagonal_deriv (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0)
    {x : ℝ → Gp} {v : Gp} {t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t) :
    HasDerivWithinAt (fun y => diagonalState s (x y))
      (originalUpperBodyVelocity (diagonalState s (x t)) (diagonalState s v)) I t := by
  apply hasDerivWithinAt_pi.mpr
  intro j
  have hd := hasDerivWithinAt_pi.mp hx j
  fin_cases j
  · exact hd.const_mul (s 0 / s 1)
  · convert hd.const_mul (s 0 / s 2) using 1;
      simp [diagonalState,originalUpperBodyVelocity]; field_simp [hs]; ring
  · convert hd.const_mul (s 0) using 1;
      simp [diagonalState,originalUpperBodyVelocity]; field_simp [hs]; ring
  · exact hd.const_mul (s 1 / s 2)
  · convert hd.const_mul (s 1) using 1;
      simp [diagonalState,originalUpperBodyVelocity]; field_simp [hs]; ring
  · exact hd.const_mul (s 2)

open scoped Classical in
def completeNodes (c : Cert) (z : Fin c.m → Gp) (i : Fin c.m) (j : Fin 6) : ℝ :=
  if keep c j then z i j else modelStates c i j

theorem fill_linear (c : Cert) (a b : Fin 3 → ℝ) (z : Fin c.m → Gp) :
    LinearAgreement c (fun i => diagonalState a (diagonalState b (z i)))
      (fun i => diagonalState a (diagonalState b (completeNodes c z i))) := by
  by_cases hc : c = .L4 ∨ c = .L5
  · refine Or.inr ⟨hc,fun i => ?_⟩
    simp [diagonalState,completeNodes,keep]
  · have he : completeNodes c z = z := by
      funext i j
      exact if_pos (show keep c j from Or.inr (Or.inr (Or.inr (not_or.mp hc))))
    rw [he]
    exact Or.inl rfl

#print axioms coarse_ne
#print axioms active_deriv
#print axioms diagonal_deriv
#print axioms fill_linear
end PaperII.LVChart
end

/-! II1592–1632. A body-rate estimate on the common short interval implies
the certificate-specific determinant comparison in the physical frame. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LVChart

def RateClose (r : Row) (K : ℕ) (P A H V W : ℝ) (v : ℝ → Gp) : Prop :=
  ∃ (s : Fin 3 → ℝ) (ε : ℝ), (∀ i, TwoSidedPowerBound P A (s i)) ∧
    0 ≤ ε ∧ ε ≤ 1 ∧ 2000*ε ≤ P^(-(K:ℝ)) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 4, ∀ j, keep r.cert j →
      |scaled r H V W s (v t) j - rates r.cert j| ≤ ε

theorem rate_nodes {r : Row} {K : ℕ} {P A H V W : ℝ} {v x : ℝ → Gp}
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) (hx : x 0 = 0)
    (hd : ∀ t ∈ Set.Icc (0:ℝ) 4, HasDerivWithinAt x
      (originalUpperBodyVelocity (x t) (v t)) (Set.Icc (0:ℝ) 4) t)
    (h : RateClose r K P A H V W v) :
    ∃ p, Normal r K P A H V W p ∧ Compatible r.cert (fun i => x i.val) p := by
  obtain ⟨s,ε,hs,he,he1,heK,hr⟩ := h
  have hc := coarse_ne r hH hV hW
  have hs' : ∀ i, s i ≠ 0 := fun i => (hs i).1
  let g := fun t => scaled r H V W s (x t)
  have h0 : g 0 = 0 := by
    funext j
    by_cases hq : r.cert = .P4 <;> fin_cases j <;>
      simp [g,scaled,diagonalState,active,hq,hx]
  have hf := flow_nodes r.cert g (fun t => scaled r H V W s (v t)) he he1 h0
    (fun t ht => diagonal_deriv _ (fun i => inv_ne_zero (hs' i))
      (diagonal_deriv _ (fun i => inv_ne_zero (hc i)) (active_deriv _ (hd t ht)))) hr
  let z : Fin r.cert.m → Gp := fun i => g i.val
  refine ⟨fun i => active r.cert (x i.val),⟨s,completeNodes r.cert z,hs,?_,?_⟩,?_⟩
  · intro i j
    by_cases hj : keep r.cert j
    · simpa only [completeNodes,if_pos hj,z] using (hf i j hj).trans heK
    · simp only [completeNodes,if_neg hj,sub_self,abs_zero]
      exact (mul_nonneg (by norm_num) he).trans heK
  · have ha := fill_linear r.cert (coarse r H V W) s z
    simp only [z,g,scaled,diagonalState_inverse_reverse s hs',
      diagonalState_inverse_reverse _ hc] at ha
    exact ha
  · by_cases hp : r.cert = .P4
    · refine Or.inr ⟨hp,fun i => ?_⟩
      simp [active,hp]
    · exact Or.inl (by funext i; simp [active,hp])

#print axioms rate_nodes
end PaperII.LVChart
end
end

section
/-! II1592–1632. Since the P4 output x-weight equals the input
x-weight, its determinant ignores the entire first coordinate polynomial.
Dilation by (λ,1,1) proves the claim even for separate shears and
translations that grow with the length of the curve. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LVChart

def shrinkX (g : Gp) (a : ℝ) : Gp :=
  ![a*g 0,a*g 1,a*g 2,g 3,g 4,g 5]

private theorem continuous_shrinkX (g : Gp) : Continuous (shrinkX g) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [shrinkX] <;> fun_prop

private theorem contractX {n : ℕ} (F : (Fin n → Gp) → ℝ) (hc : Continuous F)
    (h : Fin n → Gp) (he : ∀ a : ℝ, a ≠ 0 → F (fun t => shrinkX (h t) a) = F h) :
    F (fun t => shrinkX (h t) 0) = F h := by
  have hg : Continuous (fun a : ℝ => fun t => shrinkX (h t) a) :=
    continuous_pi fun t => continuous_shrinkX (h t)
  have hd : IsClosed {a | F (fun t => shrinkX (h t) a) = F h} :=
    isClosed_eq (hc.comp hg) continuous_const
  have sub : ({(0:ℝ)}ᶜ : Set ℝ) ⊆ {a | F (fun t => shrinkX (h t) a) = F h} := fun a ha => he a ha
  exact closure_minimal sub hd ((dense_compl_singleton (0:ℝ)) 0)

attribute [local irreducible] minorMatrix literalRows inputEquiv inputIndex

theorem contract_P4 (h : Fin Cert.P4.m → Gp) :
    (minorMatrix .P4 (fun t => shrinkX (h t) 0)).det = (minorMatrix .P4 h).det := by
  refine contractX (n:=sampleCount .P4) (fun g => (minorMatrix .P4 g).det)
    (continuous_minorDet .P4) h ?_
  intro a ha
  have he (g : Gp) : shrinkX g a = diagonalState ![a,1,1] g := by
    simp [diagonalState,shrinkX]
  have hm : Cert.P4.factor a 1 1 = 1 := by
    simp [Cert.factor,Cert.rx,Cert.ry,Cert.rz,ha]
  simp only [he,character .P4 ha one_ne_zero one_ne_zero h,hm,one_mul]

theorem compatible_det {c : Cert} {p q : Fin c.m → Gp} (h : Compatible c p q) :
    (minorMatrix c p).det = (minorMatrix c q).det := by
  rcases h with rfl | ⟨rfl,h⟩
  · rfl
  have he : (fun t => shrinkX (p t) 0) = fun t => shrinkX (q t) 0 := by
    funext i
    obtain ⟨h3,h4,h5⟩ := h i
    simp [shrinkX,h3,h4,h5]
  rw [← contract_P4 p,he,contract_P4 q]

#print axioms contract_P4
#print axioms compatible_det
#print axioms contractX
#print axioms continuous_shrinkX
end PaperII.LVChart
end

/-! I1454–1460. The affine coefficient operator for a common left
change of the tuple acts on the input. Its absolute determinant is
one, so each selected square minor retains its own determinant magnitude.
The right comparisons are performed after this step. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
namespace PaperII.LVChart

theorem common_left_map {k m : ℕ} (l : Gp) (p : Fin m → Gp)
    (rows : MonomialIndex k → Fin m × MonomialIndex k) :
    sampleMinor k m (fun i => originalUpperAffineComp l (p i)) rows =
      (sampleMinor k m p rows).comp
        (affineCoefficientMap k ![l 2,l 4,l 5] (originalUpperLinearMatrix l)) := by
  apply LinearMap.ext
  intro F
  funext i
  change originalUpperCoefficientPullback F
    (originalUpperAffineComp l (p (rows i).1)) (rows i).2 =
      originalUpperCoefficientPullback (originalUpperCoefficientPullback F l)
        (p (rows i).1) (rows i).2
  rw [originalUpperCoefficientPullback_comp]

theorem common_left_abs_det {k m : ℕ} (l : Gp) (p : Fin m → Gp)
    (rows : MonomialIndex k → Fin m × MonomialIndex k) :
    |LinearMap.det (sampleMinor k m (fun i => originalUpperAffineComp l (p i)) rows)| =
      |LinearMap.det (sampleMinor k m p rows)| := by
  have hu : (originalUpperLinearMatrix l).det = 1 := by
    simp [originalUpperLinearMatrix,Matrix.det_fin_three]
  rw [common_left_map,LinearMap.det_comp,abs_mul,affineCoefficientMap_abs_det,hu,abs_one,
    one_pow,mul_one]

theorem common_left_minor {k r : ℕ} (l : Gp) {p : Tuple r} {Δ : ℝ}
    (hp : Minor k Δ p) :
    Minor k Δ (r:=r) (fun i => originalUpperAffineComp l (p i)) := by
  obtain ⟨rows,hrows⟩ := hp
  refine ⟨rows,?_⟩
  rw [common_left_abs_det]
  exact hrows

theorem shifted_minor {K e : ℕ} (st : Stable K) (r : Row) {P Q A H V W : ℝ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hA : 0 ≤ A) (he : 3003*A + K ≤ (e:ℝ))
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) (l : Gp) {p : Fin r.cert.m → Gp}
    (hp : ∃ q, Normal r K P A H V W q ∧ Compatible r.cert p q) :
    Minor 11 (r.gain H V W / Q^e) (shiftedTuple r.cert l p) :=
by
  obtain ⟨q,hq,hcomp⟩ := hp
  apply common_left_minor (p := asTuple r.cert p) l
  apply minor_of_det
  rw [compatible_det hcomp]
  refine le_trans ?_ (normal_det st r hP hA hH hV hW hq)
  apply div_le_div_of_nonneg_left (gain_pos r hH hV hW).le
    (Real.rpow_pos_of_pos (by linarith) _)
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ P) he).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by linarith) hQ _

/-- A unit shear on the left can force a right correction of size
at least |d|, in both directions. -/
theorem left_shear_obstruction {R : ℝ} (p : Gp) (hR : R < |p 3|) :
    ¬ RightMove R (originalUpperAffineComp ![1,0,0,0,0,0] p) p := by
  rintro (⟨u,he,hu⟩ | ⟨u,he,hu⟩)
  · have h1 := congrFun he 1
    have h3 := congrFun he 3
    simp [originalUpperAffineComp] at h1 h3
    have hz : u 3 = 0 := by linarith
    rw [hz,mul_zero] at h1
    have hb : u 1 = p 3 := by linarith
    have h : |u 1| ≤ R := (norm_le_pi_norm u 1).trans hu
    rw [hb] at h
    exact (not_le_of_gt hR) h
  · have h1 := congrFun he 1
    have h3 := congrFun he 3
    simp [originalUpperAffineComp] at h1 h3
    have hz : u 3 = 0 := by linarith
    rw [hz,mul_zero] at h1
    have hb : u 1 = -p 3 := by linarith
    have h : |u 1| ≤ R := (norm_le_pi_norm u 1).trans hu
    rw [hb,abs_neg] at h
    exact (not_le_of_gt hR) h

#print axioms common_left_map
#print axioms common_left_abs_det
#print axioms common_left_minor
#print axioms shifted_minor
#print axioms left_shear_obstruction
end PaperII.LVChart
end

/-! I1454–1460 and II1592–1632. A single left change of input and
different right changes of output produce the coefficient-volume input
on the original RQ event with its actual number of additional samples. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet PaperII.ElevenD
namespace PaperII.LVChart

theorem left_to_sheets (a : ℕ) :
    ∃ n : ℕ, ∀ {K f b e : ℕ} {A t β P Q H : ℝ} {U : Set (CoefficientSpace 11)},
      Stable K → 2 ≤ P → P ≤ Q → 0 ≤ A → 3003*A + K ≤ (e:ℝ) → 0 < H →
      (n:ℝ) ≤ β → LeftCover K f b e a A P Q H U → LongSheet f b e t β P Q H U := by
  obtain ⟨n,hn⟩ := gram_at_identity a
  refine ⟨n,?_⟩
  rintro K f b e A t β P Q H U st hP hQ hA he hH hβ ⟨k,m,d,tag,hm,hu,hr,hw,hcov⟩
  have hq : 0 < Q := by linarith
  have hv (i) : 0 < (d i).V := zero_lt_one.trans_le ((d i).row.band_one (hr i))
  have hw' (i) : 0 < (d i).W := zero_lt_one.trans_le (le_max_left _ _)
  let s : Fin k → DSheet := fun i =>
    ⟨(d i).row,(d i).u,(d i).w,(d i).row.gain H (d i).V (d i).W / Q^e,
      div_pos (gain_pos _ hH (hv i) (hw' i)) (by positivity),(d i).q⟩
  refine ⟨k,s,?_,fun i _ => hr i,fun i _ => hw i,?_,sheet_multiplicity s tag hm hu⟩
  · intro Z hZ
    obtain ⟨i,l,h,p,hwin,h0,hfit,hp,hsize,hmove⟩ := hcov Z hZ
    refine ⟨i,h,hwin,?_,hfit,?_⟩
    · rw [h0,norm_zero]
      exact Real.rpow_nonneg (by linarith) _
    have hmin := shifted_minor st _ hP hQ hA he hH (hv i) (hw' i) l hp
    change OriginalNets.Alternative 11 P _ β h
    exact Or.inr ⟨_,hmin,hn P β hP hβ h _ h0 hsize hmove⟩
  · intro i _
    change (d i).row.gain H (d i).V (d i).W ≤ Q^e *
      ((d i).row.gain H (d i).V (d i).W / Q^e)
    rw [mul_div_cancel₀ _ (by positivity : Q^e ≠ 0)]

theorem left_cover_of_frames {K f b e a : ℕ} {A P Q H : ℝ} {U : Set (CoefficientSpace 11)}
    (hc : FrameCover K f b e a A P Q H U) : LeftCover K f b e a A P Q H U := by
  obtain ⟨n,m,d,tag,hm,hu,hr,hw,hcov⟩ := hc
  refine ⟨n,m,d,tag,hm,hu,hr,hw,?_⟩
  intro Z hZ
  obtain ⟨i,h,p,hwin,h0,hfit,hp,hsize,hmove⟩ := hcov Z hZ
  refine ⟨i,0,h,p,hwin,h0,hfit,⟨p,hp,Or.inl rfl⟩,?_⟩
  rw [shiftedTuple_zero]
  exact ⟨hsize,hmove⟩

#print axioms left_to_sheets
#print axioms left_cover_of_frames
end PaperII.LVChart
end
end
