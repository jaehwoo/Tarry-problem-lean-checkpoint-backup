import SXVNetUnion
import SharpNetD
import SXVBandDisplacement
import SXVChartData
import SXVChartCost

/-! I1522 and II1339–1360. The levels q and the displacement widths
are fixed before varying J. The original coefficients see the clamped
widths, including the full b-width H on the small-u branch. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet PaperII.SVChart
namespace PaperII.SexticD

structure DSheet where
  row : Row
  u : ℝ
  w : ℝ
  Δ : ℝ
  pos : 0 < Δ
  q : Fin (row.cert.m - 1) → ℝ

namespace DSheet

def box (s : DSheet) (H : ℝ) : Gp := DBox H (max 1 s.u) (max 1 s.w)

def visible (s : DSheet) (B H P K t β : ℝ) (J : CoefficientSpace 6) : Prop :=
  ∃ h : Tuple (s.row.cert.m - 1),
    Window K J h ∧ ‖h 0‖ ≤ P^t ∧
    (∀ i : Fin (s.row.cert.m - 1), Fits B (s.box H) (h i.succ) ∧ h i.succ 3 = s.q i) ∧
    OriginalNets.Alternative 6 P s.Δ β h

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
end PaperII.SexticD
end

/-! II1339–1360. Sum over the actual displacement bands. In mixedSmall, the
first displacement is the product u w. In mixedR, u is unused. -/
noncomputable section
open Finset
namespace PaperII.SVChart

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
    W^r.extra / (H^r.n * W^r.b) ≤ A^18 * (H^164)⁻¹ * tail (index (A*H)) (second r W) := by
  have hH : 0 < H := zero_lt_one.trans_le hh
  have hA : 0 < A := zero_lt_one.trans_le ha
  have hW : 0 < W := zero_lt_one.trans_le hw
  by_cases ht : r = .terminalQ
  · subst r
    have hs := pow_le_pow_left₀ hH.le (htm rfl) 18
    have hg := (geo_power (show 0 < 62 by decide) hw).trans (geo_le_tail (index (A*H)) _)
    simp only [Row.extra,Row.n,Row.b,second,if_pos (show 0 < (80:ℕ) ∨
      Row.terminalQ = .mixedR ∨ Row.terminalQ = .mixedSmall from Or.inl (by decide)),pow_zero]
    calc
      _ = H^18 * (H^164)⁻¹ * (W^80)⁻¹ := by field_simp; ring
      _ ≤ (A*W)^18 * (H^164)⁻¹ * (W^80)⁻¹ := by gcongr
      _ = A^18 * (H^164)⁻¹ * (W^62)⁻¹ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  have h0 : r.extra = 0 := rfl
  have hl : (H^r.n)⁻¹ ≤ A^18 * (H^164)⁻¹ := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ha))
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < H^164)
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
    r.weight H U W ≤ (A^18 * (H^164)⁻¹) * geo (first r U) * tail (index (A*H)) (second r W) := by
  have hH : 0 < H := zero_lt_one.trans_le hh
  have hU : 0 < U := zero_lt_one.trans_le hu
  have hW : 0 < W := zero_lt_one.trans_le hw
  calc
    _ = (U^r.a)⁻¹ * (W^r.extra / (H^r.n * W^r.b)) := by
      simp only [Row.weight,div_eq_mul_inv,mul_inv]; ring
    _ ≤ geo (first r U) * (A^18 * (H^164)⁻¹ * tail (index (A*H)) (second r W)) :=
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
    (∑ i ∈ S, cost i) ≤ M * (D * (A^18 * (H^164)⁻¹)) * (9 * (2 * 6)) := by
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
  let C := D * (A^18 * (H^164)⁻¹)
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
      change D * ((A^18 * (H^164)⁻¹) * geo (first (r i) (X i)) * tail (index (A*H)) (second (r i) (Y i))) =
        D * (A^18 * (H^164)⁻¹) * (geo (first (r i) (X i)) * tail (index (A*H)) (second (r i) (Y i)))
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
end PaperII.SVChart
end

/-! II1339–1360. Each net charges its own number of additional frames.
The band count includes all remaining chart, sign and sampling choices
at that displacement pair. A coefficient volume estimate for any branch
uses only a cover of that branch, with the same received level and label. -/
noncomputable section
open Finset PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel
open PaperII.SexticD
namespace PaperII.SVChart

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
    (∑ i ∈ S, (B i).price P E) ≤ 108*C^49 * H^(-(164:ℝ)) := by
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
  rw [Real.rpow_neg hH0.le,show (164:ℝ) = (↑(164:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  ring

theorem price_power (e : ℕ) (hP : 2 ≤ P) :
    108 * (P^e)^49 ≤ P^(7+e*49) := by
  rw [pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (108:ℝ) ≤ 2^7).trans
    (pow_le_pow_left₀ (by norm_num) hP _)) (by positivity)

variable {r N : ℕ} {K L V J t β : ℝ} {F : ∀ z : Five 6, Family z K L r N V}

theorem d_volume {A : Universal F J} (e : ℕ)
    (hv : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → Volume A P E t β m) (hP : 2 ≤ P) (hE : P^E ≤ P^e)
    (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ) (S : Finset ι) (B : ι → DNet) (u w : ι → ℝ)
    {U : Set (CoefficientSpace 6)} (hU : U ⊆ Fixed A ℓ g (some n))
    (hcov : ∀ Z ∈ U, ∃ i ∈ S, (B i).frame.covers P K t β Z)
    (hb : BandData S B u w ((2:ℝ)^n) (P^e)) :
    coefficientMeasure 6 U ≤ ENNReal.ofReal (P^(7+e*49) * ((2:ℝ)^n)^(-(164:ℝ))) := by
  have hP0 : 0 < P := by linarith
  refine (d_union_of_volume hv hP0 ℓ g n S B hU hcov).trans (ENNReal.ofReal_le_ofReal ?_)
  have hh : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ P^e := one_le_pow₀ (by linarith)
  refine (price_sum S B u w hh hc hP0 hE hb).trans ?_
  exact mul_le_mul_of_nonneg_right (price_power e hP) (by positivity)

#print axioms price_sum
#print axioms price_power
#print axioms d_volume
end PaperII.SVChart
end

/-! II1339–1360. A finite tag identifies any remaining choice within
the same displacement cell. Raw rates outside the active coordinates
do not occur in the code. -/
noncomputable section
open Finset PaperII.SexticD
namespace PaperII.SVChart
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
end PaperII.SVChart
end

/-! II1339–1360. Realize all fixed-d nets at a level before
taking a union. The only inputs on a long level are sampling witnesses,
regime bounds, multiplicity and the size of the minors. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel
open PaperII.SexticD
namespace PaperII.SVChart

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

variable {r N : ℕ} {L V J : ℝ} {F : ∀ z : Five 6, Family z K L r N V}

theorem sheet_volume {A : Universal F J} {Q : ℝ} (e : ℕ)
    (hv : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → Volume A P E t β m) (hP : 2 ≤ P) (hQ : P ≤ Q) (hE : P^E ≤ Q^e)
    (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ) (S : Finset ι) (s : ι → DSheet)
    {U : Set (CoefficientSpace 6)} (hU : U ⊆ Fixed A ℓ g (some n))
    (hB : 1 ≤ B) (hcap : (128*B)^6 ≤ Q^e) (ht : 1 ≤ P^t)
    (hcov : ∀ Z ∈ U, ∃ i ∈ S, (s i).visible B ((2:ℝ)^n) P K t β Z)
    (hb : SheetData S s ((2:ℝ)^n) (Q^e)) :
    coefficientMeasure 6 U ≤ ENNReal.ofReal (Q^(7+e*49) * ((2:ℝ)^n)^(-(164:ℝ))) := by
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

def LongSheet (f b e : ℕ) (t β P Q H : ℝ) (U : Set (CoefficientSpace 6)) : Prop :=
  ∃ (w : ℕ) (s : Fin w → DSheet),
    (∀ Z ∈ U, ∃ i, (s i).visible (P^b) H P (P^f) t β Z) ∧
    SheetData Finset.univ s H (Q^e)

/-- The constants are chosen before the physical and coefficient variables.
The event can be restricted to the d-chart inside a common assignment. -/
theorem uniform_tail (f a b d₀ : ℕ) (t β : ℝ) (ht : 0 ≤ t) :
    ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
    ∀ {r N : ℕ} {L V : ℝ} {F : ∀ z : Five 6, Family z (P^f) L r N V}
      (A : Universal F (P^a)) (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ)
      (U : Set (CoefficientSpace 6)), U ⊆ Fixed A ℓ g (some n) →
      (P^d₀ < (2:ℝ)^n → LongSheet f b e t β P Q ((2:ℝ)^n) U) →
      coefficientMeasure 6 U ≤ ENNReal.ofReal (Q^(7+e*49) * ((2:ℝ)^n)^(-(164:ℝ))) := by
  obtain ⟨E,_,hv⟩ := volume_common f t β
  refine ⟨⌈E⌉₊ + (7+b)*6 + (a+1)*dimension 6 + d₀*164,?_⟩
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
    rw [Real.rpow_neg (by positivity),show (164:ℝ) = ((164:ℕ):ℝ) by norm_num,
        Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine le_trans ?_ ((hPQ ((a+1)*dimension 6 + d₀*164) (by omega)).trans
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
end PaperII.SVChart
end
