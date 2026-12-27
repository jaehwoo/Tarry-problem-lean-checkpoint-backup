import VBandVolume
import VNetBox

/-! II1106–1152 and II1106–1152. Realize all fixed-d nets at a level before
taking a union. The only inputs on a long level are sampling witnesses,
regime bounds, multiplicity and the size of the minors. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel
open PaperII.Quintic
namespace PaperII.VChart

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

variable {r N : ℕ} {L V J : ℝ} {F : ∀ z : Five 5, Family z K L r N V}

theorem sheet_volume {A : Universal F J} {Q : ℝ} (e : ℕ)
    (hv : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → Volume A P E t β m) (hP : 2 ≤ P) (hQ : P ≤ Q) (hE : P^E ≤ Q^e)
    (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ) (S : Finset ι) (s : ι → DSheet)
    {U : Set (CoefficientSpace 5)} (hU : U ⊆ Fixed A ℓ g (some n))
    (hB : 1 ≤ B) (hcap : (128*B)^6 ≤ Q^e) (ht : 1 ≤ P^t)
    (hcov : ∀ Z ∈ U, ∃ i ∈ S, (s i).visible B ((2:ℝ)^n) P K t β Z)
    (hb : SheetData S s ((2:ℝ)^n) (Q^e)) :
    coefficientMeasure 5 U ≤ ENNReal.ofReal (Q^(7+e*38) * ((2:ℝ)^n)^(-(89:ℝ))) := by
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

def LongSheet (f b e : ℕ) (t β P Q H : ℝ) (U : Set (CoefficientSpace 5)) : Prop :=
  ∃ (w : ℕ) (s : Fin w → DSheet),
    (∀ Z ∈ U, ∃ i, (s i).visible (P^b) H P (P^f) t β Z) ∧
    SheetData Finset.univ s H (Q^e)

/-- The constants are chosen before the physical and coefficient variables.
The event can be restricted to the d-chart inside a common assignment. -/
theorem uniform_tail (f a b d₀ : ℕ) (t β : ℝ) (ht : 0 ≤ t) :
    ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e →
    ∀ P Q : ℝ, 2 ≤ P → P ≤ Q →
    ∀ {r N : ℕ} {L V : ℝ} {F : ∀ z : Five 5, Family z (P^f) L r N V}
      (A : Universal F (P^a)) (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ)
      (U : Set (CoefficientSpace 5)), U ⊆ Fixed A ℓ g (some n) →
      (P^d₀ < (2:ℝ)^n → LongSheet f b e t β P Q ((2:ℝ)^n) U) →
      coefficientMeasure 5 U ≤ ENNReal.ofReal (Q^(7+e*38) * ((2:ℝ)^n)^(-(89:ℝ))) := by
  obtain ⟨E,_,hv⟩ := volume_common f t β
  refine ⟨⌈E⌉₊ + (7+b)*6 + (a+1)*dimension 5 + d₀*89,?_⟩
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
    rw [Real.rpow_neg (by positivity),show (89:ℝ) = ((89:ℕ):ℝ) by norm_num,
        Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    refine le_trans ?_ ((hPQ ((a+1)*dimension 5 + d₀*89) (by omega)).trans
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
end PaperII.VChart
