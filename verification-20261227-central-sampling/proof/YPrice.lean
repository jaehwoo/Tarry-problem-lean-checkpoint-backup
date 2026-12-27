import YRaw
import YSlab
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open scoped Classical ENNReal
namespace PaperII.YChart

variable {P K C H U V W B L A Z T t β : ℝ}

theorem net_loss (hB : 8 ≤ B) (hc : B^40 ≤ C) :
    3888*(2*B)^6*B^8 ≤ C := by
  have hb : 1 ≤ B := by linarith
  calc
    _ = (3888*2^6)*B^14 := by ring
    _ ≤ B^6*B^14 := mul_le_mul_of_nonneg_right
      ((by norm_num : (3888:ℝ)*2^6 ≤ 8^6).trans (pow_le_pow_left₀ (by norm_num) hB _)) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      exact (pow_le_pow_right₀ hb (by decide : 6+14 ≤ 40)).trans hc

theorem frame_cover {G z : ℝ} {m : ℕ} {Y : Set (CoefficientSpace 4)}
    (hB : 8 ≤ B) (hb : B ≤ P^z) (hC : B^40 ≤ C) (hG : 0 < G)
    (hh : 1 ≤ H) (hu : 1 ≤ U) (hv : 1 ≤ V) (hw : 1 ≤ W)
    (hL : 1 ≤ L) (ha : L ≤ A) (hz : L ≤ Z) (ha' : A ≤ B) (hz' : Z ≤ B)
    {r : Regime} (hr : Allowed L A Z T H U V W t r)
    (hf : Frames m P K β C G H U V W B (cutAxis r) Y) :
    FChart.SampleCover m P K z β C G (sliceCost H U V W r) 1 Y := by
  have h1 : 1 ≤ B := by linarith
  have h2 : 1 ≤ C := (one_le_pow₀ h1).trans hC
  have hN : 0 ≤ sliceCost H U V W r := by cases r <;> simp only [sliceCost] <;> positivity
  obtain ⟨levels,hl⟩ := hf
  choose S hs hs' using fun i => full_cover r (levels i) hh hu hv hw h1
  refine ⟨hG,hN,zero_le_one,{0},⌊C*sliceCost H U V W r⌋₊,fun _ => S,
    ?_,Nat.floor_le (by positivity),?_,?_⟩
  · simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using h2
  · intro _ i
    apply Nat.le_floor
    refine (hs i).trans ?_
    calc
      _ ≤ 3888*(2*B)^6 * (B^8 * sliceCost H U V W r) := mul_le_mul_of_nonneg_left
        (full_le hB hh hu hv hw hL ha hz ha' hz' hr) (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (net_loss hB hC) hN
  intro J hJ
  obtain ⟨h,hwin,halt,h0,hbox⟩ := hl J hJ
  refine ⟨0,Finset.mem_singleton_self _,h,hwin,⟨h0.trans hb,?_⟩,halt⟩
  intro i
  obtain ⟨a,b⟩ := hbox i
  obtain ⟨g,hg,u,hgu,hu'⟩ := hs' i _ a b
  exact ⟨g,hg,u,hgu,hu'.trans ((by linarith : 4 ≤ B).trans hb)⟩

theorem price (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {P K C H U V W B L A Z T t : ℝ} {Y : Set (CoefficientSpace 4)} (r : Regime),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C →
    1 ≤ H → 1 ≤ U → 1 ≤ V → 1 ≤ W → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B →
    1 ≤ T → Allowed L A Z T H U V W t r →
    Frames (additional r) P K β C (gain H U V W t r) H U V W B (cutAxis r) Y →
    coefficientMeasure 4 Y ≤ ENNReal.ofReal
      (P^E*C^6 * ((gain H U V W t r)⁻¹ * (sliceCost H U V W r)^additional r)) := by
  obtain ⟨E,hE,he⟩ := AChart.common_law f n β
  refine ⟨E,hE,?_⟩
  intro P K C H U V W B L A Z T t Y r hP hK hk hB hb hC hh hu hv hw hL ha hz ha' hz' hT hr hf
  have ht : B ≤ P^(n:ℝ) := by rw [Real.rpow_natCast]; exact hb
  have h1 : 1 ≤ B := by linarith
  have h2 : 1 ≤ C := (one_le_pow₀ h1).trans hC
  have hG : 0 < gain H U V W t r := by
    cases r <;> simp only [gain] <;> try positivity
    have ht' := pos_of_mul_pos_left (zero_lt_one.trans (lt_of_le_of_lt hT hr.2.2)) (show 0 ≤ W by positivity)
    positivity
  have h := frame_cover hB ht hC hG hh hu hv hw hL ha hz ha' hz' hr hf
  have hm : additional r = 2 ∨ additional r = 3 := by cases r <;> simp [additional]
  simpa only [mul_one] using FChart.sample_volume (by omega) (he _ hm) hP hK hk h2 h

#print axioms net_loss
#print axioms frame_cover
#print axioms price

end PaperII.YChart

