import ACover

/-! Cost in the original coefficient space with two or three additional nodes. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

open PaperII.FChart (Law sample_volume)
private theorem net_polynomials {W : ℝ} (h : 8 ≤ W) :
    orderedRadius W ≤ W^11 ∧
    orderedFactor W ≤ W^11 ∧ 3888 ≤ W^11 := by
  have h1 : 1 ≤ W := by linarith
  have hp (i : ℕ) (hi : i ≤ 7) : W^i ≤ W^7 := pow_le_pow_right₀ h1 hi
  have hw : 3888 ≤ W^4 :=
    (by norm_num : (3888:ℝ) ≤ 8^4).trans (pow_le_pow_left₀ (by norm_num) h 4)
  have h11 : 3888*W^7 ≤ W^11 := (mul_le_mul_of_nonneg_right hw
    (by positivity : 0 ≤ W^7)).trans_eq (by rw [← pow_add])
  have h0 := one_le_pow₀ (n:=7) h1
  have hW : W ≤ W^7 := by simpa only [pow_one] using hp 1 (by decide)
  unfold orderedRadius orderedFactor prodCost
  refine ⟨?_,?_,?_⟩ <;> linarith only [h11,h0,hW,hp 2 (by decide),
    hp 3 (by decide),hp 4 (by decide),hp 5 (by decide),hp 6 (by decide)]


theorem common_law (a t β : ℝ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ r, r = 2 ∨ r = 3 → Law a t β E r := by
  obtain ⟨x,hx,X⟩ := real_mixed 4 2 a t β
  obtain ⟨y,_,Z⟩ := real_mixed 4 3 a t β
  refine ⟨max x y,hx.trans (le_max_left _ _),?_⟩
  intro r hr P K Δ n nets hP hK hk hΔ hn S hs
  have hb (z : ℝ) (hz : z ≤ max x y) :
      ENNReal.ofReal (P^z * Δ⁻¹) * (n : ℝ≥0∞)^r ≤
      ENNReal.ofReal (P^(max x y) * Δ⁻¹) * (n : ℝ≥0∞)^r := by
    apply mul_le_mul_of_nonneg_right _ (zero_le _)
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith) hz) (by positivity))
  rcases hr with rfl|rfl
  · exact (X P K Δ n nets hP hK hk hΔ hn S hs).trans (hb _ (le_max_left _ _))
  · exact (Z P K Δ n nets hP hK hk hΔ hn S hs).trans (hb _ (le_max_right _ _))


theorem price (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {m : ℕ} {P K C G H U W B : ℝ} {Y : Set (CoefficientSpace 4)},
      (m = 2 ∨ m = 3) → 2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^80 ≤ C →
      0 < G → 1 ≤ H → 1 ≤ U → 1 ≤ W → Frames m P K β C G H U W B Y →
      coefficientMeasure 4 Y ≤ ENNReal.ofReal (P^E*C^6 * (G⁻¹ * (H^2*U^2*W*(max H (U*W))^2)^m)) := by
  obtain ⟨E,hE,he⟩ := common_law f (↑(n*11:ℕ)) β
  refine ⟨E,hE,?_⟩
  intro m P K C G H U W B Y hm hP hK hk hB hb hc hG hH hu hw h
  have h1 : 1 ≤ B := by linarith
  have hC := (one_le_pow₀ h1).trans hc
  obtain ⟨hrad,hfac,hmul⟩ := net_polynomials hB
  have hcost : 3888*(orderedFactor B)^5 ≤ C := by
    have : 0 ≤ orderedFactor B := by unfold orderedFactor prodCost; positivity
    calc
      _ ≤ B^11*(B^11)^5 := by gcongr
      _ ≤ B^80 := by
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := hc
  have hrad' : orderedRadius B ≤ P^((n*11:ℕ):ℝ) := by
    rw [Real.rpow_natCast,pow_mul]
    exact hrad.trans (pow_le_pow_left₀ (by positivity) hb _)
  have hh := fixed_cover hH hu hw h1 hC hcost hrad' hG h
  simpa only [mul_one] using sample_volume (by omega) (he m hm) hP hK hk hC hh

#print axioms net_polynomials
#print axioms common_law
#print axioms price
end PaperII.AChart
