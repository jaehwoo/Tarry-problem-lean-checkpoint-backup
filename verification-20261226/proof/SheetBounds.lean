import ThinDomain
import PaperILean.OriginalFullParentCoreQuantitativeWindows

/-! Powers for the outer sheet tests. Positivity of the enlarged pivot
at P=2 forces a two-unit gap in exponents. Positivity only at a fixed
P>2 would not imply a lower bound uniform down to P=2. -/
noncomputable section
namespace PaperI.Incidence
open FullParentCore OriginalNets

theorem sheet_gap {L G : ℕ} (h : 0 < 1 / (2 * (2:ℝ)^L) - ((2:ℝ)^G)⁻¹) : L+2 ≤ G := by
  by_contra! h'
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show G ≤ L+1 by omega)
  rw [pow_succ,mul_comm] at he
  have hi := inv_anti₀ (by positivity : 0 < (2:ℝ)^G) he
  rw [one_div] at h
  exact (not_lt_of_ge hi) (sub_pos.mp h)

/-- Even an empty bin gives the numerical endpoint test, since the
threshold is positive before any witness or label is required. -/
theorem gap_of_bin {L G : ℕ}
    (h : ∀ {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
      (_ : BinDomain d ℓ labels P Λ fixed), 0 < 1 / (2 * P^L) - (P^G)⁻¹) : L+2 ≤ G := by
  have hbin : BinDomain (fun _ => 1) (fun _ => 1) ∅ 2 0 (fun _ => 0) := by
    refine ⟨le_rfl,le_rfl,fun _ => zero_lt_one,fun _ => le_rfl,
      fun _ => zero_lt_one,fun _ => by norm_num,?_,?_,?_⟩
    · intro i
      exact False.elim (Finset.not_mem_empty _ i.property)
    · intro i
      exact False.elim (Finset.not_mem_empty _ i.property)
    · intro i hi
      exact False.elim (Finset.not_mem_empty _ hi)
  exact sheet_gap (h hbin)

theorem sheet_pivot_bound {L G : ℕ} {P : ℝ} (hP : 2 ≤ P) (hG : L+2 ≤ G) :
    (P^(L+2))⁻¹ ≤ 1 / (2 * P^L) - (P^G)⁻¹ := by
  have h1 : 1 ≤ P := one_le_two.trans hP
  have h0 := zero_lt_one.trans_le h1
  have he := inv_anti₀ (pow_pos h0 _) (pow_le_pow_right₀ h1 hG)
  rw [le_sub_iff_add_le]
  refine (add_le_add le_rfl he).trans ?_
  rw [← two_mul,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),pow_add]
  have hs : 4 ≤ P^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg h0.le L)]

private theorem stop_arithmetic {H E L J Y Z : ℝ} (hh : 1 ≤ H) (he : E ≤ 1)
    (hl : 2*L ≤ Y) (hj : 2*J ≤ Y) (hy : 1 ≤ Y) (hz : 8 ≤ Z) :
    1 + H + 1 + (1 + 2*L)*H + J / H⁻¹ + E ≤ Y*H*Z := by
  have h0 := zero_lt_one.trans_le hh
  have hyh : H ≤ Y*H := le_mul_of_one_le_left h0.le hy
  have hyh0 := h0.le.trans hyh
  rw [div_inv_eq_mul]
  linarith only [hh,he,hyh,mul_le_mul_of_nonneg_right hl h0.le,
    mul_le_mul_of_nonneg_right hj h0.le,mul_le_mul_of_nonneg_left hz hyh0]

private theorem sheet_stop_bound (k L : ℕ) {Cp : ℝ} (hp : 1 ≤ Cp) :
    ∃ b : ℕ, ∀ {P : ℝ} (Q : PositiveFrame) (T : ℝ) (lo hi : Fin 3 → ℝ)
      (G : ℕ), 2 ≤ P →
      let H := P^L
      let Ws := coreSafeThresholds k Q H T (1+P^5) 1 H⁻¹ Cp lo hi
      (coreOuterEnlargement Ws (P^G)⁻¹ lo).stop ≤ P^b := by
  obtain ⟨B,hB⟩ := core_physical_factors_power k Cp hp (L+6)
  refine ⟨B+L+3,?_⟩
  intro P Q T lo hi G hP H Ws
  have h1 := one_le_two.trans hP
  have h0 := zero_lt_one.trans_le h1
  have hh : 1 ≤ H := one_le_pow₀ h1
  have hr : 1+P^5 ≤ P^(L+6) := by
    apply le_trans _ (pow_le_pow_right₀ h1 (by omega : 6 ≤ L+6))
    rw [show (6:ℕ) = 5+1 by rfl,pow_succ P 5]
    linarith only [one_le_pow₀ h1 (n:=5),mul_le_mul_of_nonneg_left hP (pow_nonneg h0.le 5)]
  obtain ⟨_,hl,hj⟩ := hB P H (1+P^5) hP hh (by positivity)
    (pow_le_pow_right₀ h1 (by omega : L ≤ L+6)) hr
  have he : (P^G)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hz : 8 ≤ P^3 :=
    (show (8:ℝ) ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hP 3)
  rw [pow_add P (B+L),pow_add P B]
  exact stop_arithmetic hh he hl hj (one_le_pow₀ h1) hz

/-- A single exponent controls both physical tests before any accuracy,
scale, coefficient vector, shape or label is chosen. -/
theorem sheet_bounds (k L : ℕ) {Cp : ℝ} (hp : 1 ≤ Cp) :
    ∃ a : ℕ, ∀ {P : ℝ} (Q : PositiveFrame) (T : ℝ) (lo hi : Fin 3 → ℝ)
      {G : ℕ}, L+2 ≤ G → 2 ≤ P →
      let H := P^L
      let Ws := coreSafeThresholds k Q H T (1+P^5) 1 H⁻¹ Cp lo hi
      let Wo := coreOuterEnlargement Ws (P^G)⁻¹ lo
      (P^a)⁻¹ ≤ Wo.pivot ∧ Wo.stop ≤ P^a := by
  obtain ⟨b,hb⟩ := sheet_stop_bound k L hp
  refine ⟨max (L+2) b,?_⟩
  intro P Q T lo hi G hG hP H Ws Wo
  have h1 := one_le_two.trans hP
  have h0 := zero_lt_one.trans_le h1
  exact ⟨(inv_anti₀ (pow_pos h0 _) (pow_le_pow_right₀ h1 (le_max_left _ b))).trans
      (sheet_pivot_bound hP hG),
    (hb Q T lo hi G hP).trans (pow_le_pow_right₀ h1 (le_max_right _ b))⟩

#print axioms sheet_gap
#print axioms gap_of_bin
#print axioms sheet_pivot_bound
#print axioms sheet_bounds
end PaperI.Incidence
