import SignedSheets

/-! I911–915, I1123–1130. The cap definition uses a single exponent
for both rate estimates. Increase the defect request before applying the
common scale lemma so that the cubic and flow bounds are preserved. -/
noncomputable section
namespace PaperI.Incidence
open CommonNullAssignment

theorem SheetPlan.capScale {k m : ℕ} (S : SheetPlan k m) {P : ℝ} {t defect : ℕ}
    (hp : 2 ≤ P) (ht : S.L+8 ≤ t) (hd : defect ≤ t) :
    let δ := (P^(S.K+(t+11)))⁻¹
    δ ≤ (P^defect)⁻¹ ∧
    OriginalNullLocalScaleInput P P 1 (P^5) δ (1/4) 2 (1/4) 0 3 1 1 0
      (max (S.K+4) (S.L+8)) 2 1 := by
  intro δ
  have hp1 := one_le_two.trans hp
  have hp0 := zero_lt_one.trans_le hp1
  have hi (i : ℕ) (h : i ≤ S.K+(t+11)) : δ ≤ (P^i)⁻¹ :=
    inv_anti₀ (pow_pos hp0 i) (pow_le_pow_right₀ hp1 h)
  exact ⟨hi _ (by omega), null_local_scale _ hp (inv_nonneg.mpr (pow_nonneg hp0.le _))
    (hi _ (by omega))⟩

def capPower (L : ℕ) : ℕ :=
  (7+(2*L+38)*3)+(7+(2*L+38)*3)

#print axioms SheetPlan.capScale
#print axioms capPower
end PaperI.Incidence
