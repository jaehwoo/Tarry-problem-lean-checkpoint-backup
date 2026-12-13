import PaperILean.OriginalWideJointPreparation

/-! The rounded vertical seed is one literal fixed net through its
largest longitudinal index. The aspect factor enters its radius. -/

noncomputable section
namespace PaperI.VerticalRibbon

open WideRibbon
open scoped ContDiff

private theorem iteratedDeriv_zero (j : ℕ) :
    iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iteratedDeriv_succ,ih,deriv_const']

theorem centeredSeed_higher (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (j : ℕ)
    (hΓ : ContDiffAt ℝ (j+2 : ℕ) Γ (g 5)) :
    iteratedDeriv (j+2) (centeredSeed Γ g) 0 = iteratedDeriv (j+2) Γ (g 5) := by
  let shifted := fun t : ℝ => Γ (g 5+t)-Γ (g 5)
  have hd : ContDiffAt ℝ (j+2 : ℕ) shifted 0 :=
    ((show ContDiffAt ℝ (j+2 : ℕ) Γ (g 5+0) by simpa only [add_zero] using hΓ).comp 0
      (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const
  have hlin : ContDiffAt ℝ (j+2 : ℕ) (fun t : ℝ => g 3*t) 0 := contDiffAt_const.mul contDiffAt_id
  have hlin0 : iteratedDeriv (j+2) (fun t : ℝ => g 3*t) 0 = 0 := by
    rw [iteratedDeriv_succ']
    have hh : deriv (fun t : ℝ => g 3*t) = fun _ => g 3 := by
      funext x
      simpa using ((hasDerivAt_id x).const_mul (g 3)).deriv
    rw [hh,iteratedDeriv_succ',deriv_const',iteratedDeriv_zero]
  change iteratedDeriv (j+2) (shifted - (fun t : ℝ => g 3*t)) 0 = _
  rw [iteratedDeriv_sub hd hlin,hlin0,sub_zero,iteratedDeriv_succ']
  have hh : deriv shifted = deriv (fun t : ℝ => Γ (g 5+t)) := funext (fun _ => deriv_sub_const _)
  rw [hh,← iteratedDeriv_succ']
  exact (congrFun (iteratedDeriv_comp_const_add (j+2) Γ (g 5)) 0).trans (by rw [add_zero])

theorem vertical_seed_weights {J : ℕ} {L W M : ℝ} (hW : 0<W) (hL : 0<L)
    (Γ : ℝ → ℝ) (g : Fin 6 → ℝ) (hΓ : ContDiffAt ℝ ∞ Γ (g 5))
    (hFirst : |deriv Γ (g 5)-g 3|≤M*L)
    (hHigher : ∀ j : ℕ, 2≤j → j≤J →
      |iteratedDeriv j Γ (g 5)|≤M*L^(3-(j:ℤ))) :
    ∀ i : SeedOrder J, |iteratedDeriv (derivativeOrder i) (centeredSeed Γ g) 0| *
      L^derivativeOrder i ≤ (M*(L/W))*W*L^countOrder i := by
  have hRatio : (M*(L/W))*W=M*L := by field_simp
  rintro (_ | i)
  · simp only [derivativeOrder,countOrder,iteratedDeriv_one,pow_one]
    rw [centeredSeed_first Γ g (hΓ.differentiableAt (by simp)),hRatio]
    exact mul_le_mul_of_nonneg_right hFirst hL.le
  · let j := i.val+2
    have hj : j≤J := by dsimp [j]; have := i.isLt; omega
    change |iteratedDeriv (i.val+2) (centeredSeed Γ g) 0| * L^j≤(M*(L/W))*W*L^2
    rw [centeredSeed_higher Γ g i.val (hΓ.of_le (WithTop.coe_le_coe.mpr le_top)),hRatio]
    have hPow : L^(3-(j:ℤ))*L^j=L^3 := by
      rw [← zpow_natCast L j,← zpow_add₀ hL.ne',sub_add_cancel]
      rfl
    calc
      _ ≤ (M*L^(3-(j:ℤ)))*L^j :=
        mul_le_mul_of_nonneg_right (hHigher j (by dsimp [j]; omega) hj) (by positivity)
      _ = M*L*L^2 := by rw [mul_assoc,hPow]; ring

theorem vertical_seed_grid_card {J : ℕ} {L W M c : ℝ} (hJ : 1≤J)
    (hL : 1≤L) (hW : 0<W) (hWL : W≤L) (hM : 0≤M) (hc : 0<c) :
    ((seedGrid J (M*(L/W)) c L).card : ℝ) ≤
      (2*(M/c)+3)^J*L^(2*J-1)*(L/W)^J := by
  have hK : 1≤L/W := (le_div_iff₀ hW).mpr (by simpa using hWL)
  have hK0 : 0≤L/W := zero_le_one.trans hK
  have hC : 2*(M*(L/W)/c)+3 ≤ (2*(M/c)+3)*(L/W) := by
    calc
      _ ≤ 2*(M*(L/W)/c)+3*(L/W) := by linarith
      _ = _ := by ring
  calc
    _ ≤ (2*(M*(L/W)/c)+3)^J*L^(2*J-1) :=
      seedGrid_card hJ (mul_nonneg hM hK0) hc hL
    _ ≤ ((2*(M/c)+3)*(L/W))^J*L^(2*J-1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hC J) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end PaperI.VerticalRibbon
