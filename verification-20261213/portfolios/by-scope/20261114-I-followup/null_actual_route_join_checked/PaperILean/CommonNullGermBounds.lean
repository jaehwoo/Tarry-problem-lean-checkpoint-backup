import PaperILean.CommonNullPreparedGerm

/-! The final centered seed scales are obtained with the bounded
transverse width and the actual endpoint shear. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.Preparation PaperI.ParabolicCollar

noncomputable section

structure CenteredGermBounds (a b D V : ℝ → ℝ) (jInv : Plane → ℝ)
    (s t d₀ P L δ : ℝ) (e N : ℕ) : Prop where
  centers : centeredCollarA a b D V s t d₀ 0=0 ∧ centeredCollarB b s 0=0
  linear : |deriv (centeredCollarA a b D V s t d₀) 0-1|≤P^e*δ ∧
    |deriv (centeredCollarB b s) 0|≤1 ∧ |centeredCollarD D V s t d₀ 0|≤P^e*δ ∧
    |deriv (centeredCollarA a b D V s t d₀) 0|≤P^e
  seed : ∀ j,1≤j → j≤N →
    (2≤j → |iteratedDeriv j (centeredCollarA a b D V s t d₀) 0|≤P^e*L^2/L^j) ∧
    |iteratedDeriv j (centeredCollarB b s) 0|+|iteratedDeriv j (centeredCollarD D V s t d₀) 0|≤P^e*L/L^j ∧
    |iteratedDeriv j (centeredCollarV V s) 0|≤P^e/L^j
  retained_curvature : centeredCollarV V s 0=V s ∧ |centeredCollarV V s 0|≤P^e
  inverse : ∀ j k,j+k≤N → |mixedJet jInv j k (s,t)|≤P^e/L^j

theorem polynomial_conversion_of_prepared_germ
    (N ratePow sizePow minWidthPow constPow : ℕ) :
    ∃ e : ℕ, ∀ {a b D V : ℝ → ℝ} {jInv : Plane → ℝ}
      {s t d₀ ref y₀ z₀ P L ell w δ : ℝ},
      2≤P → 1≤L → 0<ell → L≤P^sizePow*ell → 0<w → (P^minWidthPow)⁻¹≤2*w →
      0≤δ → δ≤1 →
      |t|≤P^ratePow → |d₀-ref|≤P^ratePow*L →
      ContDiffAt ℝ ∞ a s → ContDiffAt ℝ ∞ b s → ContDiffAt ℝ ∞ D s → ContDiffAt ℝ ∞ V s →
      (∀ j,j≤N → |iteratedDeriv j (fun u => a u-ref*b u-y₀) s|≤P^constPow*L^2/ell^j ∧
        |iteratedDeriv j (fun u => b u-z₀) s|≤P^constPow*L/ell^j ∧
        |iteratedDeriv j (fun u => D u-ref) s|≤P^constPow*L/ell^j ∧
        |iteratedDeriv j V s|≤P^constPow/ell^j) →
      (∀ j k,j+k≤N → |mixedJet jInv j k (s,t)|≤P^constPow/(ell^j*(2*w)^k)) →
      |deriv (centeredCollarA a b D V s t d₀) 0-1|≤P^constPow*δ →
      |deriv (centeredCollarB b s) 0|≤1 → |centeredCollarD D V s t d₀ 0|≤P^constPow*δ →
      CenteredGermBounds a b D V jInv s t d₀ P L δ e N := by
  let e₀ := constPow+sizePow*N+minWidthPow*N
  let e := e₀+2*ratePow+3
  refine ⟨e,?_⟩
  intro a b D V J s t d₀ ref y₀ z₀ P L ell w δ hP hL hEll hLong hw hWidth hδ hδ₁ ht hD₀
    ha hb hd hv hSeeds hInv hLin hB' hTail
  let R := P^ratePow
  let C := P^e₀
  have hP₁ : 1≤P := by linarith
  have hP₀ : 0<P := by linarith
  have hR : 1≤R := one_le_pow₀ hP₁
  have hR₀ : 0≤R := by linarith
  have hp (j : ℕ) : 0<P^j := pow_pos hP₀ _
  have hL₀ : 0<L := by linarith
  have hC : 0≤C := (hp _).le
  have hW : (2*w)⁻¹≤P^minWidthPow := by
    have h := inv_anti₀ (inv_pos.mpr (hp minWidthPow)) hWidth
    rwa [inv_inv] at h
  have hLen : ell⁻¹≤P^sizePow*L⁻¹ := by
    apply (inv_le_iff_one_le_mul₀ hEll).2
    have hh : 1≤(P^sizePow*ell)/L := (one_le_div hL₀).2 hLong
    convert hh using 1 <;> simp [div_eq_mul_inv] <;> ring
  have prep {j k : ℕ} (hj : j≤N) (hk : k≤N) {D : ℝ} (hD : 0≤D) :
      P^constPow*D/(ell^j*(2*w)^k)≤C*D/L^j := by
    have hLe : (ell⁻¹)^j≤(P^sizePow)^j*(L⁻¹)^j := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hEll.le) hLen j
    have hSe : ((2*w)⁻¹)^k≤(P^minWidthPow)^k :=
      pow_le_pow_left₀ (by positivity) hW k
    have hSz : sizePow*j≤sizePow*N := Nat.mul_le_mul_left _ hj
    have hWz : minWidthPow*k≤minWidthPow*N := Nat.mul_le_mul_left _ hk
    calc
      _ = (P^constPow*D)*((ell⁻¹)^j*((2*w)⁻¹)^k) := by
        rw [div_eq_mul_inv,mul_inv,inv_pow,inv_pow]
      _ ≤ (P^constPow*D)*(((P^sizePow)^j*(L⁻¹)^j)*(P^minWidthPow)^k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hLe hSe (by positivity) (by positivity)) (by positivity)
      _ = P^(constPow+sizePow*j+minWidthPow*k)*D*(L⁻¹)^j := by
        rw [pow_add,pow_add,pow_mul,pow_mul]
        ring
      _ ≤ C*D*(L⁻¹)^j := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by dsimp [e₀]; omega)) hD) (by positivity)
      _ = _ := by rw [div_eq_mul_inv,inv_pow]
  have hC' : P^constPow≤P^e := pow_le_pow_right₀ hP₁ (by dsimp [e,e₀]; omega)
  have hExp : C≤P^e := pow_le_pow_right₀ hP₁ (by dsimp [e]; omega)
  have hFar : (1+2*R+R^2/2)*C≤P^e := by
    have hR₂ : R≤R^2 := by nlinarith only [mul_nonneg hR₀ (sub_nonneg.mpr hR)]
    have hOne : 1≤R^2 := hR.trans hR₂
    have hPoly : 1+2*R+R^2/2≤8*R^2 := by nlinarith only [hR₂,hOne]
    have h8 : (8:ℝ)≤P^3 := by
      simpa only [show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ (by norm_num) hP 3
    calc
      _ ≤ 8*R^2*C := mul_le_mul_of_nonneg_right hPoly hC
      _ ≤ P^3*R^2*C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (sq_nonneg _)) hC
      _ = _ := by dsimp [e,C,R]; rw [pow_add,pow_add,pow_mul]; ring
  have hFar' : (2+R)*C≤P^e := by
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [hR, sq_nonneg R]) hC).trans hFar
  have hUnit : 1+P^constPow*δ≤P^e := by
    have hc₁ : 1≤P^constPow := one_le_pow₀ hP₁
    have e₁ : constPow+1≤e := by dsimp [e,e₀]; omega
    calc
      _ ≤ 2*P^constPow := by linarith [mul_le_of_le_one_right (hp constPow).le hδ₁]
      _ ≤ P^(constPow+1) := by
        rw [pow_succ,mul_comm]
        exact mul_le_mul_of_nonneg_left hP (hp _).le
      _ ≤ _ := pow_le_pow_right₀ hP₁ e₁
  refine ⟨⟨by simp [centeredCollarA],by simp [centeredCollarB]⟩,
    ⟨hLin.trans (mul_le_mul_of_nonneg_right hC' hδ),hB',
      hTail.trans (mul_le_mul_of_nonneg_right hC' hδ),?_⟩,?_,?_,?_⟩
  · have h := abs_add (deriv (centeredCollarA a b D V s t d₀) 0-1) 1
    rw [sub_add_cancel,abs_one] at h
    exact h.trans ((add_le_add_right hLin _).trans_eq (add_comm _ _) |>.trans hUnit)
  · intro j hj hN
    obtain ⟨hA,hB,hD,hV⟩ := hSeeds j hN
    have hBnd {U : ℝ} (hU : 0≤U) : P^constPow*U/ell^j≤C*U/L^j := by
      simpa only [pow_zero,mul_one] using prep (j:=j) (k:=0) hN (Nat.zero_le _) hU
    obtain ⟨h₁,h₂,h₃⟩ := centered_seed_estimates_from_relative_amplitudes (by omega) hL hC hR₀
      (contDiffAt_infty.mp ha j) (contDiffAt_infty.mp hb j) (contDiffAt_infty.mp hd j) (contDiffAt_infty.mp hv j) ht hD₀
      (hA.trans (hBnd (sq_nonneg L))) (hB.trans (hBnd hL₀.le))
      (hD.trans (hBnd hL₀.le)) (hV.trans (by simpa only [mul_one] using hBnd (U:=1) zero_le_one))
    exact ⟨fun _ => h₁.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hFar (sq_nonneg L)) (pow_nonneg hL₀.le _)),
      h₂.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hFar' hL₀.le) (pow_nonneg hL₀.le _)),
      h₃.trans (div_le_div_of_nonneg_right hExp (pow_nonneg hL₀.le _))⟩
  · have h := (hSeeds 0 (Nat.zero_le _)).2.2.2
    refine ⟨by simp [centeredCollarV],?_⟩
    simpa only [centeredCollarV,add_zero,iteratedDeriv_zero,pow_zero,div_one] using
      (show |iteratedDeriv 0 V s|≤P^e from h.trans (by simpa only [pow_zero,div_one] using hC'))
  · intro j k hjk
    have h := prep (j:=j) (k:=k) (D:=1) (by omega) (by omega) zero_le_one
    simp only [mul_one] at h
    exact (hInv j k hjk).trans (h.trans (div_le_div_of_nonneg_right hExp (pow_nonneg hL₀.le _)))

end

end PaperI.CommonNullAssignment
