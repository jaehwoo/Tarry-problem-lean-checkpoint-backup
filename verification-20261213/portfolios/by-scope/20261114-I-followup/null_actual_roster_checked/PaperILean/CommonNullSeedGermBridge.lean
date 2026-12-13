import PaperILean.CommonNullGermBounds
import PaperILean.CommonNullCapPreparedGerm

/-! The actual collar derivative and the original local box bounds
supply the small error in the centered, unrounded germ. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open scoped ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.ParabolicCollar PaperI.Preparation

noncomputable section

private theorem bounded_transverse_error {P δ m t : ℝ} {r k : ℕ}
    (hP : 2≤P) (hδ : 0≤δ) (hδ₁ : δ≤1) (hm : m≤P^k) (ht : |t|≤m) :
    let H := P^r*δ
    let Q := P^(2*r+3*k+2)
    (H*|t|+H*|t|^2≤Q*δ) ∧ (H*|t|^2+H^2*|t|^3≤Q*δ) := by
  dsimp only
  let U := P^r
  let W := P^k
  let H := U*δ
  let Q := P^(2*r+3*k+2)
  have hU : 1≤U := one_le_pow₀ (by linarith)
  have hW : 1≤W := one_le_pow₀ (by linarith)
  have hU₀ : 0≤U := by linarith
  have hW₀ : 0≤W := by linarith
  have hH : 0≤H := mul_nonneg hU₀ hδ
  have hUU : U≤U^2 := by nlinarith only [hU,mul_nonneg hU₀ (sub_nonneg.mpr hU)]
  have hWW : W≤W^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hW (show 1≤3 by omega)
  have hW₂ : W^2≤W^3 := pow_le_pow_right₀ hW (by omega)
  have hT : |t|≤W := ht.trans hm
  have hT₂ : |t|^2≤W^3 := (pow_le_pow_left₀ (abs_nonneg t) hT 2).trans hW₂
  have hT₃ : |t|^3≤W^3 := pow_le_pow_left₀ (abs_nonneg t) hT 3
  have hH' : H≤U^2*δ := mul_le_mul_of_nonneg_right hUU hδ
  have hH₂ : H^2≤U^2*δ := by
    dsimp [H]
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg U)
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
  have h₁ : H*|t|≤U^2*δ*W^3 :=
    mul_le_mul hH' (hT.trans hWW) (abs_nonneg _) (by positivity)
  have h₂ : H*|t|^2≤U^2*δ*W^3 :=
    mul_le_mul hH' hT₂ (sq_nonneg _) (by positivity)
  have h₃ : H^2*|t|^3≤U^2*δ*W^3 :=
    mul_le_mul hH₂ hT₃ (by positivity) (by positivity)
  have hQ : U^2*δ*W^3+U^2*δ*W^3≤Q*δ := by
    calc
      _ = 2*(U^2*W^3)*δ := by ring
      _ ≤ P^2*(U^2*W^3)*δ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by nlinarith : (2:ℝ)≤P^2) (by positivity)) hδ
      _ = _ := by dsimp [Q,U,W]; rw [pow_add,pow_add,pow_mul,pow_mul]; ring
  exact ⟨(add_le_add h₁ h₂).trans hQ,(add_le_add h₂ h₃).trans hQ⟩

theorem actual_centered_collar_first_jet {γ : ℝ → Plane} {d v : Plane → ℝ}
    {P δ M m s t A ν : ℝ} {ratePow framePow mPow : ℕ} {E : Set Plane}
    {frame : Plane → Fin 6 → ℝ}
    (B : CertifiedBox P δ M ratePow framePow E d v frame (γ s))
    (hP : 2≤P) (hm : 1≤m) (hmp : m≤P^mPow) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hM : 4*m<M) (hSmall : P^ratePow*δ*(2*m)≤Real.log 2) (hSmall₃ : P^ratePow*δ*m^3≤1/16)
    (ht : |t|≤m)
    (ha : HasDerivAt (fun r => (γ r).1) A s) (hb : HasDerivAt (fun r => (γ r).2) ν s)
    (hUnit : A-d (γ s)*ν=1) (hν : |ν|≤1) :
    let a := fun r => (γ r).1
    let b := fun r => (γ r).2
    let D := d ∘ γ
    let V := v ∘ γ
    let d₀ := d (parabolicEval γ d v (s,t))
    let e := 2*ratePow+3*mPow+3
    |deriv (centeredCollarA a b D V s t d₀) 0-1|≤P^e*δ ∧
      |deriv (centeredCollarB b s) 0|≤1 ∧ |centeredCollarD D V s t d₀ 0|≤P^e*δ := by
  dsimp only
  let p := γ s
  let u := fderiv ℝ d p (1,0)
  let V' := fderiv ℝ v p (1,0)+ν*fderiv ℝ v p (d p,1)
  let d₀ := d (parabolicEval γ d v (s,t))
  let q := 2*ratePow+3*mPow+2
  let H := P^ratePow*δ
  have hP₀ : 0≤P := by linarith
  have hH : 0≤H := by dsimp [H]; positivity
  obtain ⟨hD,hV,hDZ,hY,hVY,hVZ,_⟩ := B.small_rates p B.mem_carrier
  have hγ : HasDerivAt γ (A,ν) s := by simpa only [Prod.mk.eta] using ha.prodMk hb
  have hvec : ((A,ν):Plane)=(1,0)+ν • (d p,1) := by
    apply Prod.ext
    · simp [smul_eq_mul]
      change A-d p*ν=1 at hUnit
      linarith only [hUnit]
    · simp [smul_eq_mul]
  have hD' : HasDerivAt (d ∘ γ) (u+ν*v p) s := by
    have hh := (hD.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hγ
    change HasDerivAt (d ∘ γ) (fderiv ℝ d p (A,ν)) s at hh
    rw [hvec,map_add,map_smul,smul_eq_mul,hDZ] at hh
    exact hh
  have hV' : HasDerivAt (v ∘ γ) V' s := by
    have hh := hV.hasFDerivAt.comp_hasDerivAt s hγ
    change HasDerivAt (v ∘ γ) (fderiv ℝ v p (A,ν)) s at hh
    rw [hvec,map_add,map_smul,smul_eq_mul] at hh
    exact hh
  have hV'B : |V'|≤2*H := by
    have hh := abs_add (fderiv ℝ v p (1,0)) (ν*fderiv ℝ v p (d p,1))
    have h₁ : |ν*fderiv ℝ v p (d p,1)|≤H := by
      rw [abs_mul]
      exact (mul_le_mul hν hVZ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    change |fderiv ℝ v p (1,0)|≤H at hVY
    change |fderiv ℝ v p (1,0)+ν*fderiv ℝ v p (d p,1)|≤2*H
    linarith only [hh,hVY,h₁]
  have h₁ : |u*t|≤H*|t| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hY (abs_nonneg _)
  have h₂ : |V'*t^2/2|≤H*|t|^2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_pow]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hV'B (sq_nonneg _)) (by norm_num)).trans_eq (by ring)
  obtain ⟨hQ₁,hQ₂⟩ := bounded_transverse_error (r:=ratePow) hP hδ hδ₁ hmp ht
  have hErr : |u*t+V'*t^2/2|≤P^q*δ := (abs_add ..).trans ((add_le_add h₁ h₂).trans hQ₁)
  have hTail := (buffered_parabolic_slope_defect B hP hm hδ hSmall hSmall₃ hM ht).2
  have hTail' : |d p+v p*t-d₀|≤H*|t|^2+H^2*|t|^3 := hTail
  obtain ⟨_,_,hB,hA,hD,_⟩ := centered_collar_linear_part ha hb hD' hV' hUnit rfl hν hErr (hTail'.trans hQ₂)
  have hQ : 2*P^q≤P^(2*ratePow+3*mPow+3) := by
    change 2*P^q≤P^(q+1)
    rw [pow_succ P q,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hP (pow_nonneg hP₀ _)
  exact ⟨hA.trans (mul_le_mul_of_nonneg_right hQ hδ),hB ▸ hν,
    hD.trans (mul_le_mul_of_nonneg_right (by linarith [pow_nonneg hP₀ q]) hδ)⟩

end

end PaperI.CommonNullAssignment
