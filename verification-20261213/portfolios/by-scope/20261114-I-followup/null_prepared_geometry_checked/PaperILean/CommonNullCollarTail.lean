import PaperILean.CommonNullPreparedImage
import PaperILean.CommonNullPaths

/-! The small defect in the actual centered linear germ is retained at
each admitted collar point. The bound is uniform in its long length. -/

namespace PaperI.CommonNullAssignment

open Set Filter MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ParabolicCollar PaperI.ShortProjectionCaps

noncomputable section

theorem buffered_parabolic_slope_defect {P m δ M : ℝ} {C Cf : ℕ} {E : Set Plane}
    {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ} {p : Plane}
    (B : CertifiedBox P δ M C Cf E d v frame p) (hP : 2≤P) (hm : 1≤m) (hδ : 0≤δ)
    (hSmall : P^C*δ*(2*m)≤Real.log 2) (hSmall₃ : (P^C*δ)*m^3≤1/16)
    (hM : 4*m<M) {t : ℝ} (ht : |t|≤m) :
    let q := (p.1+d p*t+v p*t^2/2,p.2+t)
    q∈B.carrier ∧ |d p+v p*t-d q|≤(P^C*δ)*|t|^2+(P^C*δ)^2*|t|^3 := by
  dsimp only
  let h := P^C*δ
  have h₀ : 0≤h := by dsimp [h]; positivity
  obtain ⟨y,hy₀,hy,hBuf⟩ := B.signed_trajectory hP hm hδ hSmall B.mem_carrier hM B.buffer
  have hu : t∈window (2*m) := abs_le.mp (ht.trans (by linarith))
  have hdiff (q : Plane) (hq : q∈B.carrier) : DifferentiableAt ℝ d q :=
    ((B.small_rates q hq).1).differentiableAt (by norm_num)
  obtain ⟨hD,hY⟩ := characteristic_taylor h₀ hdiff
    (fun q hq => (B.small_rates q hq).2.1) (fun q hq => (B.small_rates q hq).2.2.1)
    (fun q hq => (B.small_rates q hq).2.2.2.2.2.1) hy t hu
  have hAtZero : point y p.2 0=p := by simp [point,hy₀]
  rw [hAtZero] at hD hY
  rw [hy₀] at hY
  let x := point y p.2 t
  let q : Plane := (p.1+d p*t+v p*t^2/2,p.2+t)
  let shift := q.1-x.1
  have hshift : |shift|≤h*|t|^3 := by
    change |p.1+d p*t+v p*t^2/2-y t|≤_
    rw [abs_sub_comm]
    exact hY
  have hBound : |shift|≤1/16 := hshift.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) ht 3) h₀).trans hSmall₃)
  have hMargin : |shift|<M-|t| := by linarith
  obtain ⟨hseg,hslope⟩ := horizontal_correction B.isOpen_carrier hMargin (hBuf t hu) hdiff
    (fun r hr => (B.small_rates r hr).2.2.2.1)
  have he : horizontal x shift 1=q := by
    apply Prod.ext
    · simp [horizontal,shift]
    · rfl
  rw [he] at hslope
  refine ⟨?_,?_⟩
  · change q∈B.carrier
    rw [← he]
    exact hseg 1 (by simp)
  have hD' : |d p+v p*t-d x|≤h*|t|^2 := by rwa [abs_sub_comm]
  have hh : |d x-d q|≤h^2*|t|^3 := by
    rw [abs_sub_comm]
    exact (hslope.trans (mul_le_mul_of_nonneg_left hshift h₀)).trans_eq (by ring)
  calc
    _ = |(d p+v p*t-d x)+(d x-d q)| := by rw [sub_add_sub_cancel]
    _ ≤ |d p+v p*t-d x|+|d x-d q| := abs_add ..
    _ ≤ _ := add_le_add hD' hh

end

end PaperI.CommonNullAssignment
