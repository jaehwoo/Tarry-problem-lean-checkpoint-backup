import PaperILean.Nov18CollarTail
import PaperILean.OriginalWideRibbonPowers
import PaperILean.VerticalRibbonVolumeAssembly

noncomputable section
namespace PaperI.SurfaceAssembly

open Set MeasureTheory CommonNullAssignment WideRibbon SurfaceExponentMargins CollarVolume
open scoped ENNReal BigOperators

/-- The actual cap tag and flux-collar tag have identical local short scale,
even for an unbounded horizontal cap. -/
theorem rounded_local_width {P t : ℝ} {b : ℕ} (hP : 2≤P) (ht : 1≤t) (hu : t≤P^b) :
    roundedDyadicScale t≤P^(b+1) := by
  have h := (roundedDyadicScale_lt_two_max t).le
  rw [max_eq_right ht] at h
  rw [pow_succ]
  exact h.trans ((mul_le_mul hP hu (by linarith) (by linarith)).trans_eq (mul_comm _ _))

/-- Transfer the original length estimate at fixed local width to assigned area. -/
theorem collar_assigned_area {k m : ℕ} (hk : 9≤k) (hm : 2≤m) (hmk : 2*m≤k)
    {P L W : ℝ} {c b : ℕ} (hP : 2≤P) (hL : 1≤L) (hW : 1≤W) (hu : W≤P^b) :
    P^c*L^(-CollarExponentMargins.beta k m) ≤ P^(c+b*(chi k+4))*(L*W)^(-((chi k:ℝ)+4)) := by
  let a := chi k+4
  have hpos : 0<L := by linarith
  have hwpos : 0<W := by linarith
  have hp : 0<P := by linarith
  have ha : (a:ℝ)=(chi k:ℝ)+4 := by simp [a]
  have hmargin := (collar_beta_formula_margin hk hm hmk).2
  change (chi k:ℝ)+4≤_ at hmargin
  have hpow : W^a ≤ P^(b*a) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hwpos.le hu _
  have he : P^c*L^(-((chi k:ℝ)+4)) = P^c*W^a*(L*W)^(-((chi k:ℝ)+4)) := by
    rw [←ha,Real.rpow_neg (mul_pos hpos hwpos).le,Real.rpow_neg hpos.le,
      Real.rpow_natCast,Real.rpow_natCast,mul_pow]
    field_simp
    ring
  calc
    _ ≤ P^c*L^(-((chi k:ℝ)+4)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hmargin)) (by positivity)
    _ = _ := he
    _ ≤ _ := by
      rw [show P^(c+b*(chi k+4))=P^c*P^(b*a) by exact pow_add _ _ _]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity : 0≤P^c)) (by positivity)

/-- The common assignment uses W≥1, hence K≤S exactly. -/
theorem assigned_aspect {L W : ℝ} (hW : 1≤W) (hLW : W≤L) (k : ℕ) :
    (L*W)^(-((chi k:ℝ)+4)) ≤
      (L*W)^(-(chi k:ℝ)-7/2)*(L/W)^(-(1/2:ℝ)) := by
  have hw : 0<W := by linarith
  have hl : 0<L := hw.trans_le hLW
  have ha : L/W≤L*W := (div_le_self hl.le hW).trans (le_mul_of_one_le_right hl.le hW)
  have hs := Real.rpow_le_rpow_of_nonpos (div_pos hl hw) ha (show -(1/2:ℝ)≤0 by norm_num)
  calc
    _ = (L*W)^(-(chi k:ℝ)-7/2)*(L*W)^(-(1/2:ℝ)) := by
      rw [←Real.rpow_add (mul_pos hl hw)]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- The dyadic coordinate area is independent of the assigned aspect. -/
theorem raw_area_bins {S w H w₀ H₀ : ℝ} (hw : 0≤w₀) (hH : 0≤H₀)
    (hwl : w₀≤w) (hhl : H₀≤H) (hwu : w<2*w₀) (hhu : H<2*H₀)
    (hs : S≤w*H) (hs' : w*H<4*S) : S≤4*(w₀*H₀) ∧ w₀*H₀≤4*S := by
  have l := mul_le_mul hwl hhl hH (hw.trans hwl)
  have u := mul_le_mul hwu.le hhu.le (hH.trans hhl) (by positivity : 0≤2*w₀)
  constructor <;> nlinarith only [hs,hs',l,u]

theorem vertical_area_margin {k m : ℕ} (hk : 10≤k) (hm : 2≤m) (hmk : 2*m≤k)
    (w : Bool) {L W : ℝ} (hW : 1≤W) (hLW : W≤L) :
    VerticalRibbon.verticalAreaAspectScale k m w L W≤(L*W)^(-((chi k:ℝ)+6)) := by
  have hL := hW.trans hLW
  have hS := one_le_mul_of_one_le_of_one_le hL hW
  have hK := (one_le_div (by linarith : 0<W)).mpr hLW
  obtain ⟨_,hg,hw,hga,hwa,_⟩ := surface_exponent_margins_stage.2.2 k m hk hm hmk
  cases w <;> simp only [VerticalRibbon.verticalAreaAspectScale,Bool.false_eq_true,if_false,if_true]
  all_goals
    apply (mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_le_one_of_one_le_of_nonpos hK (by linarith))).trans
    exact Real.rpow_le_rpow_of_exponent_le hS (by linarith)

end PaperI.SurfaceAssembly
