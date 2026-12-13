import PaperILean.CommonNullFlux
import PaperILean.ModerateCorridorPhysicalArea
import PaperILean.ParabolicCollarSource

/-! Fixed-frame ranges on a collar with actual flux length bounded by its
assigned long scale, from the rate identities on the actual admitted seed. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands
open PaperI.ModerateCorridor PaperI.ParabolicCollar PaperII.EndpointRangesWhole

noncomputable section

private theorem interval_difference {f f' : ℝ → ℝ} {a b s₀ s M : ℝ}
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hB : ∀ t ∈ Ioo a b, |f' t| ≤ M) (hs₀ : s₀ ∈ Ioo a b) (hs : s ∈ Ioo a b) :
    |f s - f s₀| ≤ M * |s-s₀| := by
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hf t ht).differentiableAt)
      (fun t ht => by simpa only [(hf t ht).deriv, Real.norm_eq_abs] using hB t ht)
      (convex_Ioo a b) hs₀ hs)

private theorem null_slope_deriv {γ : ℝ → Plane} {d v : Plane → ℝ} {s A ν : ℝ}
    (ha : HasDerivAt (fun t => (γ t).1) A s) (hb : HasDerivAt (fun t => (γ t).2) ν s)
    (hu : A-d (γ s)*ν=1) (hd : DifferentiableAt ℝ d (γ s))
    (hv : fderiv ℝ d (γ s) (d (γ s),1)=v (γ s)) :
    HasDerivAt (fun t => d (γ t)) (fderiv ℝ d (γ s) (1,0)+ν*v (γ s)) s := by
  have hγ : HasDerivAt γ (A,ν) s := by simpa using ha.prodMk hb
  have he : ((A,ν):Plane) = (1,0) + ν • (d (γ s),1) := by
    apply Prod.ext
    · simp [smul_eq_mul]
      linarith
    · simp [smul_eq_mul]
  have hh := hd.hasFDerivAt.comp_hasDerivAt s hγ
  rw [he,map_add,map_smul,hv,smul_eq_mul] at hh
  exact hh

theorem anchored_collar_ranges {γ : ℝ → Plane} {d v : Plane → ℝ}
    {a b s₀ s t B L : ℝ} {p : Plane} {A ν : ℝ → ℝ}
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hLength : b-a ≤ L) (ht : |t| ≤ L)
    (hs₀ : s₀ ∈ Ioo a b) (hs : s ∈ Ioo a b)
    (hseed : ∀ r ∈ Ioo a b, HasDerivAt (fun u => (γ u).1) (A r) r ∧
      HasDerivAt (fun u => (γ u).2) (ν r) r ∧ A r-d (γ r)*ν r=1 ∧ |ν r|≤1)
    (hfields : ∀ r ∈ Ioo a b, DifferentiableAt ℝ d (γ r) ∧
      fderiv ℝ d (γ r) (d (γ r),1)=v (γ r) ∧
      |fderiv ℝ d (γ r) (1,0)| ≤ B ∧ |v (γ r)| ≤ B)
    (hBridgeZ : |(γ s₀).2-p.2|≤L) (hBridgeD : |d (γ s₀)-d p|≤B*L)
    (hBridgeY : |(γ s₀).1-p.1-d p*((γ s₀).2-p.2)|≤B*L^2)
    (hSlope : |d (γ s)+v (γ s)*t-d (collarPoint γ d v ![s,t])| ≤ 1) :
    let q := collarPoint γ d v ![s,t]
    |q.2-p.2| ≤ 3*L ∧ |d q-d p| ≤ 5*B*L ∧
      |q.1-p.1-d p*(q.2-p.2)| ≤ 9*B*L^2 := by
  have hB₀ : 0 ≤ B := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hBL : 1 ≤ B*L := one_le_mul_of_one_le_of_one_le hB hL
  have hsep {r : ℝ} (hr : r ∈ Ioo a b) : |r-s₀| ≤ L := by
    have hh : |r-s₀| ≤ b-a := abs_le.mpr ⟨by linarith [hs₀.2,hr.1],by linarith [hs₀.1,hr.2]⟩
    exact hh.trans hLength
  have hDz (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt (fun u => d (γ u)) (fderiv ℝ d (γ r) (1,0)+ν r*v (γ r)) r := by
    obtain ⟨ha,hb,hu,_⟩ := hseed r hr
    obtain ⟨hd,hv,_,_⟩ := hfields r hr
    exact null_slope_deriv ha hb hu hd hv
  have hDzBound (r : ℝ) (hr : r ∈ Ioo a b) : |fderiv ℝ d (γ r) (1,0)+ν r*v (γ r)| ≤ 2*B := by
    obtain ⟨_,_,hu,hv⟩ := hfields r hr
    calc
      _ ≤ |fderiv ℝ d (γ r) (1,0)| + |ν r*v (γ r)| := abs_add ..
      _ ≤ B + 1 * B := by
        rw [abs_mul]
        exact add_le_add hu (mul_le_mul (hseed r hr).2.2.2 hv (abs_nonneg _) zero_le_one)
      _ = _ := by ring
  have hDr (r : ℝ) (hr : r ∈ Ioo a b) : |d (γ r)-d p| ≤ 3*B*L := by
    have hh := interval_difference hDz hDzBound hs₀ hr
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (hsep hr) (by positivity : 0 ≤ 2*B))
    have hn := abs_add (d (γ r)-d (γ s₀)) (d (γ s₀)-d p)
    rw [sub_add_sub_cancel] at hn
    linarith only [hn,hh',hBridgeD]
  have hZ : |(γ s).2-p.2| ≤ 2*L := by
    have hh := interval_difference (fun r hr => (hseed r hr).2.1)
      (fun r hr => (hseed r hr).2.2.2) hs₀ hs
    rw [one_mul] at hh
    have hTri := abs_add ((γ s).2-(γ s₀).2) ((γ s₀).2-p.2)
    rw [sub_add_sub_cancel] at hTri
    linarith only [hTri,hh.trans (hsep hs),hBridgeZ]
  let f (r : ℝ) := (γ r).1-p.1-d p*((γ r).2-p.2)
  have hf (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt f (1+(d (γ r)-d p)*ν r) r := by
    obtain ⟨ha,hb,he,_⟩ := hseed r hr
    have h := (ha.sub_const p.1).sub ((hb.sub_const p.2).const_mul (d p))
    convert h using 1
    linarith only [he]
  have hfB (r : ℝ) (hr : r ∈ Ioo a b) : |1+(d (γ r)-d p)*ν r| ≤ 4*B*L := by
    have hh : |(d (γ r)-d p)*ν r| ≤ (3*B*L)*1 := by
      rw [abs_mul]
      exact mul_le_mul (hDr r hr) (hseed r hr).2.2.2 (abs_nonneg _) (by positivity)
    have h := abs_add 1 ((d (γ r)-d p)*ν r)
    rw [abs_one] at h
    linarith only [h,hh,hBL]
  have hY : |f s| ≤ 5*B*L^2 := by
    have hf₀ : |f s₀| ≤ B*L^2 := hBridgeY
    have hh := (interval_difference hf hfB hs₀ hs).trans
      (mul_le_mul_of_nonneg_left (hsep hs) (by positivity : 0 ≤ 4*B*L))
    have hTri := abs_add (f s-f s₀) (f s₀)
    rw [sub_add_cancel] at hTri
    nlinarith only [hf₀,hh,hTri]
  dsimp only [collarPoint, collarMap, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hVt : |v (γ s)*t| ≤ B*L := by
    rw [abs_mul]
    exact mul_le_mul (hfields s hs).2.2.2 ht (abs_nonneg _) hB₀
  have hAdd := abs_add ((γ s).2-p.2) t
  have h1 : |(γ s).2+t-p.2| ≤ 3*L := by
    rw [show (γ s).2+t-p.2 = (γ s).2-p.2+t by ring]
    linarith only [hAdd,hZ,ht]
  refine ⟨h1,?_,?_⟩
  · let q := collarPoint γ d v ![s,t]
    change |d q-d p| ≤ _
    have hd : |d q-(d (γ s)+v (γ s)*t)| ≤ 1 := by
      rw [abs_sub_comm]
      exact hSlope
    have hKey : |d (γ s)+v (γ s)*t-d p| ≤ 4*B*L := by
      rw [show d (γ s)+v (γ s)*t-d p=(d (γ s)-d p)+(v (γ s)*t) by ring]
      linarith only [abs_add (d (γ s)-d p) (v (γ s)*t),hDr s hs,hVt]
    have hTri := abs_add (d q-(d (γ s)+v (γ s)*t)) (d (γ s)+v (γ s)*t-d p)
    rw [sub_add_sub_cancel] at hTri
    linarith only [hTri,hd,hKey,hBL]
  · rw [show (γ s).1+d (γ s)*t+v (γ s)*t^2/2-p.1-d p*((γ s).2+t-p.2) =
      f s+(d (γ s)-d p)*t+v (γ s)*t^2/2 by dsimp only [f]; ring]
    have ht₂ : t^2 ≤ L^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have hyt : |(d (γ s)-d p)*t| ≤ (3*B*L)*L := by
      rw [abs_mul]
      exact mul_le_mul (hDr s hs) ht (abs_nonneg _) (by positivity)
    have hyv : |v (γ s)*t^2/2| ≤ B*L^2/2 := by
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg t),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right (mul_le_mul (hfields s hs).2.2.2 ht₂ (sq_nonneg _) hB₀) (by norm_num)
    nlinarith only [abs_add (f s+(d (γ s)-d p)*t) (v (γ s)*t^2/2),
      abs_add (f s) ((d (γ s)-d p)*t),hY,hyt,hyv,mul_nonneg hB₀ (sq_nonneg L)]

/-- Compose the actual estimates in the frozen anchor shear with the original
fixed frame. The point-factor numerator uses joint `(η,f)` coordinates. -/
theorem fixed_collar_ranges {c d : Plane → ℝ} {fixed : Fin 6 → ℝ} {p q : Plane}
    {B L : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hF : |q.2-p.2| ≤ 3*L) (hD : |d q-d p| ≤ 5*B*L)
    (hY : |q.1-p.1-d p*(q.2-p.2)| ≤ 9*B*L^2)
    (hcomp : ∀ i, |fixedEndpointFrame fixed c d p i| ≤ B) :
    let g := fixedEndpointFrame fixed c d q
    |g 5| ≤ 4*B*L ∧ |g 3| ≤ 6*B*L ∧
      |g 4|+|g 4-g 3*g 5| ≤ 50*B^2*L^2 := by
  let g := fixedEndpointFrame fixed c d q
  let k := fixedEndpointFrame fixed c d p
  have hcoord := frame_coordinates fixed p q (c := c) (d := d)
  change g 5 = (q.2-p.2)+k 5 ∧ g 3 = (d q-d p)+k 3 ∧
    g 4 = (q.1-p.1-d p*(q.2-p.2))+k 4+k 3*(q.2-p.2) at hcoord
  have hB₀ : 0 ≤ B := by linarith
  have hL₀ : 0 ≤ L := by linarith
  have hBL : B ≤ B*L := le_mul_of_one_le_right hB₀ hL
  have hBL2 : B*L ≤ B*L^2 := by
    nlinarith only [mul_nonneg (mul_nonneg hB₀ hL₀) (sub_nonneg.mpr hL)]
  have hBL' : L ≤ B*L := le_mul_of_one_le_left hL₀ hB
  have h5 : |g 5| ≤ 4*B*L := by
    rw [hcoord.1]
    linarith only [abs_add (q.2-p.2) (k 5),hF,hcomp 5,hBL,hBL']
  have h3 : |g 3| ≤ 6*B*L := by
    rw [hcoord.2.1]
    linarith only [abs_add (d q-d p) (k 3),hD,hcomp 3,hBL]
  have h4 : |g 4| ≤ 13*B*L^2 := by
    rw [hcoord.2.2]
    have hC : |k 3*(q.2-p.2)| ≤ B*(3*L) := by
      rw [abs_mul]
      exact mul_le_mul (hcomp 3) hF (abs_nonneg _) hB₀
    nlinarith only [abs_add ((q.1-p.1-d p*(q.2-p.2))+k 4) (k 3*(q.2-p.2)),
      abs_add (q.1-p.1-d p*(q.2-p.2)) (k 4),hY,hcomp 4,hC,hBL,hBL2]
  have he : |g 3*g 5| ≤ (6*B*L)*(4*B*L) := by
    rw [abs_mul]
    exact mul_le_mul h3 h5 (abs_nonneg _) (by positivity)
  have hBL3 : B*L^2 ≤ B^2*L^2 := by
    have hh : B ≤ B^2 := by nlinarith only [mul_nonneg hB₀ (sub_nonneg.mpr hB)]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  refine ⟨h5,h3,?_⟩
  nlinarith only [abs_sub (g 4) (g 3*g 5),h4,he,hBL3]

/-- Endpoint and fixed-frame ranges along the actual collar. The initial
horizontal bridge is taken inside the original band, or starts at the seed
itself for an arc. The admissible collar estimates supply the slope defect. -/
theorem collar_ranges_from_bridge {γ : ℝ → Plane} {c d v : Plane → ℝ}
    {a b s₀ s t B L : ℝ} {p : Plane} {fixed : Fin 6 → ℝ} {A ν : ℝ → ℝ}
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hLength : b-a ≤ L) (ht : |t| ≤ L)
    (hs₀ : s₀ ∈ Ioo a b) (hs : s ∈ Ioo a b)
    (hseed : ∀ r ∈ Ioo a b, HasDerivAt (fun u => (γ u).1) (A r) r ∧
      HasDerivAt (fun u => (γ u).2) (ν r) r ∧ A r-d (γ r)*ν r=1 ∧ |ν r|≤1)
    (hfields : ∀ r ∈ Ioo a b, DifferentiableAt ℝ d (γ r) ∧
      fderiv ℝ d (γ r) (d (γ r),1)=v (γ r) ∧
      |fderiv ℝ d (γ r) (1,0)| ≤ B ∧ |v (γ r)| ≤ B)
    (hBridgeZ : (γ s₀).2=p.2) (hBridgeD : |d (γ s₀)-d p|≤B*L)
    (hBridgeY : |(γ s₀).1-p.1|≤L)
    (hSlope : |d (γ s)+v (γ s)*t-d (collarPoint γ d v ![s,t])| ≤ 1)
    (hcomp : ∀ i, |fixedEndpointFrame fixed c d p i| ≤ B) :
    let q := collarPoint γ d v ![s,t]
    let g := fixedEndpointFrame fixed c d q
    |g 5| ≤ 4*B*L ∧ |g 3| ≤ 6*B*L ∧
      |g 4|+|g 4-g 3*g 5| ≤ 50*B^2*L^2 := by
  have hBridgeZ' : |(γ s₀).2-p.2| ≤ L := by rw [hBridgeZ,sub_self,abs_zero]; linarith
  have hBridgeY' : |(γ s₀).1-p.1-d p*((γ s₀).2-p.2)| ≤ B*L^2 := by
    rw [hBridgeZ,sub_self,mul_zero,sub_zero]
    apply hBridgeY.trans
    have hsq : L≤L^2 := by nlinarith only [mul_nonneg (by linarith : 0≤L) (sub_nonneg.mpr hL)]
    exact hsq.trans (le_mul_of_one_le_left (sq_nonneg _) hB)
  obtain ⟨hf,hd,hy⟩ := anchored_collar_ranges hB hL hLength ht hs₀ hs hseed hfields
    hBridgeZ' hBridgeD hBridgeY' hSlope
  exact fixed_collar_ranges hB hL hf hd hy hcomp

/-- The ratio from I1070 with the real, fixed-frame physical area in the
denominator. The separately retained shear lives in an interval of length
`12*B*L`. The positive lower bound on the good area is used in the ratio. -/
theorem collar_candidate_area {c d : Plane → ℝ} {fixed : Fin 6 → ℝ} {K G : Set Plane}
    {B L A : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L) (hA : 0 < A)
    (hGm : MeasurableSet G) (hGa : A⁻¹*L ≤ volume.real G)
    (hRanges : ∀ q ∈ K, let g := fixedEndpointFrame fixed c d q
      |g 5| ≤ 4*B*L ∧ |g 3| ≤ 6*B*L ∧
        |g 4|+|g 4-g 3*g 5| ≤ 50*B^2*L^2) :
    let Eη := Icc (-(50*B^2*L^2)) (50*B^2*L^2) ×ˢ Icc (-(4*B*L)) (4*B*L)
    fixedEndpointProjection fixed c d '' K ⊆ Eη ∧
    (∀ q ∈ K, fixedEndpointFrame fixed c d q 3 ∈ Icc (-(6*B*L)) (6*B*L)) ∧
    MeasurableSet (physicalFixedProjection fixed c d '' G) ∧
    (0 < A⁻¹*L ∧ A⁻¹*L ≤ volume.real (physicalFixedProjection fixed c d '' G)) ∧
    volume.real Eη / (A⁻¹*L) ≤ 800*A*B^3*L^2 := by
  dsimp only
  have hB₀ : 0 ≤ B := by linarith
  have hL₀ : 0 ≤ L := by linarith
  obtain ⟨hM,hVol⟩ := physical_fixed_area fixed c d hGm
  have hV : volume.real (physicalFixedProjection fixed c d '' G) = volume.real G := by
    simpa only [measureReal_def] using congrArg ENNReal.toReal hVol
  refine ⟨?_,?_,hM,⟨by positivity,hV.symm ▸ hGa⟩,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    obtain ⟨hf,_,he⟩ := hRanges q hq
    change (fixedEndpointFrame fixed c d q 4 -
      fixedEndpointFrame fixed c d q 3 * fixedEndpointFrame fixed c d q 5,
      fixedEndpointFrame fixed c d q 5) ∈ _
    exact ⟨abs_le.mp (by linarith only [he, abs_nonneg (fixedEndpointFrame fixed c d q 4)]),abs_le.mp hf⟩
  · intro q hq
    exact abs_le.mp (hRanges q hq).2.1
  · simp only [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
    let U := 50*B^2*L^2
    let V := 4*B*L
    change (ENNReal.ofReal (U - -U)*ENNReal.ofReal (V - -V)).toReal / (A⁻¹*L) ≤ _
    have hU : 0 ≤ U - -U := by
      rw [sub_neg_eq_add]
      dsimp [U]
      positivity
    have hV : 0 ≤ V - -V := by
      rw [sub_neg_eq_add]
      dsimp [V]
      positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hU, ENNReal.toReal_ofReal hV]
    dsimp [U,V]
    apply le_of_eq
    field_simp
    ring

end

end PaperI.CommonNullAssignment
