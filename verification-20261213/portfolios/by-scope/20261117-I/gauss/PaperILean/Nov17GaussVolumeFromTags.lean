import PaperILean.GaussScaleConversion
import PaperILean.VerticalRibbonMajorityVolume

noncomputable section

namespace PaperI.GaussVolume

open MeasureTheory Set OrderMIncidence
open GaussScaleConversion
open scoped ENNReal

private theorem estimate_with_half_area (n C : ℕ) {P K U r : ℝ}
    (hP : 2≤P) (hK : 0<K) (hU : 0≤U)
    (hn : (n:ℝ)≤P^C*K^r) {a₀ : ℝ≥0∞} (ha₀ : a₀≠0) (haTop : a₀≠∞) :
    (n:ℝ≥0∞)*(ENNReal.ofReal (P^C*(U*K))*a₀/(a₀/2)) ≤
      ENNReal.ofReal (P^(2*C+1)*(U*K^(r+1))) := by
  have hP0 : 0≤P := by linarith
  have hhalf := (ENNReal.half_pos ha₀).ne'
  have hhalfTop := (ENNReal.div_lt_top haTop (by norm_num : (2:ℝ≥0∞)≠0)).ne
  have hz : a₀=2*(a₀/2) := by rw [two_mul, ENNReal.add_halves]
  have hdiv (M : ℝ≥0∞) : M*a₀/(a₀/2) = M*2 :=
    (congrArg (fun z => M*z/(a₀/2)) hz).trans (by
      rw [← mul_assoc, ENNReal.mul_div_cancel_right hhalf hhalfTop])
  rw [hdiv]
  have ho : (n:ℝ≥0∞)≤ENNReal.ofReal (P^C*K^r) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hn
  have hCu : 0≤P^C*(U*K) := by positivity
  have hCr : 0≤P^C*K^r := by positivity
  calc
    _ ≤ ENNReal.ofReal (P^C*K^r)*(ENNReal.ofReal (P^C*(U*K))*2) :=
      mul_le_mul_right' ho _
    _ = ENNReal.ofReal ((P^C*K^r)*(P^C*(U*K)*2)) := by
      rw [ENNReal.ofReal_mul hCr, ENNReal.ofReal_mul hCu]
      simp
    _ ≤ ENNReal.ofReal (P^(2*C+1)*(U*K^(r+1))) := by
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_add hK, Real.rpow_one, pow_succ, two_mul, pow_add]
      calc
        _ = (P^C*P^C*(U*(K^r*K)))*2 := by ring
        _ ≤ (P^C*P^C*(U*(K^r*K)))*P := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = _ := by ring

/-- The ordinary and weighted coefficient-volume estimates once supplied
with the actual tagged incidence measures and original good endpoints. -/
theorem gauss_majority_volume_of_fixed_tag_mass
    {ιg ιw : Type} [Fintype ιg] [Fintype ιw] {k m : ℕ}
    (hk : 6≤k) (hm : 2≤m) (hmk : 2*m≤k) {P L W : ℝ}
    (hP : 2≤P) (hW : 1≤W) (hLW : W≤L) (C : ℕ)
    (E : Set (CoefficientSpace k)) (J : Set (PhysicalCoordinates k))
    (a₀ : ℝ≥0∞) (ha₀ : a₀≠0) (haTop : a₀≠∞)
    (hgood : ∀ F∈E, a₀≤(volume : Measure Center) {v | (F,v)∈J})
    (TagG : ιg → Set (PhysicalCoordinates k)) (TagW : ιw → Set (PhysicalCoordinates k))
    (hcover : J⊆(⋃ i,TagG i)∪(⋃ i,TagW i)) :
    let K := L/W
    let Ug := L^(-G k m+(k:ℝ))*W^(-G k m+(k:ℝ)*((k:ℝ)+1))
    let Uw := L^(-G k m-Delta k m+2*(k:ℝ))*W^(-G k m+Delta k m+(k:ℝ)^2)
    (Fintype.card ιg:ℝ)≤P^C*K^(k:ℝ) →
    (Fintype.card ιw:ℝ)≤P^C*K^(2*(k:ℝ)) →
    (∀ i, volume (TagG i)≤ENNReal.ofReal (P^C*(Ug*K))*a₀) →
    (∀ i, volume (TagW i)≤ENNReal.ofReal (P^C*(Uw*K))*a₀) →
    let Eg := E∩{F | a₀/2≤(volume : Measure Center) {v | (F,v)∈J∩⋃ i,TagG i}}
    let Ew := E∩{F | a₀/2≤(volume : Measure Center) {v | (F,v)∈J∩⋃ i,TagW i}}
    Eg∪Ew=E ∧
      volume Eg≤ENNReal.ofReal (P^(2*C+1)*((L*W)^(-beta k m)*K^(-gammaGrid k))) ∧
      volume Ew≤ENNReal.ofReal (P^(2*C+1)*((L*W)^(-beta k m)*K^(-gammaWeighted k m))) := by
  intro K Ug Uw hG hWtag hmg hmw
  have hL0 : 0<L := by linarith
  have hW0 : 0<W := by linarith
  have hK : 0<K := div_pos hL0 hW0
  have hg0 : 0≤Ug := by dsimp [Ug]; positivity
  have hw0 : 0≤Uw := by dsimp [Uw]; positivity
  intro Eg Ew
  -- The exact majority predicates are fixed in the public type.
  obtain ⟨hEq,hEG,hEW⟩ := PaperI.WideRibbon.two_chart_fixed_tag_volume_outer E J a₀ ha₀ haTop
    hgood TagG TagW hcover _ _ hmg hmw
  have hconv := gauss_scale_conversion_stage k m hk hm hmk L W hW hLW
  refine ⟨hEq,?_,?_⟩
  · exact (hEG.trans (estimate_with_half_area _ _ hP hK hg0 hG ha₀ haTop)).trans_eq
      (congrArg (fun x : ℝ => ENNReal.ofReal (P^(2*C+1)*x)) hconv.2.1)
  · exact (hEW.trans (estimate_with_half_area _ _ hP hK hw0 hWtag ha₀ haTop)).trans_eq
      (congrArg (fun x : ℝ => ENNReal.ofReal (P^(2*C+1)*x)) hconv.2.2)

/-- The ordinary and weighted coefficient-volume estimates once supplied
with the actual tagged incidence measures and original good endpoints. -/
theorem gauss_volume_of_fixed_tag_mass
    {ιg ιw : Type} [Fintype ιg] [Fintype ιw] {k m : ℕ}
    (hk : 6≤k) (hm : 2≤m) (hmk : 2*m≤k) {P L W : ℝ}
    (hP : 2≤P) (hW : 1≤W) (hLW : W≤L) (C : ℕ)
    (E : Set (CoefficientSpace k)) (J : Set (PhysicalCoordinates k))
    (a₀ : ℝ≥0∞) (ha₀ : a₀≠0) (haTop : a₀≠∞)
    (hgood : ∀ F∈E, a₀≤(volume : Measure Center) {v | (F,v)∈J})
    (TagG : ιg → Set (PhysicalCoordinates k)) (TagW : ιw → Set (PhysicalCoordinates k))
    (hcover : J⊆(⋃ i,TagG i)∪(⋃ i,TagW i)) :
    let K := L/W
    let Ug := L^(-G k m+(k:ℝ))*W^(-G k m+(k:ℝ)*((k:ℝ)+1))
    let Uw := L^(-G k m-Delta k m+2*(k:ℝ))*W^(-G k m+Delta k m+(k:ℝ)^2)
    (Fintype.card ιg:ℝ)≤P^C*K^(k:ℝ) →
    (Fintype.card ιw:ℝ)≤P^C*K^(2*(k:ℝ)) →
    (∀ i, volume (TagG i)≤ENNReal.ofReal (P^C*(Ug*K))*a₀) →
    (∀ i, volume (TagW i)≤ENNReal.ofReal (P^C*(Uw*K))*a₀) →
    ∃ Eg Ew : Set (CoefficientSpace k), Eg∪Ew=E ∧
      volume Eg≤ENNReal.ofReal (P^(2*C+1)*((L*W)^(-beta k m)*K^(-gammaGrid k))) ∧
      volume Ew≤ENNReal.ofReal (P^(2*C+1)*((L*W)^(-beta k m)*K^(-gammaWeighted k m))) := by
  intro K Ug Uw hg hw hmg hmw
  exact ⟨_,_,gauss_majority_volume_of_fixed_tag_mass hk hm hmk hP hW hLW C E J a₀ ha₀ haTop
    hgood TagG TagW hcover hg hw hmg hmw⟩

end PaperI.GaussVolume
