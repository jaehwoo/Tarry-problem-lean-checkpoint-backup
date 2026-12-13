import PaperILean.Nov18CommonRibbonCertificate
import PaperILean.Nov18RibbonScaleTransfer
import PaperILean.OriginalWideRibbonGeometryRanges

noncomputable section
namespace PaperI.CommonTail
open Set MeasureTheory WideRibbon OrderMIncidence ModerateCorridor CommonNullAssignment
open scoped ENNReal

/-- Coordinate area on the literal ribbon and the product of its assigned dyadic tag. -/
theorem original_ribbon_coordinate_area {ι : Type} [DecidableEq ι]
    {k N e rate comp fs fd : ℕ} {F : CoefficientSpace k} {P Λ U B : ℝ}
    {E : Set BoundedCharacteristic.Plane} {c d v : BoundedCharacteristic.Plane → ℝ}
    {retain : BoundedCharacteristic.Plane → Prop} {labels : Finset ι} {rep : ι → BoundedCharacteristic.Plane}
    {fixed : ι → Fin 6 → ℝ} {route : CertificateRoute} {tag : ℝ × ℝ}
    (Q : OriginalRibbonBandResult F P Λ U B N e rate comp fs fd E c d v retain labels rep fixed route tag) :
    Q.scale.S≤Q.w*(Q.b-Q.a) ∧ Q.w*(Q.b-Q.a)<4*Q.scale.S :=
  Q.certificate.original.assigned_area

theorem wide_candidate_bin {P w H w₀ H₀ : ℝ} {rt cp : ℕ}
    (hP : 2≤P) (hH : 0≤H) (hw₀ : 0≤w₀) (hH₀ : 0≤H₀)
    (hw' : w≤2*w₀) (hH' : H≤2*H₀) :
    wideCandidateWindow P w H rt cp ⊆
      wideCandidateWindow P w₀ H₀ (max rt cp+2) (max rt cp+2) := by
  let r := max rt cp
  have h0 : 0≤P := by linarith
  have hA : 0≤P^r := pow_nonneg h0 _
  have hPow : 4≤P^2 := by nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) hP]
  have hg : 4*P^r≤P^(r+2) := by
    rw [pow_add,mul_comm 4]
    exact mul_le_mul_of_nonneg_left hPow hA
  have hA' : 0≤P^(r+2) := pow_nonneg h0 _
  have h1 : (P^r)*2*H ≤ (P^(r+2))*2*H₀ := by
    calc
      _ ≤ P^r*2*(2*H₀) := mul_le_mul_of_nonneg_left hH' (by positivity)
      _ ≤ (P^(r+2))*2*H₀ := by
        have h := mul_le_mul_of_nonneg_right hg hH₀
        nlinarith only [h,mul_nonneg hA' hH₀]
  have h2 : 30*(P^r)^2*(3*w*H)*H ≤ 30*(P^(r+2))^2*(3*w₀*H₀)*H₀ := by
    calc
      _ ≤ 30*(P^r)^2*(3*(2*w₀)*(2*H₀))*(2*H₀) := by gcongr
      _ ≤ 30*(4*P^r)^2*(3*w₀*H₀)*H₀ := by
        nlinarith only [show 0≤(P^r)^2*w₀*H₀^2 by positivity]
      _ ≤ _ := by gcongr
  rintro y ⟨q,hq,rfl⟩
  refine ⟨q,?_,rfl⟩
  simp only [candidateBox,mem_prod,mem_Icc,max_self] at hq ⊢
  change _ ∧ _ at hq
  exact ⟨⟨(neg_le_neg h2).trans hq.1.1,hq.1.2.trans h2⟩,
    ⟨by linarith only [hq.2.1,h1],hq.2.2.trans h1⟩⟩

theorem wide_good_bin {P w H w₀ H₀ : ℝ} (e : ℕ)
    (hP : 0≤P) (hw₀ : 0≤w₀) (hH₀ : 0≤H₀) (hw : w₀≤w) (hH : H₀≤H) :
    wideOriginalGoodArea P w₀ H₀ e ≤ wideOriginalGoodArea P w H e := by
  unfold wideOriginalGoodArea
  apply ENNReal.ofReal_le_ofReal
  have : 0≤w := hw₀.trans hw
  gcongr

end PaperI.CommonTail
