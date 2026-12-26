import AnchorWide

/-! II5145, II5172. No fixed-anchor surface or regular estimates are
assumed for this range of the actual coarse shapes and original selection. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.RegularSectionDifferential PaperI.OriginalNets
open PaperI.MainAssemblyDecember PaperI.GlobalChart PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.Anchors

variable {k : ℕ} {p Ap Bp Cnet : ℝ}
def WideUniform (D : Family k p Ap Bp Cnet) (loss U V : ℝ) (a : ℕ) : Prop :=
  ∀ (K : Set PhysicalSpace) (hK : IsCompact K), ∃ C B : ℝ, 2 ≤ C ∧ 0 ≤ B ∧ ∀ R : ℝ, ∀ hR : 2 ≤ R,
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      ∀ d : CoarseShapeIndex L hL,
        let J := fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX
        let sel := fun (T : ℝ) (F : CoefficientSpace k) (j : ↥J) =>
          CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam F T ⟨d,j.val⟩
        let vol := fun j : ↥J => |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|
        ∀ T : ℝ, 1 ≤ T → (C*T)^(-(a:ℝ)) ≤ d.val 0 → ∀ sub : CoefficientSpace k → ↥J → Prop,
          (∀ F ∈ coefficientAnnulus k R, ∀ j, sub F j → sel T F j) →
          Estimate vol sub (coefficientAnnulus k R) p
            (B*T^U*(sourceLogScale 2 R)^V*(d.val 1)^(-loss))


theorem actual_wide (k a : ℕ) (hk : 4 ≤ k) (hk' : k ≤ 13) (p η : ℝ)
    (hp : (chi k : ℝ)+3 < p) (hη : 0 < η)
    (hs : (1+η)*(p-1) < surfaceExponent k)
    (hr : 5 ≤ k → (1+η)*(p-1) < regularExponent k) :
    ∃ U V : ℝ, ∀ {Ap Bp Cnet : ℝ} (D : Family k p Ap Bp Cnet),
      WideUniform D (middleLoss k ((1+η)*(p-1))) U V a := by
  obtain ⟨C₀,m,n,h₀,h⟩ := wide k a hk hk' p η hp hη hs hr
  have hp1 := (physical_powers k p η hp hη hs).1
  refine ⟨((m+n:ℕ):ℝ),3*(p-1)+(n:ℝ),?_⟩
  intro Ap Bp Cnet D K hK
  obtain ⟨C,W,hC,hW,prep⟩ := source_prepared_uniform_data D K hK
  obtain ⟨B,hB,hb⟩ := radius_uniform hp1 m n h₀.le hC hW.le
    (D.hc_len K hK) (D.len_le K hK)
  refine ⟨C,B,hC,hB,?_⟩
  intro R hR L hL θ lam hlam ρ γ hγ N X hX d J sel v T hT hw sub hsub
  obtain ⟨hd,hd1,q,g,A,hf,hpack,hstop⟩ := prep R hR d
  have hP : 2 ≤ C*T := hC.trans (le_mul_of_one_le_right (by linarith) hT)
  have hlog := sourceLogScale_pos 2 R le_rfl hR
  have hΛ : 0 ≤ W * (sourceLogScale 2 R)^3 := by positivity
  have hsel : ∀ j, MeasurableSet {F | sel T F j} := fun j =>
    measurableSet_coarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam T ⟨d,j.val⟩
  let center := fun j : ↥J => coarseIndexCenter L θ hL γ ⟨d,j.val⟩
  let frame := fun j : ↥J => (coarseIndexFrame L θ hL ⟨d,j.val⟩).val
  have hd₂ := (coarseDyadicShapes_admissible L hL d.val d.property).2.2 1
  have he := h _ _ _ _ hP hΛ (hL.trans_le hd) hd1 hd₂.1 hd₂.2.2 hw center frame (sel T)
    _ (measurableSet_coefficientAnnulus k R) hsel q g A hf hpack (hstop T hT) sub hsub
  intro b hnb
  refine (he b hnb).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_right (hb hT hR hd hd1) (Real.rpow_nonneg hd₂.1.le _)
  · exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Real.rpow_nonneg (hnb j) _) (Real.rpow_nonneg (abs_nonneg _) _)

#print axioms actual_wide
end PaperII.Anchors
