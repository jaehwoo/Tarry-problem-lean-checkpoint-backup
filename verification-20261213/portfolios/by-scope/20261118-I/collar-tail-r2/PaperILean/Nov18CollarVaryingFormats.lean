import PaperILean.Nov18CollarTail

noncomputable section
namespace PaperI.CollarVolume

open Set MeasureTheory OrderMIncidence OriginalHaarWindowMeasures CommonNullAssignment
open scoped ENNReal BigOperators

/-- The actual cap or flux witnesses may have different finite-format and
preparation exponents at different labelled phases. An upper bound on those
four integers suffices. The certificate and its measured good set are kept. -/
theorem original_collar_volume_bounded_budgets {k : ℕ} (hk : 9≤k)
    (z rate u pp sp ws wd wc : ℕ)
    (hCell : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (hH : PublishedSemialgebraicHardtTriviality) (hQQE : PublishedQuantitativeRealQE) :
    ∃ defect loss : ℕ, ∀ m : ℕ, 2≤m → m≤k/2 →
      ∀ {ι : Type} [DecidableEq ι] {P L δ : ℝ}, 2≤P → 1≤L → δ≤(P^defect)⁻¹ →
      ∀ (anchor : Fin 6→ℝ) (E W : Set (CoefficientSpace k)) (A : Finset (MvPolynomial (MonomialIndex k) ℝ)),
      (∀ F∈E, ∃ e≤z, ∃ es≤z, ∃ fs≤z, ∃ fd≤z,
        Nonempty (OriginalCollarPhase (ι:=ι) m F anchor P L δ e es rate fs fd u pp sp)) →
      MeasurableSet W → (∀ F∈E, originalUpperCoefficientPullback F anchor∈W) →
      A.card≤ws → (∀ Q∈A, Q.totalDegree≤wd) → PolynomialSignDetermined A W →
      (∀ F∈W, coefficientEuclideanNorm F≤P^(wc:ℝ)) →
      (∀ F∈W, P^(-(wc:ℝ))≤originalHaarPhysicalLeastSingularValue .H3 F) →
      volume E ≤ ENNReal.ofReal (P^loss*L^(-CollarExponentMargins.beta k m)) ∧
      CollarExponentMargins.beta k m =
        SurfaceExponentMargins.scalarH (k-m+2) + CollarExponentMargins.chiR k -
        CollarExponentMargins.chiR (k-m+2) - 6*(k:ℝ)-2 ∧
      CollarExponentMargins.chiR k+4 ≤ CollarExponentMargins.beta k m := by
  classical
  let I := Fin (z+1) × Fin (z+1) × Fin (z+1) × Fin (z+1)
  have bound (i : I) := original_collar_volume_all_orders hk i.1 i.2.1 rate i.2.2.1 i.2.2.2
    u pp sp ws wd wc hCell hPath hHardt hQE hNash hPiece hH hQQE
  choose d c H using bound
  obtain ⟨a,ha⟩ := uniform_constant_le_power (Fintype.card I)
  let defect := ∑ i : I,d i
  let loss := ∑ i : I,c i
  refine ⟨defect,a+loss,?_⟩
  intro m hm hmk ι _ P L δ hP hL hδ anchor E W A hX hW hWin hNum hDeg hSign hNorm hPivot
  let S (i : I) : Set (CoefficientSpace k) := {F | F∈E ∧ Nonempty
    (OriginalCollarPhase (ι:=ι) m F anchor P L δ i.1 i.2.1 rate i.2.2.1 i.2.2.2 u pp sp)}
  have hcover : E⊆⋃ i : I,S i := by
    intro F hF
    obtain ⟨e,he,es,hes,fs,hfs,fd,hfd,h⟩ := hX F hF
    let i : I := (⟨e,by omega⟩,⟨es,by omega⟩,⟨fs,by omega⟩,⟨fd,by omega⟩)
    exact mem_iUnion.mpr ⟨i,hF,h⟩
  have hp0 : 0<P := by linarith
  have hp1 : 1≤P := by linarith
  have hl0 : 0≤L := by linarith
  let V := L^(-CollarExponentMargins.beta k m)
  have hV0 : 0≤V := Real.rpow_nonneg hl0 _
  have hV (i : I) : volume (S i) ≤ ENNReal.ofReal (P^loss*V) := by
    have hd : d i≤defect := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
    have hc : c i≤loss := Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
    have hsmall := hδ.trans (inv_anti₀ (pow_pos hp0 _) (pow_le_pow_right₀ hp1 hd))
    have h := H i m hm hmk hP hL hsmall anchor (S i) W A
      (fun f => Classical.choice f.prop.2) hW (fun f => hWin f.val f.prop.1) hNum hDeg hSign hNorm hPivot
    exact h.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 hc) hV0))
  refine ⟨?_,(collar_beta_formula_margin hk hm (by omega)).1,(collar_beta_formula_margin hk hm (by omega)).2⟩
  calc
    volume E ≤ ∑ i : I,volume (S i) := (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _ : I,ENNReal.ofReal (P^loss*V) := Finset.sum_le_sum (fun i _ => hV i)
    _ = ENNReal.ofReal ((Fintype.card I:ℝ)*(P^loss*V)) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (P^(a+loss)*V) := by
      apply ENNReal.ofReal_le_ofReal
      rw [pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha P hP) (mul_nonneg (pow_nonneg hp0.le _) hV0)

end PaperI.CollarVolume
