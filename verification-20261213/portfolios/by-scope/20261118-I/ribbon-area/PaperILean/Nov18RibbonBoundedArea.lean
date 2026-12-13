import PaperILean.Nov18RibbonEventArea

noncomputable section
namespace PaperI.CommonTail
open Set MeasureTheory CommonNullAssignment SurfaceExponentMargins
open scoped ENNReal BigOperators

private abbrev Budgets (z : ℕ) := Fin (z+1) × Fin (z+1) × Fin (z+1)

/-- The three phase-dependent integer witnesses of the common original
assignment are selected within one fixed preprocessing bound. -/
def ribbonNormalizedBoundedEvent {ι : Type} [DecidableEq ι] {k : ℕ}
    (m z rt cp u pp sp : ℕ) (anchor : Fin 6→ℝ) (label : ι)
    (P S K : ℝ) (W : Set (CoefficientSpace k)) : Set (CoefficientSpace k) :=
  ⋃ t : Budgets z, ribbonNormalizedEvent m t.1 rt cp t.2.1 t.2.2 u pp sp anchor label P S K W

theorem OriginalRibbonPhase.mem_ribbonNormalizedBoundedEvent {ι : Type} [DecidableEq ι]
    {k m e rt cp fs fd u pp sp z : ℕ} {F : CoefficientSpace k} {anchor : Fin 6→ℝ} {P : ℝ}
    (X : OriginalRibbonPhase (ι:=ι) m F anchor P e rt cp fs fd u pp sp)
    (he : e≤z) (hs : fs≤z) (hd : fd≤z)
    {W : Set (CoefficientSpace k)} (hW : originalUpperCoefficientPullback F anchor∈W) :
    originalUpperCoefficientPullback F anchor∈ribbonNormalizedBoundedEvent m z rt cp u pp sp
      anchor X.index P X.Q.scale.S X.Q.scale.K W := by
  let t : Budgets z := (⟨e,by omega⟩,⟨fs,by omega⟩,⟨fd,by omega⟩)
  exact mem_iUnion.mpr ⟨t,X.mem_ribbonNormalizedEvent hW⟩

/-- The final fixed-label ribbon bound is uniform over all normal orders
and simultaneous original certificate and graph-format parameters. -/
theorem ribbon_bounded_fixed_label_area {ι : Type} [DecidableEq ι] {k : ℕ} (hk : 10≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hPath : PublishedSemialgebraicPathConnectedness)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hCompatible : PublishedCompatibleSemialgebraicHardtTriviality)
    (hQE : PublishedRealSemialgebraicity) (hQuantQE : PublishedQuantitativeRealQE)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (z rt cp u pp sp ws wd wp : ℕ) :
    ∃ C : ℕ, ∀ (m : ℕ), 2≤m → m≤k/2 → ∀ {P S K : ℝ}, 2≤P → 1≤S →
      ∀ (anchor : Fin 6 → ℝ) (label : ι) (W : Set (CoefficientSpace k))
        (A : Finset (MvPolynomial (MonomialIndex k) ℝ)),
      MeasurableSet W → A.card≤ws → (∀ q∈A,q.totalDegree≤wd) → PolynomialSignDetermined A W →
      (∀ F∈W, coefficientEuclideanNorm F≤P^(wp:ℝ)) →
      (∀ F∈W, P^(-(wp:ℝ))≤originalHaarPhysicalLeastSingularValue .H0 F) →
      volume (ribbonNormalizedBoundedEvent m z rt cp u pp sp anchor label P S K W) ≤
        ENNReal.ofReal (P^C*S^(-((chi k:ℝ)+4))) := by
  classical
  have hB (t : Budgets z) := ribbon_fixed_label_area (ι:=ι) hk hCells hPath hHardt hCompatible
    hQE hQuantQE hNash hPiece t.1 rt cp t.2.1 t.2.2 u pp sp ws wd wp
  choose c h using hB
  let loss := ∑ t : Budgets z,c t
  obtain ⟨a,ha⟩ := uniform_constant_le_power (Fintype.card (Budgets z))
  refine ⟨a+loss,?_⟩
  intro m hm hmk P S K hP hS anchor label W A hmW hcard hdeg hfmt hnorm hpiv
  let E (t : Budgets z) := ribbonNormalizedEvent m t.1 rt cp t.2.1 t.2.2 u pp sp anchor label P S K W
  let weight := S^(-((chi k:ℝ)+4))
  have hp1 : 1≤P := by linarith
  have hp0 : 0≤P := by linarith
  have hs : 0≤weight := Real.rpow_nonneg (zero_le_one.trans hS) _
  have hcap (t : Budgets z) : volume (E t)≤ENNReal.ofReal (P^loss*weight) := by
    have hc : c t≤loss := Finset.single_le_sum (fun a _ => Nat.zero_le (c a)) (Finset.mem_univ t)
    exact (h t m hm hmk hP hS anchor label W A hmW hcard hdeg hfmt hnorm hpiv).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1 hc) hs))
  calc
    _ ≤ ∑ t : Budgets z,volume (E t) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Budgets z,ENNReal.ofReal (P^loss*weight) := Finset.sum_le_sum (fun t _ => hcap t)
    _ = ENNReal.ofReal ((Fintype.card (Budgets z):ℝ)*(P^loss*weight)) := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha P hP) (mul_nonneg (pow_nonneg hp0 _) hs)
end PaperI.CommonTail
