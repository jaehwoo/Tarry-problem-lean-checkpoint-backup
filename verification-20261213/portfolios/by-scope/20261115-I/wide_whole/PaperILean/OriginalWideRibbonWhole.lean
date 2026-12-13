import PaperILean.OriginalWideRibbonBaseVolume
import PaperILean.OriginalWideRibbonLiftedVolume

/-! Paper I I2516–2532, with both ordinary normal-order interfaces and
one coefficient-volume constant independent of the dyadic height and m. -/

noncomputable section
namespace PaperI.WideRibbon
open Set MeasureTheory OrderMIncidence
open scoped ENNReal BigOperators

def WideRibbonVolumeBound (k m C : ℕ) (P w H : ℝ) (E : Set (CoefficientSpace k)) : Prop :=
  volume E ≤ ENNReal.ofReal (P^C*w^(-transverseExponent k m)*H^(-longitudinalExponent k m))

theorem wide_ribbon_volume_fixed_order {k m : ℕ} (hk : 10≤k) (hm : 2≤m) (hmK : m≤k/2)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) (se wp pp sp ap hp : ℕ) :
    ∃ C : ℕ, ∀ {P w H : ℝ}, 2≤P → 1≤H → H≤w →
      ∀ (G : WideGeometricIncidence k m hm (by omega) P w H se wp pp sp ap hp),
        WideRibbonVolumeBound k m C P w H G.phases := by
  by_cases h : m=2
  · subst m
    exact base_wide_ribbon_volume hk hCells hHardt hQE se wp pp sp ap hp
  · obtain ⟨r,rfl⟩ : ∃ r : ℕ, m=r+2 := ⟨m-2,by omega⟩
    exact lifted_wide_ribbon_volume hk (by omega) hmK hCells hHardt hQE se wp pp sp ap hp

theorem wide_ribbon_volume_uniform_order {k : ℕ} (hk : 10≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) (se wp pp sp ap hp : ℕ) :
    ∃ C : ℕ, ∀ (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) {P w H : ℝ}, 2≤P → 1≤H → H≤w →
      ∀ (G : WideGeometricIncidence k m hm (by omega) P w H se wp pp sp ap hp),
        WideRibbonVolumeBound k m C P w H G.phases := by
  let M := Finset.Icc 2 (k/2)
  have hA (m : ↥M) :
      ∃ C : ℕ, ∀ {P w H : ℝ}, 2≤P → 1≤H → H≤w →
        ∀ (G : WideGeometricIncidence k m.val ((Finset.mem_Icc.mp m.property).1)
          (by have h := (Finset.mem_Icc.mp m.property).2; omega) P w H se wp pp sp ap hp),
          WideRibbonVolumeBound k m.val C P w H G.phases :=
    wide_ribbon_volume_fixed_order hk (Finset.mem_Icc.mp m.property).1
      (Finset.mem_Icc.mp m.property).2 hCells hHardt hQE se wp pp sp ap hp
  choose C hC using hA
  let A := ∑ i : ↥M, C i
  refine ⟨A,?_⟩
  intro m hm hmK P w H hP hH hWH G
  let i : ↥M := ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩⟩
  have hc : C i≤A := Finset.single_le_sum (fun j _ => Nat.zero_le (C j)) (Finset.mem_univ i)
  refine (hC i hP hH hWH G).trans (ENNReal.ofReal_le_ofReal ?_)
  have hP1 : 1≤P := by linarith
  have hH0 : 0≤H := by linarith
  have hw : 0≤w := hH0.trans hWH
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 hc) (Real.rpow_nonneg hw _)) (Real.rpow_nonneg hH0 _)

theorem original_wide_ribbon_volume_and_sum_prepared {k : ℕ} (hk : 10≤k)
    (hCells : PublishedSemialgebraicCellDecomposition) (hHardt : PublishedSemialgebraicHardtTriviality)
    (hQE : PublishedQuantitativeRealQE) (se wp pp sp ap hp : ℕ) :
    ∃ C : ℕ,
      (∀ (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) {P w H : ℝ}, 2≤P → 1≤H → H≤w →
        ∀ (G : WideGeometricIncidence k m hm (by omega) P w H se wp pp sp ap hp),
          WideRibbonVolumeBound k m C P w H G.phases) ∧
      (∀ (m : ℕ) (hm : 2≤m) (hmK : m≤k/2) {P S : ℝ}, 2≤P → 1≤S →
        ∀ (E : ℕ → Set (CoefficientSpace k)),
          (∀ j∈dyadicHeights S, ∃ G : WideGeometricIncidence k m hm (by omega)
            P (S/(2:ℝ)^j) ((2:ℝ)^j) se wp pp sp ap hp, G.phases=E j) →
          (∑ j∈dyadicHeights S, volume (E j))≤ENNReal.ofReal
            (P^C*(1+Real.log S)*S^(-min (transverseExponent k m)
              ((transverseExponent k m+longitudinalExponent k m)/2)))) := by
  obtain ⟨C,hC⟩ := wide_ribbon_volume_uniform_order hk hCells hHardt hQE se wp pp sp ap hp
  refine ⟨C,hC,?_⟩
  intro m hm hmK P S hP hS E hE
  apply wide_ribbon_dyadic_sum_source k m hS (by positivity) (fun j => volume (E j))
  intro j hj
  obtain ⟨G,hEq⟩ := hE j hj
  rw [← hEq]
  have hH : 1≤(2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hs : (2:ℝ)^j≤Real.sqrt S := (mem_dyadicHeights hS j).mp hj
  have hw : (2:ℝ)^j≤S/(2:ℝ)^j := by
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^j)).mpr
    have hh := mul_le_mul hs hs (zero_le_one.trans hH) (Real.sqrt_nonneg _)
    simpa only [← pow_two,Real.sq_sqrt (zero_le_one.trans hS)] using hh
  exact hC m hm hmK hP hH hw G

end PaperI.WideRibbon
