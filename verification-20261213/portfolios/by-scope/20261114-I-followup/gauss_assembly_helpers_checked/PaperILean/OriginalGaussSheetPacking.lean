import PaperILean.OriginalGaussCutCollars
import PaperILean.PublishedGaussRootCount

/-! In one short Gauss square, count original indices by the distinct
actual regular roots to which their short branches continue at a common
reference point. Labels with the same representative are still counted. -/
noncomputable section
namespace PaperI
open Set Metric

theorem originalGauss_section_endpoint_eq {k n : ℕ} (F : CoefficientSpace k)
    {U : Set (Fin 2 → ℝ)} (hU : IsPreconnected U)
    {x y : Fin 2 → ℝ} (hx : x ∈ U) (hy : y ∈ U)
    (a b : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (haRoot : ∀ q ∈ U, a q ∈ originalGaussRegularRootSet F n (q 0) (q 1))
    (hbRoot : ∀ q ∈ U, b q ∈ originalGaussRegularRootSet F n (q 0) (q 1))
    (heq : a x = b x) : a y = b y :=
  originalGauss_regular_sections_eqOn F n hU ha hb haRoot hbRoot hx heq hy

theorem originalGauss_indexed_fiber_packing
    (hBezout : PublishedBivariateNonsingularBezout) {k m : ℕ}
    (F : CoefficientSpace k) (hm : 2 ≤ m) (hmk : m ≤ k / 2)
    {ι : Type*} (J : Finset ι) (a : Fin 2 → ℝ)
    (continueRoot : ι → Fin 2 → ℝ)
    (hroot : ∀ j ∈ J, continueRoot j ∈ originalGaussRegularRootSet F (m-1) (a 0) (a 1))
    (B : ℝ) (hB : 0 ≤ B)
    (hlocal : ∀ i ∈ J,
      ((J.filter (fun j => continueRoot i = continueRoot j)).card : ℝ) ≤ B) :
    (J.card : ℝ) ≤ (((k-m+1)*((k-m+1)-1) : ℕ) : ℝ) * B := by
  classical
  obtain ⟨roots,hroots,hcount⟩ := published_originalGauss_regular_root_count hBezout F m hm hmk
    (a 0) (a 1)
  have hsub (i) (hi : i ∈ J) : continueRoot i ∈ roots := (hroots _).mpr (hroot i hi)
  have hb (w) (_hw : w ∈ roots) :
      ((J.filter (fun j => continueRoot j = w)).card : ℝ) ≤ B := by
    by_cases hn : (J.filter (fun j => continueRoot j = w)).Nonempty
    · obtain ⟨i,hi⟩ := hn
      have h := Finset.mem_filter.mp hi
      exact (Nat.cast_le.mpr (Finset.card_le_card (by
        intro j hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,(Finset.mem_filter.mp hj).2.symm⟩))).trans
          (by simpa only [h.2] using hlocal i h.1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa using hB
  have hcard : J.card = ∑ w ∈ roots, (J.filter (fun j => continueRoot j = w)).card :=
    Finset.card_eq_sum_card_fiberwise hsub
  calc
    (J.card : ℝ) = ∑ w ∈ roots, ((J.filter (fun j => continueRoot j = w)).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ _w ∈ roots, B := Finset.sum_le_sum hb
    _ = (roots.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hB

end PaperI
