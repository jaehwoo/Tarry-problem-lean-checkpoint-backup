import ASum
import APrice

/-! II958–973. The estimate holds uniformly for an arbitrary finite
cover, including repetitions of the displacement indices up to the
stated multiplicity. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

open PaperII.DChart (index)
open MeasureTheory

theorem volume_union (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {ι : Type} {P K C H B D : ℝ} {Y : Set (CoefficientSpace 4)}
      (S : Finset ι) (large : ι → Bool) (U W : ι → ℝ) (V : ι → Set (CoefficientSpace 4)),
      2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^80 ≤ C → 1 ≤ H → 1 ≤ D →
      (∀ i ∈ S, 1 ≤ U i) → (∀ i ∈ S, 1 ≤ W i) →
      (∀ i ∈ S, if large i then H ≤ U i * W i else U i * W i ≤ D*H) →
      (∀ i ∈ S, Frames (if large i then 2 else 3) P K β C
        (if large i then H^29*(U i)^43*(W i)^27 else H^66) H (U i) (W i) B (V i)) →
      (∀ z : ℕ × ℕ, ((S.filter fun i => (index (U i), index (W i)) = z).card : ℝ) ≤ 4) →
      Y ⊆ ⋃ i ∈ S, V i →
      coefficientMeasure 4 Y ≤ ENNReal.ofReal (16 * (P^E*C^6) * D^13 * H^(-(38:ℝ))) := by
  obtain ⟨E,hE,he⟩ := price f β n
  refine ⟨E,hE,?_⟩
  intro ι P K C H B D Y S large U W V hP hK hk hB hb hc hH hD hu hw hr hF hm hy
  have hp : 0 < P := by linarith
  let cost := fun i => P^E*C^6 * Weight H (U i) (W i) (large i)
  have hn (i) (hi : i ∈ S) : 0 ≤ cost i := by
    have h1 := hu i hi
    have h2 := hw i hi
    unfold cost Weight
    split <;> positivity
  have hprice (i) (hi : i ∈ S) :
      coefficientMeasure 4 (V i) ≤ ENNReal.ofReal (cost i) := by
    have h1 := hu i hi
    have h2 := hw i hi
    have hg : 0 < (if large i then H^29*(U i)^43*(W i)^27 else H^66) := by split <;> positivity
    exact he (m:=if large i then 2 else 3) (by split <;> simp) hP hK hk hB hb hc hg
      hH h1 h2 (hF i hi)
  refine (measure_mono hy).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum hprice).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg hn]
  exact ENNReal.ofReal_le_ofReal (weight_sum S large U W cost hH hD (by positivity)
    hu hw hr (fun _ _ => le_rfl) hm)

#print axioms volume_union
end PaperII.AChart
