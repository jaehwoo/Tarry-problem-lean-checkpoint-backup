import YPrice
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open scoped Classical ENNReal
namespace PaperII.YChart


theorem grouped_price (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {σ : Type} [Fintype σ],
    ∀ {ι : Type} {P K C H B L A Z T : ℝ}
    (r : ι → σ) (U V W t : ι → ℝ) (Y : ι → Set (CoefficientSpace 4)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C →
    1 ≤ H → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B → 1 ≤ T →
    (∀ i, 1 ≤ U i ∧ U i ≤ B*H) → (∀ i, 1 ≤ V i ∧ V i ≤ B*H) →
    (∀ i, 1 ≤ W i ∧ W i ≤ B*H) →
    (∀ i, U i*V i < L*H → Z*H ≤ V i*W i → t i ≤ B*(V i/H)*(1+U i*V i/H)) →
    (∀ i, let q := select L A Z T H (U i) (V i) (W i) (t i)
          Frames (additional q) P K β C (gain H (U i) (V i) (W i) (t i) q)
            H (U i) (V i) (W i) B (cutAxis q)
            (group Y (tag L A Z T H r U V W t) (tag L A Z T H r U V W t i))) →
    coefficientMeasure 4 (⋃ i, Y i) ≤ ENNReal.ofReal
      ((Fintype.card σ : ℝ) * (5 * (logFactor B L H)^4) *
        (P^E*C^6 * ((max A Z)^9 * (H^36)⁻¹))) := by
  obtain ⟨E,hE,he⟩ := price f β n
  refine ⟨E,hE,?_⟩
  intro σ _ ι P K C H B L A Z T r U V W t Y hP hK hk hB hb hC hh hL ha hz ha' hz' hT hu hv hw ht hf
  apply slice_volume r U V W t Y hh hL ha hz hT (by linarith : 1 ≤ B) (by positivity : 0 ≤ P^E*C^6)
    hu hv hw ht
  intro i
  exact he _ hP hK hk hB hb hC hh (hu i).1 (hv i).1 (hw i).1
    hL ha hz ha' hz' hT (select_allowed hh ha hz T _ _ _ _) (hf i)

#print axioms grouped_price

end PaperII.YChart

