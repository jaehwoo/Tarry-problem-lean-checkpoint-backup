import YLoss
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open scoped Classical ENNReal
namespace PaperII.YChart

open PaperII.Quartic (budget)

theorem grouped_budget (σ : Type) [Fintype σ] (f β : ℝ) (n c e : ℕ) :
    ∃ s : ℕ,
    ∀ {ι : Type} {P K C H B L A Z T d : ℝ}
    (r : ι → σ) (U V W t : ι → ℝ) (Y : ι → Set (CoefficientSpace 4)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C → C ≤ P^c →
    0 < d → d ≤ 1 → H ≤ P^e/d →
    1 ≤ H → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B → 1 ≤ T →
    (∀ i, 1 ≤ U i ∧ U i ≤ B*H) → (∀ i, 1 ≤ V i ∧ V i ≤ B*H) →
    (∀ i, 1 ≤ W i ∧ W i ≤ B*H) →
    (∀ i, U i*V i < L*H → Z*H ≤ V i*W i → t i ≤ B*(V i/H)*(1+U i*V i/H)) →
    (∀ i, let q := select L A Z T H (U i) (V i) (W i) (t i)
          Frames (additional q) P K β C (gain H (U i) (V i) (W i) (t i) q)
            H (U i) (V i) (W i) B (cutAxis q)
            (group Y (tag L A Z T H r U V W t) (tag L A Z T H r U V W t i))) →
    coefficientMeasure 4 (⋃ i, Y i) ≤ ENNReal.ofReal ((budget P d)^s * H^(-(36:ℝ))) := by
  obtain ⟨E,_,h⟩ := grouped_price f β n
  obtain ⟨s,hs⟩ := physical_loss E (↑(Fintype.card σ)) n c e
  refine ⟨s,?_⟩
  intro ι P K C H B L A Z T d r U V W t Y hP hK hk hB hb hC hc hd hd' hH hh hL ha hz ha' hz' hT hu hv hw ht hf
  have hp := h r U V W t Y hP hK hk hB hb hC hh hL ha hz ha' hz' hT hu hv hw ht hf
  exact hp.trans (ENNReal.ofReal_le_ofReal (hs hP hd hd' hh hH (by linarith) hb hL ha ha' hz'
    ((pow_nonneg (by linarith) _).trans hC) hc))

theorem ordinary_budget (f β : ℝ) (n c e : ℕ) :
    ∃ s : ℕ,
    ∀ {ι : Type} {P K C H B L A Z d : ℝ}
    (r : ι → Bool × Bool) (U V W : ι → ℝ) (Y : ι → Set (CoefficientSpace 4)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C → C ≤ P^c →
    0 < d → d ≤ 1 → H ≤ P^e/d →
    1 ≤ H → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B →
    (∀ i, 1 ≤ U i ∧ U i ≤ B*H) → (∀ i, 1 ≤ V i ∧ V i ≤ B*H) →
    (∀ i, 1 ≤ W i ∧ W i ≤ B*H) →
    (∀ i, let q := select L A Z 1 H (U i) (V i) (W i) 0
          Frames (additional q) P K β C (gain H (U i) (V i) (W i) 0 q)
            H (U i) (V i) (W i) B (cutAxis q)
            (group Y (tag L A Z 1 H r U V W (fun _ => 0)) (tag L A Z 1 H r U V W (fun _ => 0) i))) →
    coefficientMeasure 4 (⋃ i, Y i) ≤ ENNReal.ofReal ((budget P d)^s * H^(-(36:ℝ))) := by
  obtain ⟨s,h⟩ := grouped_budget (Bool × Bool) f β n c e
  refine ⟨s,?_⟩
  intro ι P K C H B L A Z d r U V W Y hP hK hk hB hb hC hc hd hd' hH hh hL ha hz ha' hz' hu hv hw hf
  refine h r U V W (fun _ => 0) Y hP hK hk hB hb hC hc hd hd' hH hh hL ha hz ha' hz' (le_refl 1)
    hu hv hw ?_ hf
  intro i _ _
  have h1 := (hu i).1
  have h2 := (hv i).1
  positivity

#print axioms grouped_budget
#print axioms ordinary_budget

end PaperII.YChart

