import RQYPrice

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open scoped Classical ENNReal
namespace PaperII.RYChart


theorem grouped_price (f β : ℝ) (n : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ {σ : Type} [Fintype σ],
    ∀ {ι : Type} {P K C H B L A Z T : ℝ}
    (r : ι → σ) (U V W t : ι → ℝ) (Y : ι → Set (CoefficientSpace 5)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C →
    1 ≤ H → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B → 1 ≤ T →
    (∀ i, 1 ≤ U i ∧ U i ≤ B*H) → (∀ i, 1 ≤ V i ∧ V i ≤ B*H) →
    (∀ i, 1 ≤ W i ∧ W i ≤ B*H) →
    (∀ i, U i*V i < L*H → Z*H ≤ V i*W i → t i ≤ B*(V i/H)*(1+U i*V i/H)) →
    (∀ i, let q := select L A Z T H (U i) (V i) (W i) (t i)
          Frames (additional q) P K β C (gain H (U i) (V i) (W i) (t i) q)
            H (U i) (V i) (W i) B (cutAxis q)
            (group Y (tag L A Z T H r U V W t) (tag L A Z T H r U V W t i))) →
    coefficientMeasure 5 (⋃ i, Y i) ≤ ENNReal.ofReal
      ((Fintype.card σ : ℝ) * (5 * (logFactor B L H)^4) *
        (P^E*C^6 * ((max A Z)^9 * (H^73)⁻¹))) := by
  obtain ⟨E,hE,he⟩ := price f β n
  refine ⟨E,hE,?_⟩
  intro σ _ ι P K C H B L A Z T r U V W t Y hP hK hk hB hb hC hh hL ha hz ha' hz' hT hu hv hw ht hf
  apply slice_volume r U V W t Y hh hL ha hz hT (by linarith : 1 ≤ B) (by positivity : 0 ≤ P^E*C^6)
    hu hv hw ht
  intro i
  exact he _ hP hK hk hB hb hC hh (hu i).1 (hv i).1 (hw i).1
    hL ha hz ha' hz' hT (select_allowed hh ha hz T _ _ _ _) (hf i)

#print axioms grouped_price

end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open scoped Classical ENNReal
namespace PaperII.RYChart

open PaperII.Quartic (lg budget lg_one budget_ge)

theorem physical_loss (E N : ℝ) (n c e : ℕ) :
    ∃ s : ℕ, ∀ {P H d B L A Z C : ℝ}, 2 ≤ P → 0 < d → d ≤ 1 →
      1 ≤ H → H ≤ P^e/d → 1 ≤ B → B ≤ P^n → 1 ≤ L → L ≤ A → A ≤ B →
      Z ≤ B → 0 ≤ C → C ≤ P^c →
      N * (5 * (logFactor B L H)^4) *
        (P^E*C^6 * ((max A Z)^9 * (H^73)⁻¹)) ≤
      (budget P d)^s * H^(-(73:ℝ)) := by
  obtain ⟨b,hb⟩ := log_bound n e
  obtain ⟨x,hx⟩ := pow_unbounded_of_one_lt (N*5) (by norm_num : (1:ℝ) < 2)
  obtain ⟨y,hy⟩ := exists_nat_ge E
  refine ⟨(x+b*4)+(y+c*6+n*9),?_⟩
  intro P H d B L A Z C hP hd hd' hh hH hB hb' hL ha ha' hz' hC hc
  have hp : 1 ≤ P := by linarith
  have hq := budget_ge hP hd hd'
  have hQ := hp.trans hq
  have hx' := hx.le.trans (pow_le_pow_left₀ (by norm_num) (hP.trans hq) _)
  have hy' := (Real.rpow_le_rpow_of_exponent_le hp hy).trans
    ((Real.rpow_natCast P y).le.trans (pow_le_pow_left₀ (by linarith) hq _))
  have hc' := hc.trans (pow_le_pow_left₀ (by linarith) hq _)
  have hz := (max_le ha' hz').trans (hb'.trans (pow_le_pow_left₀ (by linarith) hq _))
  have hA : 0 ≤ max A Z := zero_le_one.trans (hL.trans (ha.trans (le_max_left _ _)))
  obtain ⟨h0,hle⟩ := hb hP hd hd' hh hH hB hb' hL (ha.trans ha')
  rw [← mul_assoc N,Real.rpow_neg (by linarith),show H^(73:ℝ) = H^(73:ℕ) by norm_cast]
  calc
    _ ≤ (budget P d)^x * ((budget P d)^b)^4 *
        ((budget P d)^y * ((budget P d)^c)^6 * (((budget P d)^n)^9 * (H^73)⁻¹)) := by gcongr
    _ = _ := by rw [pow_add,pow_add,pow_add,pow_add,pow_mul (budget P d) b,pow_mul (budget P d) c,pow_mul (budget P d) n];ring

#print axioms physical_loss

end PaperII.RYChart
end

noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.RAChart.Central
open scoped Classical ENNReal
namespace PaperII.RYChart

open PaperII.Quartic (budget)

theorem grouped_budget (σ : Type) [Fintype σ] (f β : ℝ) (n c e : ℕ) :
    ∃ s : ℕ,
    ∀ {ι : Type} {P K C H B L A Z T d : ℝ}
    (r : ι → σ) (U V W t : ι → ℝ) (Y : ι → Set (CoefficientSpace 5)),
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
    coefficientMeasure 5 (⋃ i, Y i) ≤ ENNReal.ofReal ((budget P d)^s * H^(-(73:ℝ))) := by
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
    (r : ι → Bool × Bool) (U V W : ι → ℝ) (Y : ι → Set (CoefficientSpace 5)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → B^40 ≤ C → C ≤ P^c →
    0 < d → d ≤ 1 → H ≤ P^e/d →
    1 ≤ H → 1 ≤ L → L ≤ A → L ≤ Z → A ≤ B → Z ≤ B →
    (∀ i, 1 ≤ U i ∧ U i ≤ B*H) → (∀ i, 1 ≤ V i ∧ V i ≤ B*H) →
    (∀ i, 1 ≤ W i ∧ W i ≤ B*H) →
    (∀ i, let q := select L A Z 1 H (U i) (V i) (W i) 0
          Frames (additional q) P K β C (gain H (U i) (V i) (W i) 0 q)
            H (U i) (V i) (W i) B (cutAxis q)
            (group Y (tag L A Z 1 H r U V W (fun _ => 0)) (tag L A Z 1 H r U V W (fun _ => 0) i))) →
    coefficientMeasure 5 (⋃ i, Y i) ≤ ENNReal.ofReal ((budget P d)^s * H^(-(73:ℝ))) := by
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

end PaperII.RYChart
end
