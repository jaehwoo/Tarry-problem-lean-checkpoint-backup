import YPhysicalFrames

/-! The same two signs and the three dyadic widths fix the four
samples' common level windows. Sum over the occupied groups. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.AChart.Central
open PaperII.DChart (index)
open PaperII.DChart.Tag (twice)
open scoped Classical ENNReal
namespace PaperII.YChart.Swap

theorem physical_budget (f β : ℝ) (n c e : ℕ) :
    ∃ s : ℕ, ∀ {P K B D H M d : ℝ} (levels : Bool × Bool → ℝ)
      (Y : Set (CoefficientSpace 4)),
    2 ≤ P → 0 ≤ K → K ≤ P^f → 8 ≤ B → B ≤ P^n → 0 < D → D ≤ P^c →
    0 ≤ M → M ≤ B^100 → 0 < d → d ≤ 1 → H ≤ P^e/d → 1 ≤ H →
    (∀ J ∈ Y, ∃ R V W, (1 ≤ R ∧ R ≤ B*H) ∧ (1 ≤ V ∧ V ≤ B*H) ∧
      (1 ≤ W ∧ W ≤ B*H) ∧ R*V ≤ B*H ∧ B^9 ≤ V*W/H ∧
      ∃ signs, PhysicalSamples P K β D H R V W M J (levels signs)) →
    coefficientMeasure 4 Y ≤ ENNReal.ofReal ((PaperII.Quartic.budget P d)^s * H^(-(36:ℝ))) := by
  let u := n*100
  let v := u*40+c+18
  obtain ⟨s,hs⟩ := ordinary_budget f β u v e
  refine ⟨s,?_⟩
  intro P K B D H M d levels Y hP hK hk hB hb hD hd hM hm hd₀ hd₁ hmax hH hw
  have hbp : 1 ≤ B := by linarith
  have hpp : 1 ≤ P := by linarith
  have h8 : 8 ≤ B^100 := hB.trans (le_self_pow₀ hbp (by norm_num))
  have h100 : B^100 ≤ P^u := by
    rw [show u = n*100 by rfl,pow_mul]
    exact pow_le_pow_left₀ (by linarith) hb _
  have hC : (B^100)^40 ≤ P^v := by
    refine (pow_le_pow_left₀ (by positivity) h100 _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hpp (by unfold v; omega)
  have hC' : 4^9*D ≤ P^v := by
    calc
      _ ≤ P^18*P^c := mul_le_mul
        ((by norm_num : (4:ℝ)^9 ≤ 2^18).trans (pow_le_pow_left₀ (by norm_num) hP _))
        hd hD.le (by positivity)
      _ ≤ _ := by rw [← pow_add];exact pow_le_pow_right₀ hpp (by unfold v;omega)
  choose R V W h using fun i : ↥Y => hw i.1 i.2
  choose signs hz using fun i => (h i).2.2.2.2.2
  have hR := fun i => (h i).1
  have hV := fun i => (h i).2.1
  have hW := fun i => (h i).2.2.1
  have hL : 1 ≤ B^2 := one_le_pow₀ hbp
  have hA : B^2 ≤ B^100 := pow_le_pow_right₀ hbp (by norm_num)
  have hsub : Y ⊆ ⋃ i : ↥Y, ({i.val} : Set (CoefficientSpace 4)) :=
    fun J hJ => Set.mem_iUnion.mpr ⟨⟨J,hJ⟩,rfl⟩
  refine (MeasureTheory.measure_mono hsub).trans ?_
  exact hs signs (fun i => 2*R i) (fun i => 2*V i) (fun i => 2*W i) (fun i => {i.val})
    hP hK hk h8 h100 hC le_rfl hd₀ hd₁ hmax hH hL le_rfl le_rfl hA hA
    (fun i => doubled_width hB hH (hR i)) (fun i => doubled_width hB hH (hV i))
    (fun i => doubled_width hB hH (hW i))
    (physical_frames Subtype.val signs R V W levels hB hH hD hC' hM hm
      (fun i => (hR i).1) (fun i => (hV i).1) (fun i => (hW i).1)
      (fun i => (h i).2.2.2.1) (fun i => (h i).2.2.2.2.1) hz)

#print axioms physical_budget

end PaperII.YChart.Swap
