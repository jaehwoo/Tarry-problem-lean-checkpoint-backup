import YBin
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
open PaperII.AChart.Central
open scoped Classical
namespace PaperII.YChart

open PaperII.Quartic (budget)
open MeasureTheory
namespace Actual

theorem precision (k : Model → ℕ) (a₀ : ℕ) :
    ∃ a : ℕ, a₀ ≤ a ∧ ∀ P : ℝ, 2 ≤ P → 8 ≤ P^a ∧
      ∀ m, (P^a)⁻¹ ≤ (P^(k m))⁻¹/2^24 := by
  let t := Finset.univ.sup k
  let a := max a₀ (t+24)
  have ht : t+24 ≤ a := le_max_right _ _
  refine ⟨a,le_max_left _ _,?_⟩
  intro P hp
  have h : 1 ≤ P := by linarith
  refine ⟨(by norm_num : (8:ℝ) ≤ 2^3).trans ((pow_le_pow_left₀
    (by norm_num) hp _).trans (pow_le_pow_right₀ h (by omega))),?_⟩
  intro m
  have hm : k m ≤ t := Finset.le_sup (f:=k) (Finset.mem_univ m)
  rw [div_eq_mul_inv,← mul_inv]
  apply inv_anti₀ (by positivity)
  calc
    _ ≤ P^(k m)*P^24 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp _) (by positivity)
    _ ≤ P^a := by rw [← pow_add];exact pow_le_pow_right₀ h (by omega)

theorem direct_bound (f a₀ e : ℕ) :
    ∃ a : ℕ, a₀ ≤ a ∧ ∀ l ≥ a*60, ∃ s : ℕ,
      ∀ {P H d : ℝ} {Y : Set (CoefficientSpace 4)}, 2 ≤ P → 1 ≤ H →
      0 < d → d ≤ 1 → H ≤ P^e/d →
      (∀ J ∈ Y, ∃ p σ, Data H (P^f) (P^a) J p σ) →
      coefficientMeasure 4 Y ≤ ENNReal.ofReal ((budget P d)^s * H^(-(36:ℝ))) +
        coefficientMeasure 4 (Remainder Y H (P^f) (P^a) (P^l)) := by
  obtain ⟨k,hk⟩ := sampling
  obtain ⟨a,ha,ha'⟩ := precision k a₀
  obtain ⟨n,hsam⟩ := hk a
  refine ⟨a,ha,?_⟩
  intro l hl
  obtain ⟨s,hs⟩ := ordinary_budget f n (l*10) (l*2000) e
  refine ⟨s,?_⟩
  intro P H d Y hP hH hd hd' hcut hY
  have hp : 1 ≤ P := by linarith
  obtain ⟨hB,he⟩ := ha' P hP
  have hL : (P^a)^60 ≤ P^l := by rw [← pow_mul];exact pow_le_pow_right₀ hp hl
  have b : 1 ≤ P^a := by linarith
  have ht : (P^a)^20 ≤ (P^a)^60 := pow_le_pow_right₀ b (by decide)
  have hl' : P^l ≤ (P^l)^10 := le_self_pow₀ (one_le_pow₀ hp) (by decide)
  have h8 : 8 ≤ (P^l)^10 :=
    (((hB.trans (le_self_pow₀ b (by decide : 60 ≠ 0))).trans hL).trans hl')
  have hK : P^f ≤ P^(f:ℝ) := by rw [Real.rpow_natCast]
  have hc : ((P^l)^10)^40 ≤ (P^l)^2000 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (one_le_pow₀ hp) (by decide)
  refine (measure_mono (decompose hB hL hH hY)).trans ((measure_union_le _ _).trans
    (add_le_add ?_ le_rfl))
  exact hs (ι:=Witness Y H (P^f) (P^a) (P^l)) Witness.labels Witness.u Witness.v Witness.w
    Witness.singleton hP (by positivity) hK h8 (pow_mul P l 10).symm.le hc
    (pow_mul P l 2000).symm.le hd hd' hcut hH (one_le_pow₀ b) ht (ht.trans hL)
    (hL.trans hl') hl' (fun i => i.width_bound hB hH hL 0)
    (fun i => i.width_bound hB hH hL 3) (fun i => i.width_bound hB hH hL 5)
    (fun i => i.frames hsam hP hB hL hH rfl he)

#print axioms precision
#print axioms direct_bound
end Actual
end PaperII.YChart

