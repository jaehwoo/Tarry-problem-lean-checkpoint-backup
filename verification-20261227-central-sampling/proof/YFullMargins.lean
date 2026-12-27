import YFullMinor
import YFullEntry

/-! The same selected rows work for every nearby full affine sample.
The radius controls the lower shear and diagonal entries as well. -/
noncomputable section
open PaperI PaperII.AChart
open PaperII.DChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.YChart.Swap

abbrev AffineData (m : Model) :=
  (Fin m.m → Fin 3 → Fin 3 → ℝ) × (Fin m.m → Fin 3 → ℝ)

def affineCenter (m : Model) : AffineData m :=
  (fun t => sourceLinear (modelStates m t),fun t => sourceShift (modelStates m t))

attribute [local irreducible] PaperII.DChart.inputIndex inputEquiv literalRows modelStatesQ

theorem full_entries_continuous (m : Model) :
    Continuous (fun g : AffineData m => fullMinor m g.1 g.2) := by
  have h : Continuous (fun g : AffineData m => fullMinor m g.1 g.2) := by
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_affine_entry (fun g : AffineData m => g.1 (literalRows m i).1)
        (fun g => g.2 (literalRows m i).1) (by intros;fun_prop)
        (by intros;fun_prop) (literalRows m i).2 (inputEquiv j)
  exact h

theorem FullClose.norm {m : Model} {δ : ℝ} (hδ : 0 ≤ δ)
    {L : Fin m.m → Fin 3 → Fin 3 → ℝ} {b : Fin m.m → Fin 3 → ℝ}
    (h : FullClose m δ L b) : ‖(L,b)-affineCenter m‖ ≤ δ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro t
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact h.1 t i j
  · apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro t
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact h.2 t i

private theorem abs_margin {n : ℕ} (m : Model)
    (M : (Fin m.m → Fin 3 → Fin 3 → ℝ) → (Fin m.m → Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hc : Continuous (fun g : AffineData m => M g.1 g.2))
    (h₀ : |(M (fun t => sourceLinear (modelStates m t))
      (fun t => sourceShift (modelStates m t))).det| = expected m) :
    ∃ k : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ L b, FullClose m (P^k)⁻¹ L b →
      expected m/2 ≤ |(M L b).det| := by
  let F := fun g : AffineData m => (M g.1 g.2).det
  have hF : Continuous F := (continuous_det_function n).comp hc
  have he : |F (affineCenter m)| = expected m := h₀
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (hF.continuousAt (x:=affineCenter m)) _ (half_pos (expected_pos m))
  obtain ⟨K,hK⟩ := exists_uniform_inverse_power δ hδ
  refine ⟨K,?_⟩
  intro P hP L b hw
  have hd := hK P hP
  rw [Real.rpow_neg (by linarith),Real.rpow_natCast] at hd
  have hdist : dist (L,b) (affineCenter m) < δ := by
    rw [dist_eq_norm]
    exact (hw.norm (by positivity)).trans_lt hd
  have hv := h hdist
  rw [Real.dist_eq] at hv
  have hr := abs_sub_abs_le_abs_sub (F (affineCenter m)) (F (L,b))
  rw [he,abs_sub_comm] at hr
  change expected m/2 ≤ |F (L,b)|
  linarith only [hv,hr]

attribute [local irreducible] fullMinor
theorem full_margins :
    ∃ k : Model → ℕ, ∀ (m : Model) (P : ℝ), 2 ≤ P →
      ∀ L b, FullClose m (P^(k m))⁻¹ L b →
        expected m/2 ≤ |(fullMinor m L b).det| := by
  exact Classical.axiomOfChoice fun m =>
    abs_margin m (fullMinor m) (full_entries_continuous m) (full_center m)

#print axioms full_entries_continuous
#print axioms FullClose.norm
#print axioms abs_margin
#print axioms full_margins
end PaperII.YChart.Swap
