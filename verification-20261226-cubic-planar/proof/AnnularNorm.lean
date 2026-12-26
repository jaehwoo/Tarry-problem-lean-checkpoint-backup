import AnnularOrder
import CubicSumConclusion

/-! II698–714. Apply Minkowski to nonnegative majorants. Measurability
of each modulus follows from integrability of its p-th power. -/
open PaperI MeasureTheory
noncomputable section
namespace PaperII.CubicSum

abbrev shell (R : ℝ) := (coefficientMeasure 3).restrict (coefficientAnnulus 3 R)
abbrev Phase := CoefficientSpace 3
abbrev Shapes := Fin 3 → ℝ

theorem norm_moment (p R : ℝ) (hp : 0 < p) (G : Phase → ℂ)
    (hi : Integrable (fun x => ‖G x‖ ^ p) (shell R)) :
    AEStronglyMeasurable (fun x => ‖G x‖) (shell R) ∧
    eLpNorm (fun x => ‖G x‖) (ENNReal.ofReal p) (shell R) =
      ENNReal.ofReal (moment p R G ^ (1/p)) := by
  have hm : AEStronglyMeasurable (fun x => ‖G x‖) (shell R) := by
    have h := (hi.aestronglyMeasurable.aemeasurable.pow_const p⁻¹).aestronglyMeasurable
    simpa only [Real.rpow_rpow_inv (norm_nonneg _) hp.ne'] using h
  have hz := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hf := (integrable_norm_rpow_iff hm hz ENNReal.ofReal_ne_top).mp
    (by simpa only [Real.norm_of_nonneg (norm_nonneg _), ENNReal.toReal_ofReal hp.le] using hi)
  refine ⟨hm,?_⟩
  rw [hf.eLpNorm_eq_integral_rpow_norm hz ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, one_div]
  simp only [Real.norm_of_nonneg (norm_nonneg _)]
  rfl

def envelope (s : Finset Shapes) (G : Shapes → Phase → ℂ) (x : Phase) :=
  ∑ d ∈ s, ‖G d x‖

theorem envelope_bound (p R M : ℝ) (hp : 1 ≤ p) (s : Finset Shapes)
    (G : Shapes → Phase → ℂ)
    (hi : ∀ d ∈ s, Integrable (fun x => ‖G d x‖ ^ p) (shell R))
    (hs : ∑ d ∈ s, moment p R (G d) ^ (1/p) ≤ M) :
    AEStronglyMeasurable (envelope s G) (shell R) ∧
    eLpNorm (envelope s G) (ENNReal.ofReal p) (shell R) ≤ ENNReal.ofReal M := by
  let f := fun d x => ‖G d x‖
  have h (d) (hd : d ∈ s) := norm_moment p R (zero_lt_one.trans_le hp) (G d) (hi d hd)
  have hm : ∀ d ∈ s, AEStronglyMeasurable (f d) (shell R) := fun d hd => (h d hd).1
  refine ⟨s.aestronglyMeasurable_sum hm,?_⟩
  have he : envelope s G = ∑ d ∈ s, f d := by ext x; simp [envelope,f]
  rw [he]
  refine (eLpNorm_sum_le hm (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hs)
  have hn (d : Shapes) : 0 ≤ moment p R (G d) ^ (1/p) :=
    Real.rpow_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)) _
  rw [ENNReal.ofReal_sum_of_nonneg (fun d _ => hn d)]
  exact le_of_eq (Finset.sum_congr rfl (fun d hd => (h d hd).2))

theorem annular_triangle (p R M T : ℝ) (hp : 1 ≤ p) (hR : 2 ≤ R)
    (hm : 0 ≤ M) (ht : 0 ≤ T) (s : Finset Shapes)
    (G : Bool → Shapes → Phase → ℂ) (F : Phase → ℂ)
    (hi : ∀ b, ∀ d ∈ s, Integrable (fun x => ‖G b d x‖ ^ p) (shell R))
    (hs : ∀ b, ∑ d ∈ s, moment p R (G b d) ^ (1/p) ≤ M)
    (hF : ∀ x ∈ coefficientAnnulus 3 R, ‖F x - ∑ d ∈ s, (G true d x + G false d x)‖ ≤ T) :
    eLpNorm F (ENNReal.ofReal p) (shell R) ≤ ENNReal.ofReal
      ((4 ^ (19:ℕ) : ℝ)^(1/p) * R^(19/p) * T + (M + M)) := by
  obtain ⟨h₁,h₁'⟩ := envelope_bound p R M hp s (G true) (hi true) (hs true)
  obtain ⟨h₂,h₂'⟩ := envelope_bound p R M hp s (G false) (hi false) (hs false)
  have hp' := ENNReal.one_le_ofReal.mpr hp
  let c := fun _ : Phase => T
  have ht' : AEStronglyMeasurable c (shell R) := aestronglyMeasurable_const
  have hR' : 0 < R := by linarith
  have hc := coefficientAnnulus_eLpNorm_le 3 R p T hR' (zero_lt_one.trans_le hp) ht c
    (Filter.Eventually.of_forall fun _ => le_of_eq (Real.norm_of_nonneg ht))
  rw [show dimension 3 = 19 by decide] at hc
  push_cast at hc
  have e : eLpNorm F (ENNReal.ofReal p) (shell R) ≤
      eLpNorm (c + (envelope s (G true) + envelope s (G false))) (ENNReal.ofReal p) (shell R) := by
    apply eLpNorm_mono_ae_real
    filter_upwards [ae_restrict_mem (measurableSet_coefficientAnnulus 3 R)] with x hx
    let S := ∑ d ∈ s, (G true d x + G false d x)
    calc
      ‖F x‖ = ‖F x - S + S‖ := by rw [sub_add_cancel]
      _ ≤ ‖F x - S‖ + ‖S‖ := norm_add_le _ _
      _ ≤ T + (envelope s (G true) x + envelope s (G false) x) := by
        refine add_le_add (hF x hx) ?_
        unfold envelope
        rw [← Finset.sum_add_distrib]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun d _ => norm_add_le _ _))
  rw [ENNReal.ofReal_add (by positivity) (add_nonneg hm hm), ENNReal.ofReal_add hm hm]
  exact e.trans ((eLpNorm_add_le ht' (h₁.add h₂) hp').trans (add_le_add hc
    ((eLpNorm_add_le h₁ h₂ hp').trans (add_le_add h₁' h₂'))))

#print axioms annular_triangle
end PaperII.CubicSum
