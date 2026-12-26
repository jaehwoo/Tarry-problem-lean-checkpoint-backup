import QuarticExhaustion

/-! II2915 and II2935. Pigeonholing after transverse preparation.
The fraction is uniform in the original aspect ratio, including when
several cells overlap. No lower cutoff on the amplitude h is imposed
other than the condition hK ≥ 1 on the retained cells. -/
noncomputable section
open PaperI PaperII.LowDegrees MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Quartic

theorem amplitude_weights (I : Finset ℤ) (ε K : ℝ) (hε : 0 < ε) (hK : 0 < K)
    (hI : ∀ i ∈ I, 1 ≤ shell i * K) :
    ∑ i ∈ I, (shell i * K)^(-ε) ≤ dyadicSummationConstant ε := by
  have h := paid_decreasing I ε (1/K) hε (by positivity)
    (fun i hi => (div_le_iff₀ hK).mpr (hI i hi))
  calc
    _ = (∑ i ∈ I, shell i^(-ε)) * K^(-ε) := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => Real.mul_rpow (shell_pos i).le hK.le
    _ ≤ dyadicSummationConstant ε * (1/K)^(-ε) * K^(-ε) :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hK.le _)
    _ = _ := by
      rw [mul_assoc, ← Real.mul_rpow (by positivity) hK.le, div_mul_cancel₀ _ hK.ne',
        Real.one_rpow, mul_one]

theorem amplitude_certificate (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      (S K : ℝ) (G : Set X) (R T : ℤ → Set X),
      0 < S → 0 < K → ENNReal.ofReal (ρ*S) ≤ μ G →
      G ⊆ ⋃ i, R i ∪ T i →
      (∀ i, (R i ∪ T i).Nonempty → 1 ≤ shell i * K) →
      ∃ i : ℤ, 1 ≤ shell i*K ∧
        (ENNReal.ofReal (S * (c * (shell i*K)^(-ε))) ≤ μ (R i) ∨
         ENNReal.ofReal (S * (c * (shell i*K)^(-ε))) ≤ μ (T i)) := by
  let D := dyadicSummationConstant ε
  have hd : 0 < D := dyadicSummationConstant_pos ε hε
  let c := ρ/(4*D)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro X m μ S K G R T hS hK ha hg hi
  by_contra! h
  have hm : μ (⋃ i, R i ∪ T i) ≤ ENNReal.ofReal (2*S*c * D) := by
    refine union_levels μ (fun i => R i ∪ T i) (fun i => (shell i*K)^(-ε)) (2*S*c) D
      (fun i => Real.rpow_nonneg (mul_pos (shell_pos i) hK).le _) (by positivity) ?_ ?_
    · intro i hn
      obtain ⟨hr,ht⟩ := h i (hi i hn)
      refine (measure_union_le _ _).trans ((add_le_add hr.le ht.le).trans ?_)
      have h0 : 0 ≤ S*(c*(shell i*K)^(-ε)) :=
        mul_nonneg hS.le (mul_nonneg hc.le (Real.rpow_nonneg (mul_pos (shell_pos i) hK).le _))
      rw [← ENNReal.ofReal_add h0 h0]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · exact fun I hI => amplitude_weights I ε K hε hK (fun i he => hi i (hI i he))
  have hb := ha.trans ((measure_mono hg).trans hm)
  refine (not_lt_of_ge hb) ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hρ hS)).mpr ?_)
  have he : 2*S*c*D = (ρ*S)/2 := by
    unfold c
    field_simp
    ring
  rw [he]
  exact half_lt_self (mul_pos hρ hS)

#print axioms amplitude_weights
#print axioms amplitude_certificate
end PaperII.Quartic
