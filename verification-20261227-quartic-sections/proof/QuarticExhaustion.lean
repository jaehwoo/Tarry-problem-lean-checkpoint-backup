import QuarticRates

/-! II2940–2966. These are bounds on the union of the certificate
events at a fixed original anchor. The fraction q for a given band
must be valid for that band's entire coefficient event. -/
noncomputable section
open PaperI PaperII.LowDegrees MeasureTheory Finset
open scoped Classical ENNReal
namespace PaperII.Quartic

theorem union_levels {X : Type} [MeasurableSpace X] (μ : Measure X)
    (F : ℤ → Set X) (w : ℤ → ℝ) (B D : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B)
    (hm : ∀ i, (F i).Nonempty → μ (F i) ≤ ENNReal.ofReal (B*w i))
    (hs : ∀ I : Finset ℤ, (∀ i ∈ I, (F i).Nonempty) → ∑ i ∈ I, w i ≤ D) :
    μ (⋃ i, F i) ≤ ENNReal.ofReal (B*D) := by
  refine (measure_iUnion_le F).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun I => ?_
  let J := I.filter (fun i => (F i).Nonempty)
  have hn : ∀ i ∈ J, (F i).Nonempty := fun _ hi => (mem_filter.mp hi).2
  have ht : (∑ i ∈ J, μ (F i)) = ∑ i ∈ I, μ (F i) := by
    apply sum_subset (filter_subset _ _)
    intro i hi ho
    have he : ¬ (F i).Nonempty := fun hx => ho (mem_filter.mpr ⟨hi,hx⟩)
    rw [Set.not_nonempty_iff_eq_empty.mp he, measure_empty]
  rw [← ht]
  have hcost := mul_le_mul_of_nonneg_left (hs J hn) hB
  rw [mul_sum] at hcost
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hcost)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hB (hw i))]
  exact sum_le_sum fun i hi => hm i (hn i hi)

def tail (S K : ℝ) : ℝ := S^(-(38:ℝ))*K^(-(3/2:ℝ))

/-- The first event combines the Gauss, oblique and small-curvature
estimates, all of which have at least two powers of aspect decay.
For the slope write x = hK, indexed by log₂ x. For curvature index by
log₂ h. K is dyadic in the application. The empty branch, including
zero critical gradient or curvature, needs no positive-band label. -/
def Certificates {X : Type} [MeasurableSpace X] (μ : Measure X) (E : Set X)
    (S K A : ℝ) : Prop :=
  ∃ (G : Set X) (R T : ℤ → Set X) (ε C c : ℝ),
    0 < ε ∧ 0 ≤ C ∧ ε*C ≤ 1/2 ∧ 0 < c ∧ c^(-C) ≤ A ∧
    E ⊆ G ∪ (⋃ i, R i) ∪ (⋃ i, T i) ∧
    μ G ≤ ENNReal.ofReal (A * S^(-(38:ℝ)) * K^(-(2:ℝ))) ∧
    (∀ i, (R i).Nonempty → 1 ≤ shell i ∧ ∃ q : ℝ,
      c * shell i^(-ε) ≤ q ∧
      μ (R i) ≤ ENNReal.ofReal
        (A * S^(-(38:ℝ)) * (q^(-C) * (K^(-(4:ℝ)) * shell i^(-(9:ℝ)))))) ∧
    (∀ i, (T i).Nonempty → 1 ≤ shell i*K ∧ shell i ≤ A ∧ ∃ q : ℝ,
      c * (shell i*K)^(-ε) ≤ q ∧
      μ (T i) ≤ ENNReal.ofReal
        (A * S^(-(38:ℝ)) * (q^(-C) * (K^(-(2:ℝ)) * shell i^(7:ℝ)))))

theorem exhaustion {X : Type} [MeasurableSpace X] {μ : Measure X} {E : Set X}
    {S K A : ℝ} (hS : 0 < S) (hK : 1 ≤ K) (hA : 0 < A)
    (h : Certificates μ E S K A) :
    μ E ≤ ENNReal.ofReal (cost A * tail S K) := by
  obtain ⟨G,R,T,ε,C,c,_,hC,hε,hc,hcA,hcov,hg,hr,ht⟩ := h
  have hK0 : 0 < K := by linarith
  have hy : 0 < tail S K := by unfold tail; positivity
  have hb : 0 ≤ A^2 * tail S K := by positivity
  have hG : μ G ≤ ENNReal.ofReal (A * tail S K) := by
    refine hg.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold tail
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK
      (by norm_num)) (by positivity)
  have hR := union_levels μ R (fun i => shell i^(-(8:ℝ))) _ (dyadicSummationConstant 8)
    (fun i => Real.rpow_nonneg (shell_pos i).le _) hb (by
      intro i hi
      obtain ⟨hx,q,hq,hvol⟩ := hr i hi
      refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsl := slope_loss hA.le hK hx (fraction_loss hc hC hcA hx hq hε)
      refine (mul_le_mul_of_nonneg_left hsl (show 0 ≤ A*S^(-(38:ℝ)) by positivity)).trans_eq ?_
      unfold tail
      ring) (by
        intro I hi
        have hh := paid_decreasing I 8 1 (by norm_num) (by norm_num) (fun i h' => (hr i (hi i h')).1)
        simpa using hh)
  have hT := union_levels μ T (fun i => shell i^(15/2:ℝ)) _
    (dyadicSummationConstant (15/2) * A^(15/2:ℝ))
    (fun i => Real.rpow_nonneg (shell_pos i).le _) hb (by
      intro i hi
      obtain ⟨hx,_,q,hq,hvol⟩ := ht i hi
      refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
      have hcu := curvature_loss (shell_pos i) hK (fraction_loss hc hC hcA hx hq hε)
      refine (mul_le_mul_of_nonneg_left hcu (show 0 ≤ A*S^(-(38:ℝ)) by positivity)).trans_eq ?_
      unfold tail
      ring) (by
        intro I hi
        exact paid_increasing I _ A (by norm_num) hA (fun i h' => (ht i (hi i h')).2.1))
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add hG hR)) hT).trans ?_
  have hd := dyadicSummationConstant_pos 8 (by norm_num)
  have he := dyadicSummationConstant_pos (15/2) (by norm_num)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by unfold cost; ring))

#print axioms union_levels
#print axioms exhaustion
end PaperII.Quartic
