import CurveBody
import CurveDerivative
import CurveComparison
import PaperILean.OriginalMiddleCutoff

/-! I1425–1432, I3247–3254 and II777, II5160.
All estimates are obtained at an actual corrected representative,
which may lie at a shared endpoint of two closed intervals. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.RegularSectionDifferential Set
namespace PaperII.CurveSection

noncomputable local instance : NormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.normedAddCommGroup
noncomputable local instance : NormedSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  Matrix.normedSpace

def Prepared {k : ℕ} (P δ : ℝ) (w : ℕ) (S : AugmentedState k)
    (g : ℝ → Gp) (a b : ℝ) : Prop :=
  a < b ∧
  (∀ s ∈ enlarged a b δ, DifferentiableAt ℝ g s) ∧
  (∀ s ∈ enlarged a b δ, augmentedStateNorm (augmentedPullback S (g s)) ≤ P^w) ∧
  MonotoneRows S g a b δ ∧
  (∀ s ∈ Icc a b, AugmentedTranslationStopped (P^w) (augmentedPullback S (g s))) ∧
  ∀ s ∈ Icc a b, ∃ i, |originalAffineBodyCoordinates (g s) (deriv g s) i| = 1

def LengthBound (w n : ℕ) (δ : ℝ) : Prop :=
  ∀ {L θ P a b H : ℝ} {hL : 0 < L} {d : CoarseShapeIndex L hL}
    {j : AffineIndex (FineShapeIndex L 1 θ d.val)}
    {ℓ : Fin 3 → ℝ} {c : PhysicalSpace} {x : Gp} {A : Matrix (Fin 3) (Fin 3) ℝ},
    IncFrame.Data ℓ c (coarseIndexFrame L θ hL ⟨d,j⟩).val x A →
    0 < θ → θ ≤ 1 → 2 ≤ P →
    ∀ (F : CoefficientSpace 4) (g : ℝ → Gp),
    Prepared P δ w (FollowLabel.diagonalState ℓ F) g a b →
    (∀ s ∈ Icc a b, ‖originalAffineBodyCoordinates (g s) (deriv g s)‖ ≤ P^w) →
    (∃ s ∈ Icc a b, ∃ r : Gp, ‖r‖ ≤ 1 ∧ originalUpperAffineComp x r = g s) →
    H ≤ 2*(b-a) → H ≤ P^n / d.val 1

theorem length_bound (qe : PublishedRealSemialgebraicity)
    (w : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ n : ℕ, LengthBound w n δ := by
  obtain ⟨Ca,ha⟩ := derivative 4 w δ hδ
  obtain ⟨C,hC,h⟩ := OriginalMiddleCutoff.original_middle_cutoff qe 4 (by decide)
    Ca ((w:ℝ)+2) w w 14
  refine ⟨⌈C+1⌉₊,?_⟩
  intro L θ P a b H hL d j ℓ c x A hf hθ hθ1 hP F g hprep hv hown hH
  obtain ⟨hab,hg,hw,hm,hs,hu⟩ := hprep
  obtain ⟨t,ht,hcmp⟩ := comparable_point (a:=a) (b:=b) hf hθ hθ1 hP F g (by
    obtain ⟨s,hst,r,hr,he⟩ := hown
    exact ⟨s,hst,r,hr,he.symm⟩)
  have hte := subset_enlarged hab hδ ht
  let S := FollowLabel.diagonalState ℓ F
  have hw' : ∀ s ∈ enlarged a b δ, augmentedStateNorm (augmentedPullback S (g s)) ≤ P^(w:ℝ) :=
    by simpa only [Real.rpow_natCast] using hw
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2
  have hx := speed_norm hP w _ (hu t ht) (fun i =>
    (norm_le_pi_norm _ i).trans (hv t ht))
  have hcut := h P (b-a) d.val S g (deriv g t) t (P^(-(w:ℝ))) hP
    (sub_pos.mpr hab) (hd 0).1 (shape_order d) (hd 2).2.2 (hg t hte).hasDerivAt
    (hw' t hte) le_rfl (stop_scale hP (hs t ht)) hx (ha P a b S g hP hab hg hw' hm t ht) hcmp
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  calc
    H ≤ 2*(b-a) := hH
    _ ≤ P*(P^C/d.val 1) := mul_le_mul hP hcut (sub_nonneg.mpr hab.le) hP0.le
    _ ≤ P^⌈C+1⌉₊ / d.val 1 := by
      rw [← mul_div_assoc, mul_comm P, ← Real.rpow_add_one hP0.ne',← Real.rpow_natCast]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hP1 (Nat.le_ceil _)) (hd 1).1.le

#print axioms length_bound
end PaperII.CurveSection
