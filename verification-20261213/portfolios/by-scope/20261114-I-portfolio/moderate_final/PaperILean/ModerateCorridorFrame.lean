import PaperILean.ModerateCorridorRanges

/-! Fixed-frame candidate bounds, distinct from physical Lebesgue area. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PaperI.ModerateCorridor
open PaperI.BoundedCharacteristic PaperI.CorridorBands
open PaperII.EndpointRangesWhole

/-- The fixed original frame at an assigned label need not be the anchor tangent frame. -/
theorem frame_coordinates {c d : Plane → ℝ} (fixed : Fin 6 → ℝ) (p q : Plane) :
    let k := fixedEndpointFrame fixed c d p
    let g := fixedEndpointFrame fixed c d q
    g 5 = (q.2-p.2) + k 5 ∧
      g 3 = (d q-d p) + k 3 ∧
      g 4 = (q.1-p.1-d p*(q.2-p.2)) + k 4 + k 3*(q.2-p.2) := by
  dsimp only
  constructor
  · simp [fixedEndpointFrame, originalUpperAffineComp, originalUpperAffineInv, endpointFrame,
      PaperII.QuarticConnection.tangentFrame]
    ring
  · constructor
    · simp [fixedEndpointFrame, originalUpperAffineComp, originalUpperAffineInv, endpointFrame,
        PaperII.QuarticConnection.tangentFrame]
      ring
    · simp [fixedEndpointFrame, originalUpperAffineComp, originalUpperAffineInv, endpointFrame,
        PaperII.QuarticConnection.tangentFrame]
      ring

/-- The explicit candidate rectangle lies in the joint variables of I2343. -/
def candidateBox (A H D : ℝ) : Set Plane :=
  Icc (-(30*A^2*D*H)) (30*A^2*D*H) ×ˢ Icc (-A*2*H) (A*2*H)

theorem candidateBox_volume {A H D : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hD : 0 ≤ D) :
    volume (candidateBox A H D) = ENNReal.ofReal (240*A^3*D*H^2) := by
  unfold candidateBox
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (show 0 ≤ 30*A^2*D*H - -(30*A^2*D*H) by nlinarith [show 0 ≤ 30*A^2*D*H by positivity])]
  congr 1
  ring

/-- An original scoped comparison at a fixed label, followed by the actual anchor transport. -/
theorem candidate_ranges {a b w h A R : ℝ} {l r : ℝ → ℝ} {c d : Plane → ℝ}
    {fixed : Fin 6 → ℝ} {p : Plane}
    (hw : 1 ≤ w) (hH : 1 ≤ b-a) (hA : 1 ≤ A) (hh : 0 ≤ h) (hR : R ≤ w)
    (hwidth : ∀ z ∈ Ioo a b, w ≤ corridorWidth l r z ∧ corridorWidth l r z ≤ 2*w)
    (hd : ∀ p ∈ graphCorridor a b l r, DifferentiableAt ℝ d p)
    (hU : ∀ p ∈ graphCorridor a b l r, |uRate d p| ≤ A)
    (hV : ∀ p ∈ graphCorridor a b l r, |vRate d p| ≤ A)
    (hΓ : ∀ z ∈ Ioo a b, DifferentiableAt ℝ (corridorMid l r) z)
    (hα : ∀ z ∈ Ioo a b, |corridorResidual d l r z| ≤ 2*h)
    (hp : p ∈ graphCorridor a b l r)
    (hcomp : ∀ i : Fin 6, |fixedEndpointFrame fixed c d p i| ≤ A) :
    let H := b-a
    let D := w+(1+h)*H
    (∀ z ∈ Ioo a b, |deriv (corridorMid l r) z - d p| ≤ 5*A*D) ∧
    (∀ q ∈ ribbon (corridorMid l r) a b R,
      let g := fixedEndpointFrame fixed c d q
      |g 5| ≤ (1+A)*H ∧ |g 3| ≤ 6*A*D ∧ |g 4| ≤ 10*A*D*H ∧
        |g 4-g 3*g 5| ≤ 30*A^2*D*H) ∧
    (fixedEndpointProjection fixed c d '' ribbon (corridorMid l r) a b R) ⊆
      Icc (-(30*A^2*D*H)) (30*A^2*D*H) ×ˢ Icc (-(2*A*H)) (2*A*H) := by
  dsimp only
  let H := b-a
  let D := w+(1+h)*H
  have hH₁ : 1 ≤ H := hH
  have hH₀ : 0 ≤ H := by linarith
  have hA₀ : 0 ≤ A := by linarith
  have hD₁ : 1 ≤ D := hw.trans (le_add_of_nonneg_right (by positivity : 0 ≤ (1+h)*H))
  have hD₀ : 0 ≤ D := by linarith
  have hAD : A ≤ A*D := by nlinarith only [mul_le_mul_of_nonneg_left hD₁ hA₀]
  have hAH : A ≤ A*H := by nlinarith only [mul_le_mul_of_nonneg_left hH₁ hA₀]
  have hADH : A*D ≤ A*D*H := by nlinarith only [mul_le_mul_of_nonneg_left hH₁ (mul_nonneg hA₀ hD₀)]
  have ⟨hS, hRange⟩ := anchored_ranges hw hH hA hh hR hwidth hd hU hV hΓ hα hp
  have hPoint : ∀ q ∈ ribbon (corridorMid l r) a b R,
      let g := fixedEndpointFrame fixed c d q
      |g 5| ≤ (1+A)*H ∧ |g 3| ≤ 6*A*D ∧ |g 4| ≤ 10*A*D*H ∧
        |g 4-g 3*g 5| ≤ 30*A^2*D*H := by
    rintro _ ⟨q,hq,rfl⟩
    let k := fixedEndpointFrame fixed c d p
    let g := fixedEndpointFrame fixed c d (point (corridorMid l r) q)
    have hc := frame_coordinates fixed p (point (corridorMid l r) q) (c := c) (d := d)
    change g 5 = (q.1-p.2) + k 5 ∧
      g 3 = (d (point (corridorMid l r) q)-d p) + k 3 ∧
      g 4 = ((point (corridorMid l r) q).1-p.1-d p*(q.1-p.2)) + k 4 + k 3*(q.1-p.2) at hc
    obtain ⟨hf,hd',hy⟩ := hRange q hq
    change |q.1-p.2| ≤ H at hf
    change |d (point (corridorMid l r) q)-d p| ≤ 5*A*D at hd'
    change |(point (corridorMid l r) q).1-p.1-d p*(q.1-p.2)| ≤ 8*A*D*H at hy
    have hK3 : |k 3| ≤ A := hcomp 3
    have hK4 : |k 4| ≤ A := hcomp 4
    have hK5 : |k 5| ≤ A := hcomp 5
    have hgf : |g 5| ≤ (1+A)*H := by
      rw [hc.1]
      have he := (abs_add_le (q.1-p.2) (k 5)).trans (add_le_add hf hK5)
      nlinarith only [he,hAH]
    have hgd : |g 3| ≤ 6*A*D := by
      rw [hc.2.1]
      have he := (abs_add_le (d (point (corridorMid l r) q)-d p) (k 3)).trans (add_le_add hd' hK3)
      nlinarith only [he,hAD]
    have hgy : |g 4| ≤ 10*A*D*H := by
      rw [hc.2.2]
      have hAdj : |k 3 * (q.1-p.2)| ≤ A*H := by
        rw [abs_mul]
        exact mul_le_mul hK3 hf (abs_nonneg _) hA₀
      have hAH2 := mul_le_mul_of_nonneg_right hAD hH₀
      have he := (abs_add_le ((point (corridorMid l r) q).1-p.1-d p*(q.1-p.2) + k 4)
        (k 3*(q.1-p.2))).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hy hK4)) hAdj)
      linarith only [he, hAD, hADH, hAH2]
    refine ⟨hgf,hgd,hgy,?_⟩
    change |g 4 - g 3*g 5| ≤ 30*A^2*D*H
    have hp : |g 3*g 5| ≤ (6*A*D)*((1+A)*H) := by
      rw [abs_mul]
      exact mul_le_mul hgd hgf (abs_nonneg _) (by positivity)
    have he := (abs_sub (g 4) (g 3*g 5)).trans (add_le_add hgy hp)
    have hADHpos : 0 ≤ A*D*H := by positivity
    have hsq := mul_le_mul_of_nonneg_right hA hADHpos
    calc
      _ ≤ 16*(A*D*H) + 6*(A*(A*D*H)) := he.trans_eq (by ring)
      _ ≤ 16*(A*(A*D*H)) + 6*(A*(A*D*H)) := by linarith only [hsq]
      _ ≤ _ := by
        have hn : 0 ≤ A*(A*D*H) := mul_nonneg hA₀ hADHpos
        calc
          _ ≤ 30*(A*(A*D*H)) := by linarith only [hn]
          _ = _ := by ring
  refine ⟨hS,hPoint,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  have hp := hPoint q hq
  have hf : |fixedEndpointFrame fixed c d q 5| ≤ 2*A*H := hp.1.trans (by
    nlinarith only [mul_le_mul_of_nonneg_right hA hH₀])
  exact ⟨abs_le.mp hp.2.2.2, abs_le.mp hf⟩

end PaperI.ModerateCorridor
