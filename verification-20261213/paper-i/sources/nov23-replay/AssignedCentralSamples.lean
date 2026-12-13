import MeasurableSampleLevels

noncomputable section
namespace PaperI.OriginalLabelSampling
open Set MeasureTheory RegularOriginalSlice

/-- One common scale class on a supplied measurable family of prepared
intervals. The readout is always the original relative frame, including when
the source parameter encodes both a coefficient phase and a label. -/
theorem assigned_central_samples {X : Type*} [MeasurableSpace X]
    (n : ℕ) (coord : Fin 6) (C η S : ℝ) (hC : 0 ≤ C) (hη : 0 < η) (hS : 1 ≤ S)
    (j r : X → Frame) (g u : X × ℝ → Frame) (τ : X × ℝ → ℝ)
    (l b t₀ ε v A D G : X → ℝ) (plan : X → Fin n → ℝ)
    (hj : Measurable j) (hg : Measurable g) (hl : Measurable l) (hb : Measurable b)
    (hp : ∀ i, Measurable (fun x => plan x i))
    (center : ∀ x, t₀ x ∈ Icc (l x) (b x))
    (anchor : ∀ x, g (x,t₀ x) = originalUpperAffineComp (j x) (r x))
    (vel : ∀ x, let h := fun t => gaugedRelative (j x) (r x) (τ (x,t₀ x)) (τ (x,t)) (g (x,t))
      ∀ t ∈ Icc (l x) (b x),
        HasDerivWithinAt h (originalUpperBodyVelocity (h t) (u (x,t))) (Icc (l x) (b x)) t)
    (bounds : ∀ x t, t ∈ Icc (l x) (b x) →
      |u (x,t) 0| ≤ A x ∧ |u (x,t) 3| ≤ D x ∧ |u (x,t) 5| ≤ G x ∧ u (x,t) 4 = 1)
    (guard : ∀ x, centralSliceGuard coord (r x) (fun t => u (x,t)) (τ (x,t₀ x))
      (l x) (b x) (A x) (D x) (G x) (v x))
    (hv : ∀ x, 0 < v x) (he : ∀ x, 0 ≤ ε x) (mesh : ∀ x, η*S ≤ v x*ε x)
    (room : ∀ x i, Icc (plan x i-ε x) (plan x i+ε x) ⊆ Icc (l x) (b x))
    (range : ∀ x i, |originalUpperRelativeFrame (j x) (g (x,plan x i)) coord| ≤ C*(1+S)) :
    let q := fun x t => originalUpperRelativeFrame (j x) (g (x,t)) coord
    ∃ time : X → Fin n → ℝ,
      (∀ i, Measurable (fun x => time x i)) ∧
      (∀ i, Measurable (fun x => ⌊q x (plan x i)/(η*S)⌋)) ∧
      (∀ x i, time x i ∈ Icc (plan x i-ε x) (plan x i+ε x) ∧
        ⌊q x (plan x i)/(η*S)⌋ ∈ levelCodes C η ∧
        q x (time x i) = gridFloor (η*S) (q x (plan x i))) ∧
      (∀ x i k, plan x i+ε x < plan x k-ε x → time x i < time x k) := by
  let q := fun z : X × ℝ => originalUpperRelativeFrame (j z.1) (g z) coord
  have hq : Measurable q := by
    fin_cases coord <;> dsimp [q, originalUpperRelativeFrame, originalUpperAffineInv,
      originalUpperAffineComp] <;> fun_prop
  have guards (x : X) := central_original_growth (j x) (r x) (fun t => g (x,t))
    (fun t => u (x,t)) (fun t => τ (x,t)) (center x) (anchor x)
    ((abs_nonneg _).trans (bounds x (t₀ x) (center x)).1)
    ((abs_nonneg _).trans (bounds x (t₀ x) (center x)).2.1)
    (vel x) (bounds x) coord (guard x)
  obtain ⟨time, hm, hh, hord⟩ := measurable_ordered_samples n C η S hC hη hS q l b ε v
    plan hq hl hb hp hv he mesh guards room range
  refine ⟨time, hm, ?_, hh, hord⟩
  intro i
  have m : Measurable (fun x => q (x,plan x i)) := hq.comp (measurable_id.prodMk (hp i))
  exact (m.div_const (η*S)).floor

end PaperI.OriginalLabelSampling
