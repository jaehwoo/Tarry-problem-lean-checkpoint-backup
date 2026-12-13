import PaperILean.StrongAtlasFiberUniqueness

/-! A single selected graph family near all centered, simple physical roots.
The definition outside the neighborhoods of these roots does not affect any
retained jet or coefficient derivative. -/

noncomputable section
namespace PaperI.NullSlice

open Filter Set
open StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology

private def ClosestRoot {D : ℕ} (p : CoefficientParameters D) (x : ℝ) : Prop :=
  normalAtParameter D p 1 x = 0 ∧
    ∀ y, normalAtParameter D p 1 y = 0 → |x| ≤ |y|

def centeredGraphRoot (D : ℕ) (p : CoefficientParameters D) : ℝ :=
  by
    classical
    exact if h : ∃ x, ClosestRoot p x then h.choose else 0

private theorem centeredGraphRoot_spec {D : ℕ} {p : CoefficientParameters D}
    (h : ∃ x, ClosestRoot p x) : ClosestRoot p (centeredGraphRoot D p) := by
  classical
  unfold centeredGraphRoot
  rw [dif_pos h]
  exact h.choose_spec

/-- Any actual local graph family through zero, with the true local
uniqueness property of the implicit-function theorem, agrees with the
same globally defined family as a germ in the coefficient parameters. -/
theorem centeredGraphRoot_eq_local {D : ℕ} (a : NonconstantCoefficients D)
    (Γ : CoefficientParameters D → ℝ) (hΓ : ContinuousAt Γ (a,0))
    (hΓ0 : Γ (a,0) = 0)
    (hRoot : ∀ᶠ p in 𝓝 ((a,0) : CoefficientParameters D), normalAtParameter D p 1 (Γ p) = 0)
    (hUnique : ∀ᶠ u in 𝓝 ((((a,0) : CoefficientParameters D),0) : CoefficientParameters D × ℝ),
      normalAtParameter D u.1 1 u.2 = 0 → u.2 = Γ u.1) :
    centeredGraphRoot D =ᶠ[𝓝 ((a,0) : CoefficientParameters D)] Γ := by
  obtain ⟨U,hU,V,hV,hSub⟩ := mem_nhds_prod_iff.mp hUnique
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp hV
  have hNear : ∀ᶠ p in 𝓝 ((a,0) : CoefficientParameters D), |Γ p| < ε := by
    have he : Metric.ball (Γ (a,0)) ε ∈ 𝓝 (Γ (a,0)) :=
      Metric.ball_mem_nhds _ hε
    have h := hΓ.eventually he
    simpa [hΓ0,Metric.mem_ball,Real.dist_eq] using h
  filter_upwards [hNear,hRoot,hU] with p hp hr hpu
  have hMin : ClosestRoot p (Γ p) := by
    refine ⟨hr,?_⟩
    intro y hy
    by_contra! hlt
    have hyV : y ∈ V := hεV (by
      simpa [Metric.mem_ball,Real.dist_eq] using hlt.trans hp)
    have hyy := hSub (show (p,y) ∈ U ×ˢ V from ⟨hpu,hyV⟩) hy
    exact (lt_irrefl _ (hyy ▸ hlt))
  have hChoice := centeredGraphRoot_spec ⟨Γ p,hMin⟩
  apply hSub (show (p,centeredGraphRoot D p) ∈ U ×ˢ V from ⟨hpu,?_⟩) hChoice.1
  apply hεV
  simpa [Metric.mem_ball,Real.dist_eq] using (hChoice.2 (Γ p) hr).trans_lt hp

theorem centeredGraphRoot_regular {D : ℕ} (a : NonconstantCoefficients D)
    (hRoot : normalAtParameter D (a,0) 1 0 = 0)
    (hPivot : normalAtParameter D (a,0) 2 0 ≠ 0) :
    centeredGraphRoot D (a,0) = 0 ∧
    ContDiffAt ℝ ((2*D+3 : ℕ) : WithTop ℕ∞) (centeredGraphRoot D) (a,0) ∧
    (∀ᶠ p in 𝓝 ((a,0) : CoefficientParameters D),
      normalAtParameter D p 1 (centeredGraphRoot D p) = 0) := by
  obtain ⟨Γ,Ω,hΓ,hΩ,ha,hΓsmooth,hReg,hUnique,_⟩ :=
    atlasFiber_local_simpleRoot D a 0 hRoot hPivot
  have hs := hΓsmooth.contDiffAt (hΩ.mem_nhds ha)
  have hr : ∀ᶠ p in 𝓝 ((a,0) : CoefficientParameters D), normalAtParameter D p 1 (Γ p) = 0 :=
    (hΩ.eventually_mem ha).mono (fun p hp => (hReg p hp).1)
  have he := centeredGraphRoot_eq_local a Γ hs.continuousAt hΓ hr hUnique
  refine ⟨he.eq_of_nhds.trans hΓ, hs.congr_of_eventuallyEq he,?_⟩
  filter_upwards [he,hr] with p hp hq
  rwa [hp]

end PaperI.NullSlice
