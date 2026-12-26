import SlopeSmooth

/-! A scalar test for the total characteristic rate. Off the differentiability
locus the Fréchet derivative is zero. Testing just the characteristic
direction would miss that convention. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open BoundedCharacteristic Asymptotics

def LinearTest (d : Plane → ℝ) (p : Plane) (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y z : ℝ, dist (y,z) p < δ →
    |d (y,z) - d p - (a * (y-p.1) + b * (z-p.2))| ≤ ε * dist (y,z) p

def rateTangent (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem rate_decompose (L : Plane →L[ℝ] ℝ) :
    L = rateTangent (L (1,0)) (L (0,1)) := by
  apply ContinuousLinearMap.ext
  intro q
  have h : q = q.1 • ((1,0) : Plane) + q.2 • ((0,1) : Plane) := by
    ext <;> simp
  change L q = L (1,0) * q.1 + L (0,1) * q.2
  exact (congrArg L h).trans (by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm q.1,mul_comm q.2])

theorem linearTest_iff (d : Plane → ℝ) (p : Plane) (a b : ℝ) :
    LinearTest d p a b ↔ HasFDerivAt d (rateTangent a b) p := by
  rw [HasFDerivAt,hasFDerivAtFilter_iff_isLittleO,isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hq⟩ := h ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩
    rintro ⟨y,z⟩ hy
    have hh := hq y z hy
    rw [Real.norm_eq_abs]
    rw [dist_eq_norm] at hh
    exact hh
  · intro h ε hε
    obtain ⟨δ,hδ,hq⟩ := Metric.eventually_nhds_iff.mp (h hε)
    refine ⟨δ,hδ,?_⟩
    intro y z hy
    have hh := hq (y:=(y,z)) hy
    rw [Real.norm_eq_abs] at hh
    rw [dist_eq_norm]
    exact hh

theorem rate_criterion (d : Plane → ℝ) (p : Plane) (t : ℝ) :
    t = PaperII.QuarticConnection.nullRate d p ↔
      (∃ a b : ℝ, LinearTest d p a b ∧ t = a * d p + b) ∨
      (¬ (∃ a b : ℝ, LinearTest d p a b) ∧ t = 0) := by
  have eval (a b : ℝ) (h : LinearTest d p a b) :
      PaperII.QuarticConnection.nullRate d p = a * d p + b := by
    rw [PaperII.QuarticConnection.nullRate,((linearTest_iff d p a b).mp h).fderiv]
    change a * d p + b * 1 = _
    rw [mul_one]
  have off (h : ¬∃ a b : ℝ, LinearTest d p a b) :
      PaperII.QuarticConnection.nullRate d p = 0 := by
    have hn : ¬DifferentiableAt ℝ d p := by
      intro hd
      have hh := hd.hasFDerivAt
      rw [rate_decompose (fderiv ℝ d p)] at hh
      exact h ⟨_,_,(linearTest_iff d p _ _).mpr hh⟩
    simp only [PaperII.QuarticConnection.nullRate,fderiv_zero_of_not_differentiableAt hn,
      ContinuousLinearMap.zero_apply]
  constructor
  · intro ht
    by_cases h : ∃ a b : ℝ, LinearTest d p a b
    · obtain ⟨a,b,hab⟩ := h
      exact Or.inl ⟨a,b,hab,ht.trans (eval a b hab)⟩
    · exact Or.inr ⟨h,ht.trans (off h)⟩
  · rintro (⟨a,b,hab,ht⟩|⟨h,ht⟩)
    · exact ht.trans (eval a b hab).symm
    · exact ht.trans (off h).symm

#print axioms rate_criterion
end PaperI.FullParentCore.Planar
