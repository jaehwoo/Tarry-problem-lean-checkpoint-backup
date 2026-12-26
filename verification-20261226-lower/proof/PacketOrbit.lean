import PacketMinors
import PaperILean.PlanarOrbitCoordinateMinors
import PaperILean.BinaryQuantApplication

/-!
S645 and the minor selection in S667–671. The estimates at a point of
the enlarged stopped window are uniform in the raw phase, physical
prefactor, centre and angular lift. They use the full 14 ordered entries.
-/
noncomputable section
open Matrix
namespace PaperI.PlanarPacket

abbrev Jet := BinaryVec × BinaryQuad × BinaryCubic

def Window (C₀ K : ℝ) (J : Jet) : Prop :=
  coordinateL2Norm J.1 ≤ C₀ * K ∧
  binaryMatrixHSNorm J.2.1 + binaryCubicHSNorm J.2.2 ≤ C₀

def FullStop (c₀ : ℝ) (J : Jet) : Prop :=
  c₀ ≤ descendingSingularValues (binaryContractionMatrix J.2.1 J.2.2) 1

def ShortStop (c₀ : ℝ) (J : Jet) : Prop :=
  c₀ ≤ binaryShortContractionNorm J.2.1 J.2.2

/-- The ordered columns before subtracting the short tangent. -/
def layerMatrix (M : Matrix (Fin 14) (Fin 3) ℝ) (m₂ b : ℝ) :
    Matrix (Fin 14) (Fin 2) ℝ :=
  fun i => ![M i 0, -m₂ * M i 0 + b * M i 1 + M i 2]

theorem layer_det (τ : ℝ) (J : Jet) (m₂ b : ℝ) (r : Fin 2 → Fin 14) :
    ((layerMatrix (binaryFullOrderedMatrix τ J.1 J.2.1 J.2.2) m₂ b).submatrix r id).det =
      ((binaryCappedOrderedMatrix τ J.1 J.2.1 J.2.2 b).submatrix r id).det := by
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq, layerMatrix,
    binaryCappedOrderedMatrix, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem cap_b {C₀ τ δ m₁ : ℝ} (hτ : 0 < τ) (hcap : 1/4 < δ / τ)
    (hm : |δ * m₁| ≤ C₀/4) :
    |τ^2 * m₁| ≤ C₀ * τ := by
  have h : 1/4 * τ < δ := (lt_div_iff₀ hτ).mp hcap
  have hd : 0 < δ := by linarith
  rw [abs_mul,abs_of_pos hd] at hm
  rw [abs_mul,abs_of_pos (pow_pos hτ 2)]
  have h' := mul_le_mul_of_nonneg_right h.le (abs_nonneg m₁)
  have h'' : τ * |m₁| ≤ C₀ := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h'' hτ.le]

theorem orbit_symmetry (ξ : Fin 9 → ℝ) (τ : ℝ) (A : BinaryQuad)
    (z : BinaryVec) (s : ℝ) :
    (planarRawOrbitMap ξ τ A (z,s)).2.1.IsSymm ∧
    BinaryCubicSymmetric (planarRawOrbitMap ξ τ A (z,s)).2.2 := by
  unfold planarRawOrbitMap
  rw [← planarBinaryJetCoordinates_raw]
  obtain ⟨hQ,hC⟩ := binary_planarJet_symmetries (lowerRawToOrdinary ξ)
    (A *ᵥ z) (A * planarNormalizedOrbitMatrix τ s)
  refine ⟨?_,hC⟩
  apply Matrix.ext
  intro i j
  exact hQ j i

/-- The full-rank branch gives the same *chosen* ordinary and tangent
minor. The capped branch keeps the unadjusted layer columns. -/
theorem stopped_orbit_minors
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    (C₀ c₀ : ℝ) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∃ τ₀ c A : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < c ∧ 0 < A ∧
      ∀ (τ K : ℝ) (ξ : Fin 9 → ℝ) (D : BinaryQuad) (z : BinaryVec) (s : ℝ),
      0 < τ → τ ≤ τ₀ → 2 ≤ K →
      Window C₀ K (planarRawOrbitMap ξ τ D (z,s)) →
      (FullStop c₀ (planarRawOrbitMap ξ τ D (z,s)) →
        ∃ rows : Fin 3 ↪ Fin 14,
          c^3 * K^(-(3*A)) ≤ |((planarOrbitCurrentJacobian ξ τ D z s).submatrix rows id).det| ∧
          c^3 * K^(-(3*A)) ≤ |((planarOrbitCoordinateJacobian ξ τ D z s).submatrix rows id).det|) ∧
      (ShortStop c₀ (planarRawOrbitMap ξ τ D (z,s)) →
        ∀ δ m₁ m₂ : ℝ, 1/4 < δ / τ → |δ * m₁| ≤ C₀/4 →
        ∃ rows : Fin 2 ↪ Fin 14,
          c^2 * K^(-(2*A)) ≤
          |((layerMatrix (planarOrbitCurrentJacobian ξ τ D z s) m₂ (τ^2*m₁)).submatrix rows id).det|) := by
  obtain ⟨τ₀,c,A,hτ₀,hτ₁,hc,hA,hrank⟩ := binary_rank_estimate qe pc C₀ c₀ hC₀ hc₀
  refine ⟨τ₀,c/14,A,hτ₀,hτ₁,by positivity,hA,?_⟩
  intro τ K ξ D z s hτ hτs hK hw
  have hp : 0 < K := by linarith
  obtain ⟨hQ,hC⟩ := orbit_symmetry ξ τ D z s
  obtain ⟨hf,hs⟩ := hrank τ K _ _ _ hτ.le hτs hK hw.1 hQ hC hw.2
  have hg : 0 < c * K^(-A) := by positivity
  have hpowers (n : ℕ) : (c / 14)^n * K^(-((n:ℝ) * A)) = (c * K^(-A)/14)^n := by
    rw [show -((n:ℝ)*A) = -A * n by ring,Real.rpow_mul_natCast hp.le,← mul_pow]
    congr 1
    ring
  constructor
  · intro stop
    obtain ⟨rows,hrows⟩ := minor_three _ hg (hf stop)
    have he : (c/14)^3*K^(-(3*A)) = (c * K^(-A)/14)^3 := by
      simpa using hpowers 3
    rw [he]
    exact ⟨rows,hrows,by rw [planarOrbitCoordinateJacobian_minor ξ τ hτ.ne' D z s rows]; exact hrows⟩
  · intro stop δ m₁ m₂ hcap hm
    obtain ⟨rows,hrows⟩ := minor_two _ hg (hs stop _ (cap_b hτ hcap hm))
    have he : (c/14)^2*K^(-(2*A)) = (c * K^(-A)/14)^2 := by
      simpa using hpowers 2
    refine ⟨rows,?_⟩
    rw [he,planarOrbitCurrentJacobian,layer_det τ (planarRawOrbitMap ξ τ D (z,s))]
    exact hrows
end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.stopped_orbit_minors
