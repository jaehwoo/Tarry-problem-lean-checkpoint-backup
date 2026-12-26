import OrbitDerivative

/-! S663–671. The Jacobian on the real two-dimensional layer and a
quantitative minor of this actual derivative. -/
noncomputable section
open Matrix
namespace PaperI.PlanarPacket

def restrictedJacobian (ξ : Fin 9 → ℝ) (τ : ℝ) (D : BinaryQuad) (a b s : ℝ) :
    Matrix (Fin 14) (Fin 2) ℝ :=
  fun r j => binaryFlatten
    (fderiv ℝ (restrictedJet ξ τ D b) (a,s) (if j = 0 then (1,0) else (0,1))) r

theorem restrictedJet_flat (ξ : Fin 9 → ℝ) (τ : ℝ) (ht : τ ≠ 0)
    (D : BinaryQuad) (a b s u w : ℝ) :
    binaryFlatten (fderiv ℝ (restrictedJet ξ τ D b) (a,s) (u,w)) =
      planarOrbitCurrentJacobian ξ τ D (state τ s ![a,b]) s *ᵥ
        ![u-b*w,τ^2*a*w,w] := by
  have hd := HasFDerivAt.fderiv (𝕜 := ℝ) (E := ℝ × ℝ)
    (F := BinaryVec × ((Fin 2 → Fin 2 → ℝ) × BinaryCubic))
    (restrictedJet_deriv ξ τ ht D a b s)
  rw [hd, ContinuousLinearMap.comp_apply,
    layerTangent_apply]
  let J := planarRawOrbitMap ξ τ D (state τ s ![a,b],s)
  unfold planarRawOrbitCurrentDifferential
  rw [binaryCoupledDifferentialCLM_apply]
  have h := binaryFullMatrix_mulVec (binaryParamEncode τ J.2.1 J.2.2 0) J.1
    ![u-b*w,τ^2*a*w,w]
  simp only [binaryFullMatrix,binaryParamTau_encode,binaryParamQ_encode,
    binaryParamC_encode,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons] at h
  exact h.symm

theorem restrictedJacobian_eq (ξ : Fin 9 → ℝ) (τ : ℝ) (ht : τ ≠ 0)
    (D : BinaryQuad) (a b s : ℝ) :
    restrictedJacobian ξ τ D a b s =
      layerMatrix (planarOrbitCurrentJacobian ξ τ D (state τ s ![a,b]) s) b (τ^2*a) := by
  ext r j
  fin_cases j <;>
    simp [restrictedJacobian,restrictedJet_flat ξ τ ht,layerMatrix,
      Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring

theorem restricted_stopped_minor
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    (C₀ c₀ : ℝ) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∃ τ₀ c A : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < c ∧ 0 < A ∧
      ∀ (τ K : ℝ) (ξ : Fin 9 → ℝ) (D : BinaryQuad) (δ a b s : ℝ),
      0 < τ → τ ≤ τ₀ → 2 ≤ K → 1/4 < δ / τ → |δ * a| ≤ C₀/4 →
      Window C₀ K (layerJet ξ τ D b a s) → ShortStop c₀ (layerJet ξ τ D b a s) →
      ∃ rows : Fin 2 ↪ Fin 14,
        c^2 * K^(-(2*A)) ≤ |((restrictedJacobian ξ τ D a b s).submatrix rows id).det| := by
  obtain ⟨τ₀,c,A,hτ₀,hτ₁,hc,hA,h⟩ := stopped_orbit_minors qe pc C₀ c₀ hC₀ hc₀
  refine ⟨τ₀,c,A,hτ₀,hτ₁,hc,hA,?_⟩
  intro τ K ξ D δ a b s hτ hτs hK hcap hm hw hs
  rw [restrictedJacobian_eq ξ τ hτ.ne']
  exact (h τ K ξ D (state τ s ![a,b]) s hτ hτs hK hw).2 hs δ a b hcap hm

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.restrictedJacobian_eq
#print axioms PaperI.PlanarPacket.restricted_stopped_minor
