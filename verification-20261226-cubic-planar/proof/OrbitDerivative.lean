import PacketLayer

/-! S663–671. Differentiation of the actual two-variable jet on a
fixed long-coordinate layer, in the real angular lift. -/
noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace PaperI.PlanarPacket

private def matAct : BinaryQuad →L[ℝ] BinaryVec →L[ℝ] BinaryVec :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => LinearMap.toContinuousLinearMap M.mulVecLin
    map_add' := by
      intro M N
      apply ContinuousLinearMap.ext
      intro x
      exact Matrix.add_mulVec M N x
    map_smul' := by
      intro c M
      apply ContinuousLinearMap.ext
      intro x
      exact Matrix.smul_mulVec_assoc c M x }

private def shortT : (ℝ × ℝ) →L[ℝ] BinaryVec :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ![1,0]

private theorem shortT_apply (q : ℝ × ℝ) : shortT q = ![q.1,0] := by
  change q.1 • (![1,0] : BinaryVec) = _
  funext i
  fin_cases i <;> simp

def layerTangent (τ a b : ℝ) : (ℝ × ℝ) →L[ℝ] BinaryAffineJetParameter :=
  (shortT + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (binaryN τ *ᵥ ![a,b])).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem layerTangent_apply (τ a b u w : ℝ) :
    layerTangent τ a b (u,w) = (![u-b*w,τ^2*a*w],w) := by
  apply Prod.ext
  · change shortT (u,w) + w • (binaryN τ *ᵥ ![a,b]) = _
    rw [shortT_apply]
    funext i
    fin_cases i <;>
      simp [binaryN,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  · rfl

def layerState (τ b : ℝ) (q : ℝ × ℝ) : BinaryAffineJetParameter :=
  (state τ q.2 ![q.1,b],q.2)

theorem layerState_deriv (τ : ℝ) (ht : τ ≠ 0) (a b s : ℝ) :
    HasFDerivAt (layerState τ b)
      ((binaryFrameTangentCLM (planarNormalizedOrbitMatrix τ s)).comp
        (layerTangent τ a b)) (a,s) := by
  have hm : HasFDerivAt (fun q : ℝ × ℝ => (![q.1,b] : BinaryVec)) shortT (a,s) := by
    have he : (fun q : ℝ × ℝ => (![q.1,b] : BinaryVec)) =
        fun q : ℝ × ℝ => shortT q + ![0,b] := by
      funext q i
      rw [shortT_apply]
      fin_cases i <;> simp
    rw [he]
    exact shortT.hasFDerivAt.add_const _
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := (a,s))
  have hg := (hasDerivAt_planarNormalizedOrbitMatrix τ s ht).hasFDerivAt.comp (a,s) hs
  have h := (((matAct.hasFDerivAt.comp (a,s) hg).clm_apply hm).prodMk hs)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  let G := planarNormalizedOrbitMatrix τ s
  apply Prod.ext
  · change G *ᵥ shortT q + (q.2 • (G * binaryN τ)) *ᵥ ![a,b] =
      G *ᵥ (shortT q + q.2 • (binaryN τ *ᵥ ![a,b]))
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.smul_mulVec_assoc,Matrix.mulVec_mulVec]
  · rfl

def restrictedJet (ξ : Fin 9 → ℝ) (τ : ℝ) (D : BinaryQuad) (b : ℝ) (q : ℝ × ℝ) :
    BinaryAffineJetOutput :=
  planarRawOrbitMap ξ τ D (layerState τ b q)

theorem restrictedJet_deriv (ξ : Fin 9 → ℝ) (τ : ℝ) (ht : τ ≠ 0) (D : BinaryQuad)
    (a b s : ℝ) :
    HasFDerivAt (restrictedJet ξ τ D b)
      ((planarRawOrbitCurrentDifferential ξ τ D (state τ s ![a,b]) s).comp
        (layerTangent τ a b)) (a,s) := by
  have h := (hasFDerivAt_planarRawOrbitMap ξ τ ht D (state τ s ![a,b]) s).comp
    (a,s) (layerState_deriv τ ht a b s)
  rw [ContinuousLinearMap.comp_assoc,← ContinuousLinearMap.comp_assoc
      (binaryFrameTangentCLM _),planarOrbitTangent_inverse_left τ s ht,
    ContinuousLinearMap.id_comp] at h
  exact h

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.layerState_deriv
#print axioms PaperI.PlanarPacket.restrictedJet_deriv
