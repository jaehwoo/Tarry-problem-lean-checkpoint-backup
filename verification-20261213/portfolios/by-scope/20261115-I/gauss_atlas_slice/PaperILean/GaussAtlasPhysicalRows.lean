import PaperILean.GaussAtlasOutputDet
import PaperILean.GaussAtlasSliceBlocks

/-! The actual four physical-output derivatives and their exact transverse
block in the original monomial coordinate space. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Matrix Set StrongAtlas StrongAtlasActualConstantColumn CollarNet
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert zeroInsert_single)
open NormalFiltrationComplete (Orders)
open scoped Topology BigOperators

def physicalGaussInputRows (k n : ℕ) (hdeg : n+2 ≤ k) (hn : 1 ≤ n) : Fin 4 ↪ NonconstantIndex k where
  toFun i := ⟨physicalConstraintIndex k n hdeg i,physicalConstraintIndex_ne_zero hdeg hn i⟩
  inj' := fun _ _ h => physicalConstraintIndex_injective hdeg (congrArg Subtype.val h)

private def physicalFourQuadraticEmbedding : Fin 4 ↪ Fin 6 where
  toFun := physicalFourQuadraticIndex
  inj' := by intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact (by decide : ¬ _) h)

def physicalGaussOutputRows (k : ℕ) (n : Orders k) (hn : n.val ≠ 0) (hdeg : 2 ≤ k-2*n.val)
    (w : Bool) : Fin 4 ↪ RetainedRows k w :=
  physicalFourQuadraticEmbedding.trans (quadraticGraphRowEmbedding k n hn hdeg w)

private theorem simpleSpatialJet_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E × Tangent → ℝ) (F : E) (i j : ℕ) (hC : ContDiffAt ℝ (i+j+1 : ℕ) C (F,0)) :
    DifferentiableAt ℝ (fun P => spatialTaylorCoeff i j (fun u => C (P,u))) F := by
  have h := DerivativeAtlasGraphParameter.contDiffAt_parameter_iteratedFDeriv C (F,0) 1 (i+j)
    (by simpa only [Nat.add_comm 1 (i+j)] using hC)
  have hp := (DerivativeAtlasGraphParameter.contDiffAt_tensor_apply_const h (spatialSlots i j)).comp F
    (contDiffAt_id.prodMk contDiffAt_const)
  have h' : ContDiffAt ℝ 1 (fun P => spatialTaylorCoeff i j (fun u => C (P,u))) F := by
    simpa only [spatialTaylorCoeff,smul_eq_mul,Function.comp_apply] using
      hp.const_smul (((i.factorial : ℝ)*(j.factorial : ℝ))⁻¹)
  exact h'.differentiableAt le_rfl

private theorem physicalFourRow_diff {k : ℕ} (C : FullCoefficients k × Tangent → ℝ)
    (F : FullCoefficients k) (i : Fin 4) (hC : ContDiffAt ℝ 3 C (F,0)) :
    DifferentiableAt ℝ (fun P => physicalFourJet (fun u => C (P,u)) i) F := by
  simp only [physicalFourJet_taylor]
  fin_cases i
  · exact simpleSpatialJet_diff C F 0 0 (hC.of_le (by norm_num))
  · exact simpleSpatialJet_diff C F 1 0 (hC.of_le (by exact_mod_cast Nat.le_succ 2))
  · exact simpleSpatialJet_diff C F 0 1 (hC.of_le (by exact_mod_cast Nat.le_succ 2))
  · exact simpleSpatialJet_diff C F 1 1 hC

/-- Exact actual four-row Jacobian after restoring physical graph directions.
The direction c may be any complete nonconstant parent monomial. -/
theorem actualRestoredGaussJacobian_four_rows {k m : ℕ} (n : Orders k) (hn : n.val=m-1)
    (hn0 : n.val ≠ 0) (hdegree : 2 ≤ k-2*n.val) (w : Bool)
    (a : NonconstantCoefficients k) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (hR : fixedGaussReference (2*k) d = (R : Tangent →L[ℝ] Tangent))
    (hD : DifferentiableAt ℝ (actualGaussOutput k m w d) a)
    (H : ℝ) (K : Set (GaussParameters k (GaussData (2*k))))
    (hK : NormalizedGaussComparison k (m-1) (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)) H K)
    (hq : (zeroInsert (zeroIndex k) a,d) ∈ K) (hSlice : zeroInsert (zeroIndex k) a ∈ physicalGaussSlice k n.val)
    (i : Fin 4) (c : NonconstantIndex k) :
    let κ := fun v => physicalScalar (n.val+1) (selectedPhysicalGraph k (m-1)) (zeroInsert (zeroIndex k) a,v)
    actualRestoredGaussJacobian (m := m) n hn0 hdegree w d R a (physicalGaussOutputRows k n hn0 hdegree w i) c =
      ((physicalGraphBlock κ).mulVec (rawGaussConstraints k n.val (Pi.single c.val 1))) i := by
  let C := selectedPhysicalGraph k (m-1)
  let F := zeroInsert (zeroIndex k) a
  let q : GaussParameters k (GaussData (2*k)) := (F,d)
  let I := zeroInsertContinuous k
  let h := fun P : NonconstantCoefficients k => (I P,(0:Tangent))
  let O := restoreOutputJet (quadraticGraphRowEmbedding k n hn0 hdegree w) R
  let o := physicalGaussOutputRows k n hn0 hdegree w i
  let Frow := fun P : FullCoefficients k => physicalFourJet (fun v => C (P,v)) i
  have hF3 : ContDiffAt ℝ 3 C (F,0) := (hK.graphSmooth q hq).of_le (coe_order_le (show 3 ≤ 2*k+3 by omega))
  have hI : I a = F := zeroInsertContinuous_apply k a
  have hH : Tendsto h (𝓝 a) (𝓝 (F,(0:Tangent))) := by
    have hh : ContinuousAt h a := I.continuous.continuousAt.prodMk continuousAt_const
    simpa only [ContinuousAt,h,hI] using hh
  have hEvent : (fun P => actualRestoredGaussOutput (m := m) n hn0 hdegree w d R P o) =ᶠ[𝓝 a] (Frow ∘ I) := by
    filter_upwards [hH.eventually (hF3.eventually (by norm_num))] with P hCP
    have hC' : ContDiffAt ℝ 2 C (zeroInsert (zeroIndex k) P,0) := by
      rw [← zeroInsertContinuous_apply]
      exact hCP.of_le (by exact_mod_cast Nat.le_succ 2)
    have hγ : ContDiffAt ℝ 2 (fun v => C (zeroInsert (zeroIndex k) P,v)) 0 :=
      hC'.comp (0:Tangent) (contDiffAt_const.prodMk contDiffAt_id)
    change actualRestoredGaussOutput (m := m) n hn0 hdegree w d R P
        (quadraticGraphRowEmbedding k n hn0 hdegree w (physicalFourQuadraticIndex i)) = _
    rw [restoredGaussOutput_quadratic_jet n hn hn0 hdegree w d R hR P hγ,
      quadraticGraphTaylor_physicalFour]
    simp only [Function.comp_apply,Frow,I,zeroInsertContinuous_apply]
    rfl
  have hOrig : DifferentiableAt ℝ (actualRestoredGaussOutput (m := m) n hn0 hdegree w d R) a :=
    (O : (RetainedRows k w → ℝ) →L[ℝ] (RetainedRows k w → ℝ)).differentiableAt.comp a hD
  have hProj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RetainedRows k w => ℝ) o).hasFDerivAt.comp a
    hOrig.hasFDerivAt
  have hd : DifferentiableAt ℝ Frow (I a) := by
    rw [hI]
    exact physicalFourRow_diff C F i hF3
  have hD' := hd.hasFDerivAt.comp a I.hasFDerivAt
  have he : I (Pi.single c (1:ℝ)) = Pi.single c.val 1 := by
    rw [show I=zeroInsertContinuous k from rfl,zeroInsertContinuous_apply,zeroInsert_single]
  have hProj' : fderiv ℝ (fun P => actualRestoredGaussOutput (m := m) n hn0 hdegree w d R P o) a
      (Pi.single c 1) = fderiv ℝ (actualRestoredGaussOutput (m := m) n hn0 hdegree w d R) a (Pi.single c 1) o :=
    congrArg (fun f : NonconstantCoefficients k →L[ℝ] ℝ => f (Pi.single c 1)) hProj.fderiv
  change fderiv ℝ (actualRestoredGaussOutput (m := m) n hn0 hdegree w d R) a (Pi.single c 1) o = _
  rw [← hProj',hEvent.fderiv_eq,hD'.fderiv,ContinuousLinearMap.comp_apply,he,hI]
  have hκ : normalValue k F (n.val+1) 0 ≠ 0 := by
    have h := hK.normalNonzero q hq
    have hz : (![0,0,0] : Fin 3 → ℝ)=0 := by ext j; fin_cases j <;> rfl
    rw [hn]
    simpa only [q,normalEquation,Prod.fst,Prod.snd,Pi.zero_apply,hz] using h
  have hN := (physicalGaussSlice_mem F).mp hSlice
  have hroot : ∀ᶠ v in 𝓝 (F,(0:Tangent)), physicalScalar n.val C v=0 := by rw [hn]; exact hK.graphRoot q hq
  exact congrFun (actual_physicalGauss_four_row_jacobian F (Pi.single c.val 1) hF3
    (hK.graphCenter q hq) hroot hκ hN).1 i

end PaperI.GaussAtlas
