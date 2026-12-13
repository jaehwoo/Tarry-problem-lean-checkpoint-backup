import PaperILean.GaussAtlasInputBasis
import PaperILean.GaussAtlasQuadraticRestoration

/-! Restore the complete physical quadratic graph jet within the retained
rows, preserving every other scalar and higher graph coordinate. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Matrix Set StrongAtlas StrongAtlasActualConstantColumn
open NormalFiltrationComplete (Orders)
open scoped Topology BigOperators

private def updateQuadratic {I : Type} (e : Fin 6 ↪ I) (q : Fin 6 → ℝ) (v : I → ℝ) : I → ℝ := by
  classical
  exact fun r => if h : r ∈ Set.range e then q ((Equiv.ofInjective e e.injective).symm ⟨r,h⟩) else v r

private theorem updateQuadratic_at {I : Type} (e : Fin 6 ↪ I) (q : Fin 6 → ℝ) (v : I → ℝ) (i : Fin 6) :
    updateQuadratic e q v (e i) = q i := by
  classical
  rw [updateQuadratic,dif_pos (Set.mem_range_self i)]
  have h := (Equiv.ofInjective e e.injective).symm_apply_apply i
  exact congrArg q h

private theorem updateQuadratic_out {I : Type} (e : Fin 6 ↪ I) (q : Fin 6 → ℝ) (v : I → ℝ) (i : I)
    (hi : i ∉ Set.range e) : updateQuadratic e q v i = v i := by
  classical
  rw [updateQuadratic,dif_neg hi]

private def liftedQuadratic {I : Type} (e : Fin 6 ↪ I) (L : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)) :
    (I → ℝ) ≃ₗ[ℝ] (I → ℝ) where
  toFun v := updateQuadratic e (L (fun i => v (e i))) v
  invFun v := updateQuadratic e (L.symm (fun i => v (e i))) v
  map_add' v w := by
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      simp only [updateQuadratic_at,Pi.add_apply]
      change L ((fun i => v (e i))+(fun i => w (e i))) j = _
      rw [map_add]
      rfl
    · simp [updateQuadratic_out,hi]
  map_smul' a v := by
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      simp only [updateQuadratic_at,Pi.smul_apply,RingHom.id_apply]
      change L (a • (fun i => v (e i))) j = _
      rw [map_smul]
      rfl
    · simp [updateQuadratic_out,hi]
  left_inv v := by
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      simp_rw [updateQuadratic_at,LinearEquiv.symm_apply_apply]
    · simp [updateQuadratic_out,hi]
  right_inv v := by
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      simp_rw [updateQuadratic_at,LinearEquiv.apply_symm_apply]
    · simp [updateQuadratic_out,hi]

/-- Complete ambient output coordinate change, supported only on the six
quadratic graph rows. Its inverse uses the same block. -/
def restoreOutputJet {I : Type} [Fintype I] (e : Fin 6 ↪ I) (R : Tangent ≃L[ℝ] Tangent) :
    (I → ℝ) ≃L[ℝ] (I → ℝ) := (liftedQuadratic e (quadraticGraphRestoration R)).toContinuousLinearEquiv

theorem restoreOutputJet_apply_in {I : Type} [Fintype I] (e : Fin 6 ↪ I) (R : Tangent ≃L[ℝ] Tangent)
    (v : I → ℝ) (i : Fin 6) : restoreOutputJet e R v (e i) =
      quadraticGraphRestorationContinuous R (fun j => v (e j)) i := updateQuadratic_at e _ _ i

theorem restoreOutputJet_apply_out {I : Type} [Fintype I] (e : Fin 6 ↪ I) (R : Tangent ≃L[ℝ] Tangent)
    (v : I → ℝ) (i : I) (hi : i ∉ Set.range e) : restoreOutputJet e R v i = v i :=
  updateQuadratic_out e _ _ _ hi

theorem restoreOutputJet_inverse_bound {I : Type} [Fintype I] (e : Fin 6 ↪ I) (R : Tangent ≃L[ℝ] Tangent)
    (H : ℝ) (hH : 1 ≤ H) (hR : ‖(R : Tangent →L[ℝ] Tangent)‖ ≤ H)
    (hRi : ‖(R.symm : Tangent →L[ℝ] Tangent)‖ ≤ H) :
    ‖((restoreOutputJet e R).symm : (I → ℝ) →L[ℝ] (I → ℝ))‖ ≤ 6*H^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖updateQuadratic e ((quadraticGraphRestoration R).symm (fun j => v (e j))) v‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    rw [updateQuadratic_at]
    have hsub : ‖(fun s => v (e s) : Fin 6 → ℝ)‖ ≤ ‖v‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr (fun s => norm_le_pi_norm v (e s))
    let L := ((quadraticGraphRestorationContinuous R).symm : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ))
    have hL : ‖L‖ ≤ 6*H^2 := (quadraticGraphRestoration_bounds R H hH hR hRi).2
    exact (norm_le_pi_norm (L (fun s => v (e s))) j).trans
      ((L.le_opNorm _).trans (mul_le_mul hL hsub (norm_nonneg _) (by positivity)))
  · rw [updateQuadratic_out e _ _ _ hi]
    apply (norm_le_pi_norm v i).trans
    apply le_mul_of_one_le_left (norm_nonneg v)
    have h : 1 ≤ H^2 := one_le_pow₀ hH
    nlinarith

def actualRestoredGaussOutput {k m : ℕ} (n : Orders k) (hn0 : n.val ≠ 0)
    (hdegree : 2 ≤ k-2*n.val) (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) :
    NonconstantCoefficients k → RetainedRows k w → ℝ :=
  (restoreOutputJet (quadraticGraphRowEmbedding k n hn0 hdegree w) R) ∘ actualGaussOutput k m w d

theorem restoredGaussOutput_quadratic_jet {k m : ℕ} (n : Orders k) (hn : n.val=m-1) (hn0 : n.val ≠ 0)
    (hdegree : 2 ≤ k-2*n.val) (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent)
    (hR : fixedGaussReference (2*k) d = (R : Tangent →L[ℝ] Tangent)) (a : NonconstantCoefficients k)
    (hC : ContDiffAt ℝ 2 (fun v => selectedPhysicalGraph k (m-1) (StrongAtlasFixedQuotientAlgebra.zeroInsert
      (StrongAtlasFixedQuotientInterfaces.zeroIndex k) a,v)) 0) (i : Fin 6) :
    actualRestoredGaussOutput (m := m) n hn0 hdegree w d R a (quadraticGraphRowEmbedding k n hn0 hdegree w i) =
      quadraticGraphTaylor (fun v => selectedPhysicalGraph k (m-1) (StrongAtlasFixedQuotientAlgebra.zeroInsert
        (StrongAtlasFixedQuotientInterfaces.zeroIndex k) a,v)) i := by
  unfold actualRestoredGaussOutput actualGaussOutput
  simp only [Function.comp_apply]
  rw [restoreOutputJet_apply_in,hR]
  exact congrFun (gaussAtlas_restore_quadraticRows n hn hn0 hdegree w _ _ _ R a hC) i

def actualRestoredGaussJacobian {k m : ℕ} (n : Orders k) (hn0 : n.val ≠ 0) (hdegree : 2 ≤ k-2*n.val)
    (w : Bool) (d : GaussData (2*k)) (R : Tangent ≃L[ℝ] Tangent) (a : NonconstantCoefficients k) :
    Matrix (RetainedRows k w) (NonconstantIndex k) ℝ :=
  fun i j => fderiv ℝ (actualRestoredGaussOutput (m := m) n hn0 hdegree w d R) a (Pi.single j 1) i

end PaperI.GaussAtlas
