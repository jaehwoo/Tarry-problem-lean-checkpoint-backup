import PaperILean.GaussAtlasComplete
import PaperILean.GaussAtlasAmbient

/-! The actual nonconstant atlas on ambient complete-coefficient
neighborhoods, with the same chart as on the normalization slice. -/

noncomputable section
namespace PaperI.GaussAtlas

open Filter Metric Set CollarNet StrongAtlas StrongAtlasActualConstantColumn
open IteratedNormalFiltrationBasis (FullIndex)
open StrongAtlasFixedQuotientInterfaces (zeroIndex nonconstantIndexEquiv)
open StrongAtlasFixedQuotientAlgebra (zeroInsert zeroInsert_drop)
open scoped Topology

private theorem fullGaussAtlas_contDiffAt_of_jointRows {k m : ℕ} (w : Bool)
    (C Y : FullCoefficients k × Tangent → ℝ) (F : FullCoefficients k) (d : GaussData (2*k))
    (hS : ∀ r : Rows k, ContDiffAt ℝ (2*k+1 : ℕ) (parametricAtlasRow k (m-1) r.1.val C Y) ((F,d),0)) :
    ContDiffAt ℝ 1 (fullGaussAtlas k m w C Y (fixedGaussSeed k (2*k) d) (fixedGaussReference (2*k) d)) F := by
  apply contDiffAt_pi.mpr
  intro r
  let S := parametricAtlasRow k (m-1) r.1.val C Y
  let i := (rowPair w r).1
  let j := (rowPair w r).2
  have hs : ContDiffAt ℝ (i+j+1 : ℕ) S ((F,d),0) := (hS r).of_le
    (coe_order_le (Nat.add_le_add_right (rowPair_totalOrder w r) 1))
  have ht := DerivativeAtlasGraphParameter.contDiffAt_parameter_iteratedFDeriv S ((F,d),0) 1 (i+j)
    (by simpa only [Nat.add_comm 1 (i+j)] using hs)
  have hread := (DerivativeAtlasGraphParameter.contDiffAt_tensor_apply_const ht (spatialSlots i j)).comp
      (F,d) (contDiffAt_id.prodMk contDiffAt_const)
  let U := fun z : GaussParameters k (GaussData (2*k)) => spatialTaylorCoeff i j (fun u => S (z,u))
  have hT : ContDiffAt ℝ 1 U (F,d) := by
    simpa only [U,spatialTaylorCoeff,Function.comp_apply,smul_eq_mul] using
      hread.const_smul (((i.factorial : ℝ)*(j.factorial : ℝ))⁻¹)
  have hI : ContDiffAt ℝ 1 (fun P : FullCoefficients k => (P,d)) F := contDiffAt_id.prodMk contDiffAt_const
  have hF : ContDiffAt ℝ 1 (fun P : FullCoefficients k =>
      spatialTaylorCoeff i j (fun u => S ((P,d),u))) F := by
    change ContDiffAt ℝ 1 (U ∘ fun P : FullCoefficients k => (P,d)) F
    exact hT.comp F hI
  have hEq : (fun P => fullGaussAtlas k m w C Y (fixedGaussSeed k (2*k) d)
      (fixedGaussReference (2*k) d) P r) = fun P => spatialTaylorCoeff i j (fun u => S ((P,d),u)) := by
    funext P
    change spatialTaylorCoeff i j (fun u => rowGerm _ C Y _ _ r (P,u)) = spatialTaylorCoeff i j (fun u => S ((P,d),u))
    rw [show (fun u => S ((P,d),u)) = _ from funext
      (fun u => parametricAtlasRow_eq_fixed k m (m-1) rfl C Y d P u r)]
  rw [hEq]
  exact hF

/-- The constant-column deletion is exact also off the physical slice,
where the graph and scalar evaluation centers need not coincide. -/
theorem actualReducedReferenceJacobian_det_ambient {k m : ℕ} (hm : 2 ≤ m) (w : Bool)
    (a : NonconstantCoefficients k) (d : GaussData (2*k)) (G : Tangent ≃L[ℝ] Tangent)
    (hS : ∀ r : Rows k, ContDiffAt ℝ (2*k+1 : ℕ)
      (parametricAtlasRow k (m-1) r.1.val (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1)))
        ((zeroInsert (zeroIndex k) a,d),0)) :
    |(actualReducedReferenceJacobian k m w a d G).det| =
      |atlasDet (coefficientGauge k) (externalGaussJacobian k (m-1) w (selectedPhysicalGraph k (m-1))
        (selectedGaussInverse k (m-1)) (zeroInsert (zeroIndex k) a,d) (referenceBasis k G))| := by
  let F := zeroInsert (zeroIndex k) a
  let C := selectedPhysicalGraph k (m-1)
  let Y := selectedGaussInverse k (m-1)
  let ψ := fixedGaussSeed k (2*k) d
  let R := fixedGaussReference (2*k) d
  let V := referenceBasis k G
  let M := externalGaussJacobian k (m-1) w C Y (F,d) V
  have hDiff := fullGaussAtlas_contDiffAt_of_jointRows (m := m) w C Y F d hS
  have hM (r : Rows k) (c : FullIndex k) := externalGaussJacobian_entry (m := m) rfl w C Y F d V r c (hS r)
  have hConst (r : Rows k) : M r (zeroIndex k) = (Pi.single (constantRow k w) 1 : Rows k → ℝ) r := by
    change externalGaussJacobian k (m-1) w C Y (F,d) V r (zeroIndex k)=_
    rw [hM r (zeroIndex k),show V (zeroIndex k)=Pi.single (zeroIndex k) 1 from referenceFullEquiv_symm_constant k G]
    exact actualGaussAtlas_constant_column hm w ψ R F r (hDiff.differentiableAt le_rfl)
  have he : actualReducedReferenceJacobian k m w a d G = Matrix.of fun r c : RetainedRows k w =>
      M r.val (constantGaussGauge k w c.val) := by
    ext r c
    let t := constantGaussGauge k w c.val
    have ht : t ≠ zeroIndex k := by
      dsimp only [t]
      rw [constantGaussGauge_retained]
      exact ((nonconstantIndexEquiv k) (retainedRowsEquiv k w c)).property
    have hi : zeroInsertContinuous k (dropConstant k (V t)) = V t := by
      rw [zeroInsertContinuous_apply]
      change zeroInsert (zeroIndex k) (fun i => V t i.val)=V t
      have hV0 : V t (zeroIndex k)=0 := by
        dsimp only [V]
        rw [referenceBasis_preserves_constantCoeff k G t]
        simp [Pi.single_apply,ht.symm]
      have hz : (Pi.single (zeroIndex k) (0:ℝ) : FullCoefficients k)=0 := by
        ext i
        simp [Pi.single_apply]
      rw [zeroInsert_drop,hV0,hz,sub_zero]
    have hDer := (gaussAtlas_fderiv w C Y ψ R a hDiff).fderiv
    change fderiv ℝ (gaussAtlas k m w C Y ψ R) a (dropConstant k (V t)) r = M r.val t
    rw [hDer]
    change (fderiv ℝ (fullGaussAtlas k m w C Y ψ R) F) (zeroInsertContinuous k (dropConstant k (V t))) r.val = _
    rw [hi]
    have hrow : (fderiv ℝ (fullGaussAtlas k m w C Y ψ R) F) (V t) r.val =
        fderiv ℝ (fun P => fullGaussAtlas k m w C Y ψ R P r.val) F (V t) := by
      have hh := (ContinuousLinearMap.proj r.val).hasFDerivAt.comp F (hDiff.differentiableAt le_rfl).hasFDerivAt
      exact congrArg (fun T : FullCoefficients k →L[ℝ] ℝ => T (V t)) hh.fderiv.symm
    rw [hrow]
    exact (hM r.val t).symm
  rw [he,← atlasDet_remove_global_constant w M hConst,atlasDet_abs_gauge _ (coefficientGauge k)]

private theorem ambient_contDiffRows {k n : ℕ} {C Y : FullCoefficients k × Tangent → ℝ}
    {q : GaussParameters k (GaussData (2*k))}
    (hS : ∀ r : Rows k, ContDiffAt ℝ (2*k+2 : ℕ) (parametricAtlasRow k n r.1.val C Y) (q,0)) :
    ∀ᶠ z in 𝓝 q, ∀ r : Rows k, ContDiffAt ℝ (2*k+1 : ℕ) (parametricAtlasRow k n r.1.val C Y) (z,0) := by
  apply Filter.eventually_all.mpr
  intro r
  let N := (2*k+1 : ℕ)
  have h := (hS r).of_le (coe_order_le (show N ≤ 2*k+2 by dsimp [N]; omega))
  obtain ⟨s,hs,hxs,hf⟩ := h.contDiffOn' (m := (N : WithTop ℕ∞)) le_rfl (by simp)
  have ht : ContDiffOn ℝ N (parametricAtlasRow k n r.1.val C Y) s := by
    simpa only [Set.insert_eq_of_mem (Set.mem_univ _),Set.univ_inter] using hf
  have hI : ContinuousAt (fun z : GaussParameters k (GaussData (2*k)) => (z,(0:Tangent))) q :=
    continuousAt_id.prodMk continuousAt_const
  exact (hI.eventually (hs.eventually_mem hxs)).mono fun z hz => (ht (z,0) hz).contDiffAt (hs.mem_nhds hz)

theorem actual_completeGaussAtlas_ambient_lower {k m : ℕ} (hm : 2 ≤ m) (w : Bool)
    (q : GaussParameters k (GaussData (2*k))) (G : Tangent ≃L[ℝ] Tangent)
    (H δ : ℝ) (hH : 1 ≤ H) (hδ : 0 < δ) (hG : ∀ c : FullIndex k, ‖referenceBasis k G c‖ ≤ H)
    (hS : ∀ r : Rows k, ContDiffAt ℝ (2*k+2 : ℕ) (parametricAtlasRow k (m-1) r.1.val
      (selectedPhysicalGraph k (m-1)) (selectedGaussInverse k (m-1))) (q,0))
    (hDet : δ ≤ |atlasDet (coefficientGauge k) (externalGaussJacobian k (m-1) w (selectedPhysicalGraph k (m-1))
      (selectedGaussInverse k (m-1)) q (referenceBasis k G))|) :
    ∃ (D : ℝ) (s : ℕ) (ε : ℝ), 1 ≤ D ∧ 0 < ε ∧
      ∀ (a : NonconstantCoefficients k) (d : GaussData (2*k)),
        (zeroInsert (zeroIndex k) a,d) ∈ ball q ε →
        (δ/2)/(1+D*(H+1)^(s+1)) ≤ |atlasDet (retainedCoefficientGauge k w) (actualGaussStandardJacobian k m w a d)| := by
  obtain ⟨D,hD,s,hStd⟩ := actualGaussStandardJacobian_bound_from_reference k w
  obtain ⟨ε,hε,hBall⟩ := externalGaussJacobian_ambient_neighborhood (m := m) w (selectedPhysicalGraph k (m-1))
    (selectedGaussInverse k (m-1)) q (referenceBasis k G) hS δ hδ hDet
  obtain ⟨ρ,hρ,hB⟩ := Metric.eventually_nhds_iff_ball.mp (ambient_contDiffRows hS)
  refine ⟨D,s,min ε ρ,hD,lt_min hε hρ,?_⟩
  intro a d hq
  have hq₁ := ball_subset_ball (min_le_left ε ρ) hq
  have hq₂ := ball_subset_ball (min_le_right ε ρ) hq
  have ha : δ/2 ≤ |(actualReducedReferenceJacobian k m w a d G).det| := by
    rw [actualReducedReferenceJacobian_det_ambient hm w a d G (hB _ hq₂)]
    exact (hBall _ hq₁).1
  exact hStd m a d G H _ hH hG ha

end PaperI.GaussAtlas
