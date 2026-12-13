import PaperILean.StrongAtlasActualVariations

noncomputable section

namespace PaperI.StrongAtlas

open Filter
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity

attribute [local irreducible] normalValue

theorem graphInSeed_joint_contDiffAt (D : ℕ) (n : ℕ) (F : FullCoefficients D)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent)
    (hψ0 : ψ 0 = 0) (hψ : ContDiffAt ℝ n ψ 0)
    (hΓ : ContDiffAt ℝ n Γ (baseParameter D F)) :
    ContDiffAt ℝ n (fun q : FullCoefficients D × Tangent => graphInSeed D ψ Γ q.1 q.2) (F,0) := by
  have hF : ContDiffAt ℝ n (fun q : FullCoefficients D × Tangent => dropConstant D q.1) (F,0) := by
    apply contDiffAt_pi.mpr
    intro i
    exact (contDiff_apply ℝ ℝ i.val).contDiffAt.comp (F,0) contDiffAt_fst
  have hT : ContDiffAt ℝ n (fun q : FullCoefficients D × Tangent => ψ q.2) (F,0) :=
    hψ.comp (F,0) contDiffAt_snd
  have hΓ' : ContDiffAt ℝ n Γ (dropConstant D F,ψ 0) := by
    simpa only [hψ0,baseParameter] using hΓ
  exact hΓ'.comp (F,0) (hF.prodMk hT)

private def physicalInSeed (D : ℕ) (Γ : CoefficientParameters D → ℝ)
    (ψ : Tangent → Tangent) (q : FullCoefficients D × Tangent) : Fin 3 → ℝ :=
  ![graphInSeed D ψ Γ q.1 q.2,ψ q.2 0,ψ q.2 1]

private theorem physicalInSeed_contDiffAt (D n : ℕ) (F : FullCoefficients D)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent)
    (hψ0 : ψ 0 = 0) (hψ : ContDiffAt ℝ n ψ 0)
    (hΓ : ContDiffAt ℝ n Γ (baseParameter D F)) :
    ContDiffAt ℝ n (physicalInSeed D Γ ψ) (F,0) := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact graphInSeed_joint_contDiffAt D n F Γ ψ hψ0 hψ hΓ
  · change ContDiffAt ℝ n (fun q : FullCoefficients D × Tangent => ψ q.2 0) (F,0)
    exact ((contDiffAt_pi.mp hψ) 0).comp (F,0) contDiffAt_snd
  · change ContDiffAt ℝ n (fun q : FullCoefficients D × Tangent => ψ q.2 1) (F,0)
    exact ((contDiffAt_pi.mp hψ) 1).comp (F,0) contDiffAt_snd

private theorem normalValue_contDiffAt_comp_of_joint (D r : ℕ) (n : WithTop ℕ∞)
    (F : FullCoefficients D)
    (x : FullCoefficients D × Tangent → Fin 3 → ℝ) (hx : ContDiffAt ℝ n x (F,0)) :
    ContDiffAt ℝ n (fun q : FullCoefficients D × Tangent => normalValue D q.1 r (x q)) (F,0) := by
  have hpair : ContDiffAt ℝ n
    (fun q : FullCoefficients D × Tangent => (q.1,x q)) (F,0) := contDiffAt_fst.prodMk hx
  exact ContDiffAt.comp (g := fun p : FullCoefficients D × (Fin 3 → ℝ) =>
    normalValue D p.1 r p.2) (f := fun q => (q.1,x q)) (F,0)
    (normalValue_joint_contDiff D r n).contDiffAt hpair

theorem scalarInSeed_joint_contDiffAt (D r n : ℕ) (F : FullCoefficients D)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent)
    (hψ0 : ψ 0 = 0) (hψ : ContDiffAt ℝ n ψ 0)
    (hΓ : ContDiffAt ℝ n Γ (baseParameter D F)) :
    ContDiffAt ℝ n
      (fun q : FullCoefficients D × Tangent => scalarInSeed D ψ Γ q.1 r q.2) (F,0) := by
  change ContDiffAt ℝ n (fun q : FullCoefficients D × Tangent =>
    normalValue D q.1 r (physicalInSeed D Γ ψ q)) (F,0)
  exact normalValue_contDiffAt_comp_of_joint D r n F (physicalInSeed D Γ ψ)
    (physicalInSeed_contDiffAt D n F Γ ψ hψ0 hψ hΓ)

private theorem spatialTaylorCoeff_parameter_contDiffAt (D : ℕ)
    (S : FullCoefficients D × Tangent → ℝ) (F : FullCoefficients D) (i j : ℕ)
    (hS : ContDiffAt ℝ (i+j+1 : ℕ) S (F,0)) :
    ContDiffAt ℝ 1 (fun P => spatialTaylorCoeff i j (fun u => S (P,u))) F := by
  have h := DerivativeAtlasGraphParameter.contDiffAt_parameter_iteratedFDeriv S
    (F,0) 1 (i+j) (by simpa only [Nat.add_comm 1 (i+j)] using hS)
  have hread := (DerivativeAtlasGraphParameter.contDiffAt_tensor_apply_const h
    (spatialSlots i j)).comp F (contDiffAt_id.prodMk contDiffAt_const)
  simpa only [spatialTaylorCoeff,smul_eq_mul,Function.comp_apply] using
    hread.const_smul (((i.factorial : ℝ) * (j.factorial : ℝ))⁻¹)

/-- A fixed tangential seed of its displayed order suffices for the actual
coefficient readout. Joint C^(2D+1) is unnecessary for the seed itself:
after using the chain rule one can use its smooth degree-2D Taylor polynomial
as a finite-jet representative. This lemma gives the joint version used
with such a representative. -/
theorem actualOutput_joint_contDiffAt (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent) (F : FullCoefficients D)
    (hψ0 : ψ 0 = 0) (hψ : ContDiffAt ℝ (2*D+1 : ℕ) ψ 0)
    (hΓ : ContDiffAt ℝ (2*D+1 : ℕ) Γ (baseParameter D F)) :
    ContDiffAt ℝ 1 (actualOutput D w ψ Γ) F := by
  apply contDiffAt_pi.mpr
  intro row
  let n := row.val.2.1 + row.val.2.2 + 1
  have hn : (n : WithTop ℕ∞) ≤ (2*D+1 : ℕ) := by
    exact_mod_cast Nat.add_le_add_right (selectedRow_tangent_order_le D hD w row) 1
  conv in actualOutput D w ψ Γ _ row => rw [actualOutput_apply]
  split_ifs
  · exact spatialTaylorCoeff_parameter_contDiffAt D _ F _ _
      (graphInSeed_joint_contDiffAt D n F Γ ψ hψ0 (hψ.of_le hn) (hΓ.of_le hn))
  · exact spatialTaylorCoeff_parameter_contDiffAt D _ F _ _
      (scalarInSeed_joint_contDiffAt D row.val.1 n F Γ ψ hψ0 (hψ.of_le hn) (hΓ.of_le hn))

theorem actualOutput_row_fderiv (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent) (F R : FullCoefficients D)
    (hψ0 : ψ 0 = 0) (hψ : ContDiffAt ℝ (2*D+1 : ℕ) ψ 0)
    (hΓ : ContDiffAt ℝ (2*D+1 : ℕ) Γ (baseParameter D F))
    (Ω : Set (CoefficientParameters D)) (hΩ : IsOpen Ω)
    (hbase : baseParameter D F ∈ Ω)
    (hΓOn : ContDiffOn ℝ (2*D+1 : ℕ) Γ Ω)
    (row : SelectedRow w D) :
    (fderiv ℝ (actualOutput D w ψ Γ) F) R row =
      if row.val.1 = 1 then
        spatialTaylorCoeff row.val.2.1 row.val.2.2 (fun u => directionGraph D Γ F R (ψ u))
      else
        spatialTaylorCoeff row.val.2.1 row.val.2.2 (fun u =>
          normalValue D R row.val.1 ![graphInSeed D ψ Γ F u,ψ u 0,ψ u 1] +
            scalarInSeed D ψ Γ F (row.val.1+1) u * directionGraph D Γ F R (ψ u)) := by
  let n := row.val.2.1 + row.val.2.2 + 1
  have hn : (n : WithTop ℕ∞) ≤ (2*D+1 : ℕ) := by
    exact_mod_cast Nat.add_le_add_right (selectedRow_tangent_order_le D hD w row) 1
  have hG := (actualOutput_joint_contDiffAt D hD w Γ ψ F hψ0 hψ hΓ).differentiableAt le_rfl
  let L : (SelectedRow w D → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj row
  have hD' := (L.hasFDerivAt.comp F hG.hasFDerivAt).fderiv
  have hRead : (fderiv ℝ (fun P => actualOutput D w ψ Γ P row) F) R =
      (fderiv ℝ (actualOutput D w ψ Γ) F) R row := by
    exact congrArg (fun C : FullCoefficients D →L[ℝ] ℝ => C R) hD'
  rw [← hRead]
  simp only [actualOutput_apply]
  split_ifs
  · exact fderiv_parameter_spatialTaylorCoeff _ F R _ _
      (graphInSeed_joint_contDiffAt D n F Γ ψ hψ0 (hψ.of_le hn) (hΓ.of_le hn))
  · rw [fderiv_parameter_spatialTaylorCoeff _ F R _ _
      (scalarInSeed_joint_contDiffAt D row.val.1 n F Γ ψ hψ0 (hψ.of_le hn) (hΓ.of_le hn))]
    apply spatialTaylorCoeff_eq_of_germ
    have hmap : ContinuousAt (fun u => (dropConstant D F,ψ u)) 0 :=
      continuousAt_const.prodMk hψ.continuousAt
    have hbase' : (dropConstant D F,ψ 0) ∈ Ω := by
      simpa only [baseParameter,hψ0] using hbase
    filter_upwards [hmap.eventually (hΩ.eventually_mem hbase')] with u hu
    exact scalarInSeed_direction D row.val.1 Γ ψ F R u
      ((hΓOn.contDiffAt (hΩ.mem_nhds hu)).of_le (by
        exact_mod_cast (show 1 ≤ 2*D+1 by omega)))

end PaperI.StrongAtlas
