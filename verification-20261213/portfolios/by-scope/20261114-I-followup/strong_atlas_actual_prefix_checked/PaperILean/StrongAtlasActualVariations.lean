import PaperILean.StrongAtlasMixedJet

noncomputable section

namespace PaperI.StrongAtlas

open Filter
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity

/-- Holding the physical point fixed leaves the normal readout linear in all
phase coefficients, including the ordinary constant coefficient at order 0. -/
theorem normalValue_hasDerivAt_coeff_line (D r : ℕ) (F R : FullCoefficients D)
    (p : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => normalValue D (F + t • R) r p) (normalValue D R r p) 0 := by
  have h (t : ℝ) : normalValue D (F + t • R) r p =
      normalValue D F r p + t * normalValue D R r p := by
    simp only [normalValue_expansion,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc]
  simp_rw [h]
  simpa only [id_eq,one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _

/-- Vary the coefficient and the graph point in the same differentiable line.
The physical tangential data in this derivative remain fixed. -/
theorem normalValue_hasDerivAt_graph_line (D r : ℕ) (F R : FullCoefficients D)
    (v : Tangent) {g : ℝ → ℝ} {c : ℝ} (hg : HasDerivAt g c 0) :
    HasDerivAt (fun t => normalValue D (F+t • R) r ![g t,v 0,v 1])
      (normalValue D R r ![g 0,v 0,v 1] +
        normalValue D F (r+1) ![g 0,v 0,v 1] * c) 0 := by
  have h (t : ℝ) : normalValue D (F+t • R) r ![g t,v 0,v 1] =
      normalValue D F r ![g t,v 0,v 1] + t * normalValue D R r ![g t,v 0,v 1] := by
    simp only [normalValue_expansion,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,
      Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc]
  have hF := (normalValue_hasDerivAt_x D F r v (g 0)).comp 0 hg
  have hR := (normalValue_hasDerivAt_x D R r v (g 0)).comp 0 hg
  have hd := hF.add ((hasDerivAt_id (0 : ℝ)).mul hR)
  simp_rw [h]
  simpa only [Function.comp_apply,id_eq,one_mul,zero_mul,add_zero,zero_add,add_comm] using hd

/-- The actual coefficient direction of the selected joint graph family
at a fixed physical tangential point. -/
def directionGraph (D : ℕ) (Γ : CoefficientParameters D → ℝ)
    (F R : FullCoefficients D) (v : Tangent) : ℝ :=
  fderiv ℝ (fun P => graphSection D Γ P v) F R

private theorem dropConstant_contDiff (D : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (dropConstant D) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_apply ℝ ℝ i.val

private theorem graphSection_coeff_differentiableAt (D : ℕ)
    (Γ : CoefficientParameters D → ℝ) (F : FullCoefficients D) (v : Tangent)
    (hΓ : ContDiffAt ℝ 1 Γ (dropConstant D F,v)) :
    DifferentiableAt ℝ (fun P => graphSection D Γ P v) F := by
  have h := (hΓ.comp F ((dropConstant_contDiff D 1).contDiffAt.prodMk contDiffAt_const))
  exact h.differentiableAt le_rfl

private theorem coeffLine_hasDerivAt (D : ℕ) (F R : FullCoefficients D) :
    HasDerivAt (fun t : ℝ => F+t • R) R 0 := by
  simpa only [id_eq,one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const R).const_add F)

theorem directionGraph_line (D : ℕ) (Γ : CoefficientParameters D → ℝ)
    (F R : FullCoefficients D) (v : Tangent)
    (hΓ : ContDiffAt ℝ 1 Γ (dropConstant D F,v)) :
    HasDerivAt (fun t : ℝ => graphSection D Γ (F+t • R) v) (directionGraph D Γ F R v) 0 := by
  have hg := (graphSection_coeff_differentiableAt D Γ F v hΓ).hasFDerivAt
  have h := hg.comp_hasDerivAt_of_eq 0 (coeffLine_hasDerivAt D F R) (by simp)
  exact h

private theorem scalarInSeed_coeff_differentiableAt (D r : ℕ)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent) (F : FullCoefficients D)
    (u : Tangent) (hΓ : ContDiffAt ℝ 1 Γ (dropConstant D F,ψ u)) :
    DifferentiableAt ℝ (fun P => scalarInSeed D ψ Γ P r u) F := by
  have hΓF := graphSection_coeff_differentiableAt D Γ F (ψ u) hΓ
  let Pxyz := fun P : FullCoefficients D =>
      (![graphInSeed D ψ Γ P u,ψ u 0,ψ u 1] : Fin 3 → ℝ)
  have hp : DifferentiableAt ℝ Pxyz F := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact hΓF
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  let normal : FullCoefficients D × (Fin 3 → ℝ) → ℝ :=
    fun p => normalValue D p.1 r p.2
  have hd : DifferentiableAt ℝ normal (F,Pxyz F) :=
    ((normalValue_joint_contDiff D r 1).differentiable (by norm_num)).differentiableAt
  change DifferentiableAt ℝ (normal ∘ fun P => (P,Pxyz P)) F
  exact hd.comp F (differentiableAt_id.prodMk hp)

/-- All normal-block values read the true moving coefficient directions. -/
theorem scalarInSeed_direction (D r : ℕ) (Γ : CoefficientParameters D → ℝ)
    (ψ : Tangent → Tangent) (F R : FullCoefficients D) (u : Tangent)
    (hΓ : ContDiffAt ℝ 1 Γ (dropConstant D F,ψ u)) :
    fderiv ℝ (fun P => scalarInSeed D ψ Γ P r u) F R =
      normalValue D R r ![graphInSeed D ψ Γ F u,ψ u 0,ψ u 1] +
        scalarInSeed D ψ Γ F (r+1) u * directionGraph D Γ F R (ψ u) := by
  have hg := directionGraph_line D Γ F R (ψ u) hΓ
  have hd := normalValue_hasDerivAt_graph_line D r F R (ψ u) hg
  have hd' : HasDerivAt (fun t : ℝ => scalarInSeed D ψ Γ (F+t • R) r u)
      (normalValue D R r ![graphInSeed D ψ Γ F u,ψ u 0,ψ u 1] +
        scalarInSeed D ψ Γ F (r+1) u * directionGraph D Γ F R (ψ u)) 0 := by
    simpa only [scalarInSeed,graphInSeed,zero_smul,add_zero] using hd
  have hn := scalarInSeed_coeff_differentiableAt D r Γ ψ F u hΓ
  have hEq : HasDerivAt (fun t : ℝ => scalarInSeed D ψ Γ (F+t • R) r u)
      (fderiv ℝ (fun P => scalarInSeed D ψ Γ P r u) F R) 0 :=
    hn.hasFDerivAt.comp_hasDerivAt_of_eq 0 (coeffLine_hasDerivAt D F R) (by simp)
  exact hEq.deriv.symm.trans hd'.deriv

/-- Differentiate the actual root identity. The quotient uses the true
variable normal pivot, so every nonconstant pivot jet remains present. -/
theorem directionGraph_eq_neg_div (D : ℕ) (Γ : CoefficientParameters D → ℝ)
    (Ω : Set (CoefficientParameters D)) (hΩ : IsOpen Ω)
    (hRoot : ∀ p ∈ Ω, normalAtParameter D p 1 (Γ p) = 0)
    (hPivot : ∀ p ∈ Ω, normalAtParameter D p 2 (Γ p) ≠ 0)
    (F R : FullCoefficients D) (v : Tangent) (hF : (dropConstant D F,v) ∈ Ω)
    (hΓ : ContDiffAt ℝ 1 Γ (dropConstant D F,v)) :
    directionGraph D Γ F R v =
      -(normalValue D R 1 ![graphSection D Γ F v,v 0,v 1]) /
        normalValue D F 2 ![graphSection D Γ F v,v 0,v 1] := by
  have hNear : ∀ᶠ P in 𝓝 F, (dropConstant D P,v) ∈ Ω :=
    (((dropConstant_contDiff D 1).continuous.continuousAt).prodMk continuousAt_const)
      (hΩ.mem_nhds hF)
  have hZero : (fun P => scalarInSeed D id Γ P 1 v) =ᶠ[𝓝 F]
      (fun _ : FullCoefficients D => (0 : ℝ)) := by
    filter_upwards [hNear] with P hP
    have h := hRoot _ hP
    unfold normalAtParameter at h
    simp only [Prod.fst,Prod.snd] at h
    rw [normalValue_zeroInsert_drop D P 1 (by decide)] at h
    exact h
  have h := scalarInSeed_direction D 1 Γ id F R v hΓ
  rw [hZero.fderiv_eq, fderiv_const] at h
  change 0 = _ at h
  have hp : normalValue D F 2 ![graphSection D Γ F v,v 0,v 1] ≠ 0 := by
    have h' := hPivot _ hF
    unfold normalAtParameter at h'
    simp only [Prod.fst,Prod.snd] at h'
    rw [normalValue_zeroInsert_drop D F 2 (by decide)] at h'
    exact h'
  change 0 = normalValue D R 1 ![graphSection D Γ F v,v 0,v 1] +
    normalValue D F 2 ![graphSection D Γ F v,v 0,v 1] * directionGraph D Γ F R v at h
  apply (eq_div_iff hp).mpr
  linear_combination -h

end PaperI.StrongAtlas
