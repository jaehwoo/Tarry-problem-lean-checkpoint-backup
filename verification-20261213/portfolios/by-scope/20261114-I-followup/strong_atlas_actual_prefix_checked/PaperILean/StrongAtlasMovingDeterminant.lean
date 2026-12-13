import PaperILean.StrongAtlasRowElimination

noncomputable section

namespace PaperI.StrongAtlas

open Filter MvPolynomial Matrix
open scoped Topology
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open IteratedNormalFiltrationBasis (FullIndex fullPolynomial)

attribute [local irreducible] normalValue

theorem coeff_tangentTaylorPolynomial_mul (N i j : ℕ) (f g : Tangent → ℝ)
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0)
    (hg : ContDiffAt ℝ (N : WithTop ℕ∞) g 0) (hn : i+j ≤ N) :
    coeff (rowExponent i j) (tangentTaylorPolynomial N f * tangentTaylorPolynomial N g) =
      spatialTaylorCoeff i j (fun x => f x * g x) := by
  let q : Tangent → Fin 2 → ℝ := fun x => ![f x,g x]
  have hq : ContDiffAt ℝ (N : WithTop ℕ∞) q 0 := by
    apply contDiffAt_pi.mpr
    intro a
    fin_cases a
    · exact hf
    · exact hg
  have h := coeff_substituted_tangentTaylor N i j (X (0 : Fin 2) * X 1) q hq hn
  have hp : (aeval (fun a : Fin 2 => tangentTaylorPolynomial N (fun x => q x a)))
      ((X (0 : Fin 2) : BiPoly) * X (1 : Fin 2)) =
      tangentTaylorPolynomial N f * tangentTaylorPolynomial N g := by
    rw [map_mul,aeval_X,aeval_X]
    rfl
  have he : (fun x => eval (q x) ((X (0 : Fin 2) : BiPoly) * X (1 : Fin 2))) =
      (fun x => f x * g x) := by
    funext x
    rw [map_mul,eval_X,eval_X]
    rfl
  rw [hp,he] at h
  exact h

private theorem spatialTaylorCoeff_add_of_smooth (N i j : ℕ) (f g : Tangent → ℝ)
    (hf : ContDiffAt ℝ (N : WithTop ℕ∞) f 0)
    (hg : ContDiffAt ℝ (N : WithTop ℕ∞) g 0) (hn : i+j ≤ N) :
    spatialTaylorCoeff i j (fun x => f x+g x) =
      spatialTaylorCoeff i j f + spatialTaylorCoeff i j g := by
  have hle : ((i+j : ℕ) : WithTop ℕ∞) ≤ N := by exact_mod_cast hn
  simp only [spatialTaylorCoeff,iteratedFDeriv_add_apply' (hf.of_le hle) (hg.of_le hle),
    ContinuousMultilinearMap.add_apply,mul_add]

private theorem spatialTaylorCoeff_zeroFn (i j : ℕ) :
    spatialTaylorCoeff i j (fun _ : Tangent => (0 : ℝ)) = 0 := by
  rw [show (fun _ : Tangent => (0 : ℝ)) = fun x => eval x (0 : BiPoly) by simp,
    spatialTaylorCoeff_eval,coeff_zero]

private theorem spatialTaylorCoeff_negFn (i j : ℕ) (f : Tangent → ℝ) :
    spatialTaylorCoeff i j (fun u => -f u) = -spatialTaylorCoeff i j f := by
  unfold spatialTaylorCoeff
  rw [show (fun u => - f u) = -f from rfl,iteratedFDeriv_neg_apply]
  simp

private theorem phaseSpace_contDiffAt (D n : ℕ)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent)
    (F : FullCoefficients D) (hψ : ContDiffAt ℝ (n : ℕ) ψ 0) (hψ0 : ψ 0 = 0)
    (hΓ : ContDiffAt ℝ (n : ℕ) Γ (baseParameter D F)) (r : ℕ) :
    ContDiffAt ℝ (n : ℕ) (scalarInSeed D ψ Γ F r) 0 := by
  have h := scalarInSeed_joint_contDiffAt D r n F Γ ψ hψ0 hψ hΓ
  exact ContDiffAt.comp
    (f := fun u : Tangent => (F,u))
    (g := fun q : FullCoefficients D × Tangent => scalarInSeed D ψ Γ q.1 r q.2)
    0 h (contDiffAt_const.prodMk contDiffAt_id)

private theorem directionGraph_seed_contDiffAt (D : ℕ)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent)
    (F R : FullCoefficients D) (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0 = 0)
    (hΓ : ContDiffAt ℝ (2*D+1 : ℕ) Γ (baseParameter D F)) :
    ContDiffAt ℝ (2*D : ℕ) (fun u => directionGraph D Γ F R (ψ u)) 0 := by
  have hg : ContDiffAt ℝ (2*D+1 : ℕ) Γ (baseParameter D F) := hΓ
  have hn : (2*D : WithTop ℕ∞) + 1 ≤ ((2*D+1 : ℕ) : WithTop ℕ∞) := by norm_cast
  have hψ' : ContDiffAt ℝ (2*D : ℕ) ψ 0 := hψ
  have hf (u : Tangent) :
      directionGraph D Γ F R (ψ u) =
        fderiv ℝ (fun P : FullCoefficients D => Γ (dropConstant D P,ψ u)) F R := rfl
  simp_rw [hf]
  -- Differentiation is in the first coefficient coordinate. Its direction is
  -- fixed before the external tangential germ is composed.
  let drop : FullCoefficients D →L[ℝ] NonconstantCoefficients D :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.val)
  have hdrop (P : FullCoefficients D) : drop P = dropConstant D P := rfl
  have hline (u : Tangent) :
      HasFDerivAt (fun P : FullCoefficients D => (dropConstant D P,ψ u))
        (drop.prod 0) F := by
    simpa only [hdrop] using drop.hasFDerivAt.prodMk
      (hasFDerivAt_const (ψ u) F)
  have hΓnear : ∀ᶠ p in 𝓝 (baseParameter D F), DifferentiableAt ℝ Γ p := by
    obtain ⟨U,ho,hb,hU⟩ := hg.contDiffOn' (m := (1 : WithTop ℕ∞)) (by
      exact_mod_cast (show 1 ≤ 2*D+1 by omega)) (by simp)
    filter_upwards [ho.eventually_mem hb] with p hp
    have hU' : ContDiffOn ℝ 1 Γ U := by simpa using hU
    exact (hU'.contDiffAt (ho.mem_nhds hp)).differentiableAt le_rfl
  have hL : ContDiffAt ℝ (2*D : ℕ) (fun u : Tangent => (dropConstant D F,ψ u)) 0 :=
    contDiffAt_const.prodMk hψ'
  have hΓD : ContDiffAt ℝ (2*D : ℕ) (fderiv ℝ Γ) (baseParameter D F) :=
    hg.fderiv_right hn
  have h0 : (dropConstant D F,ψ 0) = baseParameter D F := by simp [hψ0,baseParameter]
  have hbase : ContDiffAt ℝ (2*D : ℕ) (fderiv ℝ Γ) (dropConstant D F,ψ 0) :=
    h0.symm ▸ hΓD
  have hgood : ContDiffAt ℝ (2*D : ℕ)
      (fun u : Tangent => fderiv ℝ Γ (dropConstant D F,ψ u) (dropConstant D R,0)) 0 :=
    (hbase.comp 0 hL).clm_apply contDiffAt_const
  apply hgood.congr_of_eventuallyEq
  have he := hL.continuousAt.eventually (h0.symm ▸ hΓnear)
  filter_upwards [he] with u hu
  have hchain := (hu.hasFDerivAt.comp F (hline u)).fderiv
  exact congrArg (fun A : FullCoefficients D →L[ℝ] ℝ => A R) hchain

def physicalCoordinates (D : ℕ) (Γ : CoefficientParameters D → ℝ)
    (ψ : Tangent → Tangent) (F : FullCoefficients D) (u : Tangent) : Fin 3 → ℝ :=
  ![graphInSeed D ψ Γ F u,ψ u 0,ψ u 1]

private theorem physicalCoordinates_contDiffAt (D : ℕ)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent) (F : FullCoefficients D)
    (hψ : ContDiffAt ℝ (2*D : ℕ) ψ 0) (hψ0 : ψ 0 = 0)
    (hΓ : ContDiffAt ℝ (2*D : ℕ) Γ (baseParameter D F)) :
    ContDiffAt ℝ (2*D : ℕ) (physicalCoordinates D Γ ψ F) 0 := by
  have hlocal := graphInSeed_joint_contDiffAt D (2*D) F Γ ψ hψ0 hψ hΓ
  have hg : ContDiffAt ℝ (2*D : ℕ) (graphInSeed D ψ Γ F) 0 :=
    hlocal.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  apply contDiffAt_pi.mpr
  intro a
  fin_cases a
  · exact hg
  · exact (contDiffAt_pi.mp hψ) 0
  · exact (contDiffAt_pi.mp hψ) 1

def substitutedRestriction (D : ℕ) (q : Fin 3 → BiPoly) (r : ℕ) (R : FullCoefficients D) :
    BiPoly :=
  aeval q (NormalFiltrationAction.normalDerivative r (fullPolynomial D R).val)

private theorem fixedReadout_eq_substitutedRestriction (D r i j : ℕ)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent)
    (F R : FullCoefficients D)
    (hCoordinates : ContDiffAt ℝ (2*D : ℕ) (physicalCoordinates D Γ ψ F) 0)
    (hle : i+j ≤ 2*D) :
    spatialTaylorCoeff i j (fun u => normalValue D R r (physicalCoordinates D Γ ψ F u)) =
      coeff (rowExponent i j) (substitutedRestriction D
        (fun a => tangentTaylorPolynomial (2*D) (fun u => physicalCoordinates D Γ ψ F u a)) r R) := by
  rw [substitutedRestriction, coeff_substituted_tangentTaylor _ _ _ _ _ hCoordinates hle]
  unfold normalValue
  rfl

def movingJacobianMatrix (D : ℕ) (w : Bool)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent) (F : FullCoefficients D) :
    Matrix (SelectedRow w D) (FullIndex D) ℝ := by
  classical
  exact fun r c => fderiv ℝ (actualOutput D w ψ Γ) F (Pi.single c 1) r

def substitutedRestrictionMatrix (D : ℕ) (w : Bool) (q : Fin 3 → BiPoly) :
    Matrix (SelectedRow w D) (FullIndex D) ℝ := by
  classical
  exact fun r c => coeff (exponentOf r)
    (substitutedRestriction D q r.val.1 (Pi.single c 1))


theorem movingJacobian_eliminate (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent) (F : FullCoefficients D)
    (Ω : Set (CoefficientParameters D)) (hΩ : IsOpen Ω)
    (hbase : baseParameter D F ∈ Ω)
    (hΓ : ContDiffOn ℝ (2*D+1 : ℕ) Γ Ω)
    (hRoot : ∀ p ∈ Ω, normalAtParameter D p 1 (Γ p) = 0)
    (hPivot : ∀ p ∈ Ω, normalAtParameter D p 2 (Γ p) ≠ 0)
    (hψ : ContDiffAt ℝ (2*D+1 : ℕ) ψ 0) (hψ0 : ψ 0 = 0) :
    let p := fun r => tangentTaylorPolynomial (2*D) (scalarInSeed D ψ Γ F r)
    let q := fun a => tangentTaylorPolynomial (2*D) (fun u => physicalCoordinates D Γ ψ F u a)
    graphEliminationMatrix w D (p 2) p * movingJacobianMatrix D w Γ ψ F =
      substitutedRestrictionMatrix D w q := by
  classical
  let p := fun r => tangentTaylorPolynomial (2*D) (scalarInSeed D ψ Γ F r)
  let q := fun a => tangentTaylorPolynomial (2*D) (fun u => physicalCoordinates D Γ ψ F u a)
  have hG := hΓ.contDiffAt (hΩ.mem_nhds hbase)
  have hn : ((2*D : ℕ) : WithTop ℕ∞) ≤ ((2*D+1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ (2*D)
  have hψ' := hψ.of_le hn
  have hG' := hG.of_le hn
  have hCoordinates := physicalCoordinates_contDiffAt D Γ ψ F hψ' hψ0 hG'
  have hphase r := phaseSpace_contDiffAt D (2*D) Γ ψ F hψ' hψ0 hG' r
  change graphEliminationMatrix w D (p 2) p * movingJacobianMatrix D w Γ ψ F =
    substitutedRestrictionMatrix D w q
  ext row col
  let R : FullCoefficients D := Pi.single col 1
  let φ := fun r => scalarInSeed D ψ Γ F r
  let δ := fun u => directionGraph D Γ F R (ψ u)
  let X := fun s : SelectedRow w D => (fderiv ℝ (actualOutput D w ψ Γ) F) R s
  let Z := fun r u => normalValue D R r (physicalCoordinates D Γ ψ F u)
  let J := fun f => spatialTaylorCoeff row.val.2.1 row.val.2.2 f
  have hδ : ContDiffAt ℝ (2*D : ℕ) δ 0 :=
    directionGraph_seed_contDiffAt D Γ ψ F R hψ' hψ0 hG
  have hZ r : ContDiffAt ℝ (2*D : ℕ) (Z r) 0 :=
    (normalValue_contDiff D R r _).contDiffAt.comp 0 hCoordinates
  have hx (s : SelectedRow w D) (hs : s.val.1 = 1) :
      X s = coeff (exponentOf s) (tangentTaylorPolynomial (2*D) δ) := by
    rw [coeff_tangentTaylorPolynomial _ _ hδ _ _ (selectedRow_tangent_order_le D hD w s)]
    simpa only [X,δ,if_pos hs] using
      actualOutput_row_fderiv D hD w Γ ψ F R hψ0 hψ hG Ω hΩ hbase hΓ s
  have hsum : ∀ᶠ u in 𝓝 (0 : Tangent), (dropConstant D F,ψ u) ∈ Ω := by
    have hp : ContinuousAt (fun u => (dropConstant D F,ψ u)) 0 :=
      continuousAt_const.prodMk hψ.continuousAt
    have h0 : (dropConstant D F,ψ 0) ∈ Ω := by simpa only [hψ0,baseParameter] using hbase
    exact hp.eventually (hΩ.eventually_mem h0)
  have hEq : (fun u => φ 2 u * δ u) =ᶠ[𝓝 (0 : Tangent)] (fun u => -Z 1 u) := by
    filter_upwards [hsum] with u hu
    have hΓ1 : ContDiffAt ℝ 1 Γ (dropConstant D F,ψ u) :=
      (hΓ.contDiffAt (hΩ.mem_nhds hu)).of_le (by exact_mod_cast (show 1 ≤ 2*D+1 by omega))
    have hpv : φ 2 u ≠ 0 := by
      have hpv' := hPivot _ hu
      unfold normalAtParameter at hpv'
      simp only [Prod.fst,Prod.snd] at hpv'
      rw [normalValue_zeroInsert_drop D F 2 (by decide : 2 ≠ 0)] at hpv'
      exact hpv'
    have h := directionGraph_eq_neg_div D Γ Ω hΩ hRoot hPivot F R (ψ u) hu hΓ1
    change δ u = -(Z 1 u) / (φ 2 u) at h
    exact (mul_comm _ _).trans ((eq_div_iff hpv).mp h)
  have hFirst : φ 1 =ᶠ[𝓝 (0 : Tangent)] (fun _ => 0) := by
    filter_upwards [hsum] with u hu
    have h := hRoot _ hu
    unfold normalAtParameter at h
    simp only [Prod.fst,Prod.snd] at h
    rw [normalValue_zeroInsert_drop D F 1 (by decide : 1 ≠ 0)] at h
    exact h
  have hle := selectedRow_tangent_order_le D hD w row
  have hz r : J (Z r) = coeff (exponentOf row) (substitutedRestriction D q r R) :=
    fixedReadout_eq_substitutedRestriction D r _ _ Γ ψ F R hCoordinates hle
  change (graphEliminationMatrix w D (p 2) p *ᵥ X) row =
    coeff (exponentOf row) (substitutedRestriction D q row.val.1 R)
  by_cases hr : row.val.1 = 1
  · rw [graphEliminationMatrix_apply_graph _ _ _ _ _ hr hx,hr]
    rw [coeff_tangentTaylorPolynomial_mul (2*D) _ _ (φ 2) δ (hphase 2) hδ hle]
    have h1 := spatialTaylorCoeff_eq_of_germ row.val.2.1 row.val.2.2 hEq
    rw [h1,spatialTaylorCoeff_negFn,neg_neg]
    exact hz 1
  · rw [graphEliminationMatrix_apply_scalar _ _ _ _ _ hr hx,← hz]
    have hX := actualOutput_row_fderiv D hD w Γ ψ F R hψ0 hψ hG Ω hΩ hbase hΓ row
    simp only [if_neg hr] at hX
    change X row = J (fun u => Z row.val.1 u + φ (row.val.1+1) u * δ u) at hX
    rw [hX]
    have hlinear : J (fun u => Z row.val.1 u + φ (row.val.1+1) u * δ u) =
        J (Z row.val.1) + J (fun u => φ (row.val.1+1) u * δ u) :=
      spatialTaylorCoeff_add_of_smooth (2*D) _ _ _ _ (hZ row.val.1)
        ((hphase (row.val.1+1)).mul hδ) hle
    rw [hlinear]
    by_cases hr0 : row.val.1 = 0
    · simp only [hr0,zero_add,if_true,sub_zero]
      have hg : (fun u => φ 1 u * δ u) =ᶠ[𝓝 (0 : Tangent)] (fun _ => 0) := by
        filter_upwards [hFirst] with u hu
        change φ 1 u = 0 at hu
        rw [hu,zero_mul]
      have hzero := spatialTaylorCoeff_eq_of_germ row.val.2.1 row.val.2.2 hg
      rw [spatialTaylorCoeff_zeroFn] at hzero
      change J (Z 0) + spatialTaylorCoeff row.val.2.1 row.val.2.2 (fun u => φ 1 u * δ u) = _
      rw [hzero,add_zero]
    · rw [if_neg hr0,coeff_tangentTaylorPolynomial_mul (2*D) _ _ (φ (row.val.1+1)) δ
        (hphase (row.val.1+1)) hδ hle]
      exact add_sub_cancel_right _ _

/-- The genuine moving Jacobian differs from the restriction matrix determinant
by exactly the pivot at the center raised to the number of retained graph rows. -/
theorem movingJacobian_eliminate_det (D : ℕ) (hD : 6 ≤ D) (w : Bool)
    (e : SelectedRow w D ≃ FullIndex D)
    (Γ : CoefficientParameters D → ℝ) (ψ : Tangent → Tangent) (F : FullCoefficients D)
    (Ω : Set (CoefficientParameters D)) (hΩ : IsOpen Ω)
    (hbase : baseParameter D F ∈ Ω)
    (hΓ : ContDiffOn ℝ (2*D+1 : ℕ) Γ Ω)
    (hRoot : ∀ p ∈ Ω, normalAtParameter D p 1 (Γ p) = 0)
    (hPivot : ∀ p ∈ Ω, normalAtParameter D p 2 (Γ p) ≠ 0)
    (hψ : ContDiffAt ℝ (2*D+1 : ℕ) ψ 0) (hψ0 : ψ 0 = 0) :
    let q := fun a => tangentTaylorPolynomial (2*D) (fun u => physicalCoordinates D Γ ψ F u a)
    (-scalarInSeed D ψ Γ F 2 0) ^
          (Finset.univ.filter (fun r : SelectedRow w D => r.val.1 = 1)).card *
        atlasDet e (movingJacobianMatrix D w Γ ψ F) =
      atlasDet e (substitutedRestrictionMatrix D w q) := by
  classical
  let p := fun r => tangentTaylorPolynomial (2*D) (scalarInSeed D ψ Γ F r)
  let q := fun a => tangentTaylorPolynomial (2*D) (fun u => physicalCoordinates D Γ ψ F u a)
  have he := movingJacobian_eliminate D hD w Γ ψ F Ω hΩ hbase hΓ hRoot hPivot hψ hψ0
  have hS : (graphEliminationMatrix w D (p 2) p) *
        ((movingJacobianMatrix D w Γ ψ F).submatrix id e) =
      ((substitutedRestrictionMatrix D w q).submatrix id e) := by
    ext a b
    exact congrArg (fun A : Matrix (SelectedRow w D) (FullIndex D) ℝ => A a (e b)) he
  have h := congrArg Matrix.det hS
  rw [Matrix.det_mul,graphEliminationMatrix_det] at h
  have hn : ((2*D : ℕ) : WithTop ℕ∞) ≤ ((2*D+1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ (2*D)
  have hϕ := phaseSpace_contDiffAt D (2*D) Γ ψ F (hψ.of_le hn) hψ0
    ((hΓ.contDiffAt (hΩ.mem_nhds hbase)).of_le hn) 2
  have hf : coeff 0 (p 2) = scalarInSeed D ψ Γ F 2 0 := by
    exact (DFunLike.congr_fun MvPolynomial.eval_zero (p 2)).symm.trans
      (tangentTaylorPolynomial_value (2*D) _ hϕ)
  rw [hf] at h
  exact h

end PaperI.StrongAtlas
