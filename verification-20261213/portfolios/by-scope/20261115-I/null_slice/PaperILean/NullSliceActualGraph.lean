import PaperILean.NullSliceNormalization
import PaperILean.NullSlicePhysicalPolynomial
import PaperILean.StrongAtlasMovingDeterminant
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! The exact four transverse Taylor rows of the original moving parent
graph on the normalization slice. -/

noncomputable section
namespace PaperI.NullSlice

open Filter MvPolynomial Matrix OrderMIncidence StrongAtlas
open StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open scoped Topology Matrix

private theorem polynomial_eval_contDiff {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : σ → ℝ => eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const : ContDiff ℝ n (fun _ : σ → ℝ => a))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P j hP => simpa only [map_mul,eval_X] using hP.mul (contDiff_apply ℝ ℝ j)

private theorem nullExponent_degree_le (i : Fin 4) :
    nullGraphExponent i 0 + nullGraphExponent i 1 ≤ 2 := by
  fin_cases i <;> simp [nullGraphExponent,OrderMSlice.Chart.yOrders,OrderMSlice.Chart.zOrders,
    (rowExponent_coordinates _ _).1,(rowExponent_coordinates _ _).2]

def fourGraphRows {k : ℕ} (Γ : CoefficientSpace k × Tangent → ℝ) (F : CoefficientSpace k) :
    NormalRows := physicalFourJet (tangentTaylorPolynomial 2 (fun v => Γ (F,v)))

def parentPivotOnGraph {k : ℕ} (m : ℕ) (Γ : CoefficientSpace k × Tangent → ℝ)
    (p : CoefficientSpace k × Tangent) :=
  eval (Sum.elim p.1 ![Γ p,p.2 0,p.2 1]) (parentNormalQuotient k (m-1))

def parentPivotJet {k : ℕ} (m : ℕ) (Γ : CoefficientSpace k × Tangent → ℝ)
    (F : CoefficientSpace k) :=
  tangentTaylorPolynomial 2 (fun v => parentPivotOnGraph m Γ (F,v))

private theorem parentPivotOnGraph_contDiffAt {k m : ℕ}
    (Γ : CoefficientSpace k × Tangent → ℝ) (p : CoefficientSpace k × Tangent)
    (hΓ : ContDiffAt ℝ 3 Γ p) : ContDiffAt ℝ 3 (parentPivotOnGraph m Γ) p := by
  classical
  let g : CoefficientSpace k × Tangent → (MonomialIndex k ⊕ Fin 3 → ℝ) :=
    fun q => Sum.elim q.1 ![Γ q,q.2 0,q.2 1]
  have hg : ContDiffAt ℝ 3 g p := by
    apply contDiffAt_pi.mpr
    rintro (i | j)
    · exact (contDiff_apply ℝ ℝ i).contDiffAt.comp p contDiffAt_fst
    · fin_cases j
      · exact hΓ
      · exact (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt.comp p contDiffAt_snd
      · exact (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffAt.comp p contDiffAt_snd
  exact (polynomial_eval_contDiff (parentNormalQuotient k (m-1)) 3).contDiffAt.comp p hg

private theorem jet_order_two_le_three : (2 : WithTop ℕ∞) ≤ 3 := by
  change ((2 : ℕ) : WithTop ℕ∞) ≤ ((3 : ℕ) : WithTop ℕ∞)
  exact_mod_cast (show (2 : ℕ) ≤ 3 by decide)

private theorem lowParameterJet_contDiffAt {k : ℕ}
    (S : CoefficientSpace k × Tangent → ℝ) (F : CoefficientSpace k)
    (hS : ContDiffAt ℝ 3 S (F,0)) (e : Fin 2 →₀ ℕ) (he : e 0+e 1 ≤ 2) :
    ContDiffAt ℝ 1 (fun P => coeff e (tangentTaylorPolynomial 2 (fun v => S (P,v)))) F := by
  let n := e 0+e 1
  have hle : ((1+n : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (show 1+n ≤ 3 by omega)
  have h3 : (2 : WithTop ℕ∞) ≤ 3 := jet_order_two_le_three
  have hRead (P : CoefficientSpace k) (hP : ContDiffAt ℝ 3 S (P,0)) :
      coeff e (tangentTaylorPolynomial 2 (fun v => S (P,v))) =
        spatialTaylorCoeff (e 0) (e 1) (fun v => S (P,v)) := by
    have hf : ContDiffAt ℝ 2 (fun v => S (P,v)) 0 :=
      (hP.of_le h3).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    conv_lhs => rw [← rowExponent_expand e]
    exact coeff_tangentTaylorPolynomial 2 _ hf _ _ he
  have h := DerivativeAtlasGraphParameter.contDiffAt_parameter_iteratedFDeriv S
    (F,0) 1 n (hS.of_le hle)
  have hd := (DerivativeAtlasGraphParameter.contDiffAt_tensor_apply_const h
    (spatialSlots (e 0) (e 1))).comp F (contDiffAt_id.prodMk contDiffAt_const)
  have hT : ContDiffAt ℝ 1 (fun P => spatialTaylorCoeff (e 0) (e 1) (fun v => S (P,v))) F := by
    simpa only [spatialTaylorCoeff,smul_eq_mul,Function.comp_apply] using
      hd.const_smul ((((e 0).factorial : ℝ) * ((e 1).factorial : ℝ))⁻¹)
  apply hT.congr_of_eventuallyEq
  have hNear : ∀ᶠ P in 𝓝 F, ContDiffAt ℝ 3 S (P,0) :=
    (continuousAt_id.prodMk continuousAt_const) (hS.eventually (by norm_num))
  exact hNear.mono hRead

theorem fourGraphRows_contDiffAt {k : ℕ} (Γ : CoefficientSpace k × Tangent → ℝ)
    (F : CoefficientSpace k) (hΓ : ContDiffAt ℝ 3 Γ (F,0)) :
    ContDiffAt ℝ 1 (fourGraphRows Γ) F := by
  apply contDiffAt_pi.mpr
  intro i
  exact lowParameterJet_contDiffAt Γ F hΓ _ (nullExponent_degree_le i)

private theorem parentPivotMatrix_contDiffAt {k m : ℕ} (Γ : CoefficientSpace k × Tangent → ℝ)
    (F : CoefficientSpace k) (hΓ : ContDiffAt ℝ 3 Γ (F,0)) :
    ContDiffAt ℝ 1 (fun P i j => physicalFourProduct (parentPivotJet m Γ P) i j) F := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [physicalFourProduct]
  split_ifs
  · have h₁ := nullExponent_degree_le i
    have h₂ (z : Fin 2) : (nullGraphExponent i - nullGraphExponent j) z ≤ nullGraphExponent i z :=
      tsub_le_self
    apply lowParameterJet_contDiffAt _ _ (parentPivotOnGraph_contDiffAt Γ (F,0) hΓ)
    exact (Nat.add_le_add (h₂ 0) (h₂ 1)).trans h₁
  · exact contDiffAt_const

/-- The low graph identity follows from the actual parent root equation.
All four flat phase entries are the same monomial coefficients fixed at zero
by the original coefficient split. -/
theorem actualFourGraphRows_identity {k m : ℕ} (hm : 2 ≤ m) (hk : m+1 ≤ k)
    (Γ : CoefficientSpace k × Tangent → ℝ) (F : CoefficientSpace k)
    (hΓ : ContDiffAt ℝ 3 Γ (F,0))
    (hRoot : ∀ᶠ p in 𝓝 (F,0), originalNormalPhase p.1 (m-1) ![Γ p,p.2 0,p.2 1] = 0) :
    (fun P => physicalFourProduct (parentPivotJet m Γ P) *ᵥ fourGraphRows Γ P)
      =ᶠ[𝓝 F] (fun P => (-((m-1).factorial : ℝ)) •
        (splitCoefficients (OrderMSlice.rowIndex .null hm hk) P).2) := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hRoot
  have hNear : ∀ᶠ P in 𝓝 F, ContDiffAt ℝ 3 Γ (P,0) :=
    (continuousAt_id.prodMk continuousAt_const) (hΓ.eventually (by norm_num))
  filter_upwards [hU,hNear] with P hPU hPG
  have hp : ContDiffAt ℝ 3 (parentPivotOnGraph m Γ) (P,0) :=
    parentPivotOnGraph_contDiffAt Γ (P,0) hPG
  have h2 : (2 : WithTop ℕ∞) ≤ 3 := jet_order_two_le_three
  have hs (S : CoefficientSpace k × Tangent → ℝ) (hS : ContDiffAt ℝ 3 S (P,0)) :
      ContDiffAt ℝ 2 (fun v => S (P,v)) 0 :=
    (hS.of_le h2).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  rw [fourGraphRows,physicalFourProduct_apply]
  funext i
  have hj : ∀ᶠ v in 𝓝 (0 : Tangent),
      parentPivotOnGraph m Γ (P,v) * Γ (P,v) = eval v (-flatParentNormal (m-1) P) := by
    filter_upwards [hV] with v hv
    have h0 := hUV (show (P,v) ∈ U ×ˢ V from ⟨hPU,hv⟩)
    change originalNormalPhase P (m-1) ![Γ (P,v),v 0,v 1] = 0 at h0
    rw [parentNormalQuotient_identity] at h0
    rw [map_neg,flatParentNormal_eval]
    unfold parentPivotOnGraph
    dsimp only
    linarith [h0]
  have hn : OrderMSlice.Chart.null.yOrders i + OrderMSlice.Chart.null.zOrders i ≤ 2 := by
    simpa only [nullGraphExponent,(rowExponent_coordinates _ _).1,(rowExponent_coordinates _ _).2]
      using nullExponent_degree_le i
  rw [physicalFourJet,nullGraphExponent,parentPivotJet,
    coeff_tangentTaylorPolynomial_mul 2 _ _ _ _ (hs _ hp) (hs _ hPG) hn,
    spatialTaylorCoeff_eq_of_germ _ _ hj,spatialTaylorCoeff_eval,coeff_neg,
    flatParentNormal_null_coeff hm hk]
  simp [splitCoefficients_normal,Pi.smul_apply,smul_eq_mul,neg_mul]

theorem parentPivotJet_constant {k m : ℕ} (Γ : CoefficientSpace k × Tangent → ℝ)
    (F : CoefficientSpace k) (hΓ : ContDiffAt ℝ 3 Γ (F,0))
    (hΓ0 : Γ (F,0) = 0) (hm : 2 ≤ m) :
    coeff 0 (parentPivotJet m Γ F) = originalNormalPhase F m 0 := by
  have hp := parentPivotOnGraph_contDiffAt (m:=m) Γ (F,0) hΓ
  have hs : ContDiffAt ℝ 2 (fun v => parentPivotOnGraph m Γ (F,v)) 0 :=
    (hp.of_le jet_order_two_le_three).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hExp : rowExponent 0 0 = 0 := by simp [rowExponent,QuadraticGridRestriction.rowExponent]
  rw [← hExp,parentPivotJet,coeff_tangentTaylorPolynomial 2 _ hs 0 0 (by decide),
    spatialTaylorCoeff_zero,parentPivotOnGraph]
  simp only [hΓ0,Pi.zero_apply]
  rw [show (![0,0,0] : PhysicalSpace) = 0 by ext i; fin_cases i <;> rfl,
    parentNormalQuotient_at_zero,show m-1+1=m by omega]

/-- Every nearby normalized coefficient point has zero values in the four
physical graph rows. Their derivative in the original four coefficient
directions has the exact factorial and normal-pivot determinant. -/
theorem actual_null_graph_transverse {k m : ℕ} (hm : 2 ≤ m) (hk : m+1 ≤ k)
    (Γ : CoefficientSpace k × Tangent → ℝ)
    (u : FreeCoordinates (OrderMSlice.rowIndex .null hm hk))
    (hΓ : ContDiffAt ℝ 3 Γ (zeroNormal (OrderMSlice.rowIndex .null hm hk) u,0))
    (hΓ0 : Γ (zeroNormal (OrderMSlice.rowIndex .null hm hk) u,0) = 0)
    (hRoot : ∀ᶠ p in 𝓝 (zeroNormal (OrderMSlice.rowIndex .null hm hk) u,0),
      originalNormalPhase p.1 (m-1) ![Γ p,p.2 0,p.2 1] = 0)
    (hκ : originalNormalPhase (zeroNormal (OrderMSlice.rowIndex .null hm hk) u) m 0 ≠ 0) :
    let r := OrderMSlice.rowIndex .null hm hk
    let F := zeroNormal r u
    let T := fourGraphRows Γ ∘ (splitCoefficients r).symm
    let L := (fderiv ℝ T (u,0)).comp (ContinuousLinearMap.inr ℝ (FreeCoordinates r) NormalRows)
    ((fun v => fourGraphRows Γ (zeroNormal r v)) =ᶠ[𝓝 u] (fun _ => 0)) ∧
      L.det = (((m-1).factorial : ℝ) / originalNormalPhase F m 0) ^ 4 := by
  classical
  dsimp only
  let r := OrderMSlice.rowIndex .null hm hk
  let F := zeroNormal r u
  let E := splitCoefficients r
  let f := fourGraphRows Γ
  let Q := parentPivotJet m Γ
  let κ := originalNormalPhase F m 0
  have hF : E.symm (u,0) = F := rfl
  have hId := actualFourGraphRows_identity hm hk Γ F hΓ hRoot
  have hPc : coeff 0 (Q F) = κ := parentPivotJet_constant Γ F hΓ hΓ0 hm
  have hQ (v : CoefficientSpace k) (hv : coeff 0 (Q v) ≠ 0)
      (hi : physicalFourProduct (Q v) *ᵥ f v =
        (-((m-1).factorial : ℝ)) • (E v).2) (hn : (E v).2 = 0) : f v = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero
    · rw [physicalFourProduct_det]
      exact pow_ne_zero _ hv
    · simpa [hn] using hi
  have hQcont : ContinuousAt (fun P => coeff 0 (Q P)) F :=
    (lowParameterJet_contDiffAt (parentPivotOnGraph m Γ) F
      (parentPivotOnGraph_contDiffAt Γ (F,0) hΓ) 0 (by simp)).continuousAt
  have hQne : ∀ᶠ P in 𝓝 F, coeff 0 (Q P) ≠ 0 :=
    hQcont.eventually_ne (hPc.symm ▸ hκ)
  have hZero : (fun v => f (zeroNormal r v)) =ᶠ[𝓝 u] (fun _ => 0) := by
    have hh := (zeroNormal r).continuous.continuousAt (hId.and hQne)
    filter_upwards [hh] with v hv
    exact hQ _ hv.2 hv.1 (by
      change (E (E.symm (v,0))).2 = 0
      rw [E.apply_symm_apply])
  refine ⟨hZero,?_⟩
  let T := f ∘ E.symm
  let L := (fderiv ℝ T (u,0)).comp (ContinuousLinearMap.inr ℝ (FreeCoordinates r) NormalRows)
  let Pr := ContinuousLinearMap.snd ℝ (FreeCoordinates r) NormalRows
  let M := physicalFourLinear (Q F)
  have hT : DifferentiableAt ℝ T (u,0) :=
    ((hF.symm ▸ fourGraphRows_contDiffAt Γ F hΓ).comp (u,0)
      E.symm.contDiff.contDiffAt).differentiableAt le_rfl
  have hQmat : DifferentiableAt ℝ (fun p i j => physicalFourProduct (Q (E.symm p)) i j) (u,0) :=
    ((hF.symm ▸ parentPivotMatrix_contDiffAt Γ F hΓ).comp (u,0)
      E.symm.contDiff.contDiffAt).differentiableAt le_rfl
  have hId' : (fun p => physicalFourProduct (Q (E.symm p)) *ᵥ T p)
      =ᶠ[𝓝 (u,0)] (fun p => (-((m-1).factorial : ℝ)) • Pr p) := by
    have h := E.symm.continuous.continuousAt (hF.symm ▸ hId)
    filter_upwards [h] with p hp
    change physicalFourProduct (Q (E.symm p)) *ᵥ f (E.symm p) =
      (-((m-1).factorial : ℝ)) • (E (E.symm p)).2 at hp
    rw [E.apply_symm_apply] at hp
    exact hp
  have hT0 : T (u,0) = 0 := hZero.eq_of_nhds
  have hL : M.toLinearMap.comp L.toLinearMap =
      (-((m-1).factorial : ℝ)) • (LinearMap.id : NormalRows →ₗ[ℝ] NormalRows) := by
    apply LinearMap.ext
    intro v
    have h := physical_constraint_differential T _ Pr (u,0) ((m-1).factorial : ℝ)
      hT hQmat hT0 hId' (0,v)
    change physicalFourProduct (Q F) *ᵥ fderiv ℝ T (u,0) (0,v) =
      (-((m-1).factorial : ℝ)) • v
    rw [hF] at h
    exact h
  have hD := congrArg LinearMap.det hL
  simp only [LinearMap.det_comp,LinearMap.det_smul,LinearMap.det_id,mul_one,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hD
  have hMd : M.det = κ^4 := by rw [physicalFourLinear_det,hPc]
  have hneg : (-((m-1).factorial : ℝ))^4 = ((m-1).factorial : ℝ)^4 := by ring
  rw [hneg] at hD
  change M.det * L.det = ((m-1).factorial : ℝ)^4 at hD
  rw [hMd] at hD
  change L.det = _
  rw [div_pow]
  exact (eq_div_iff (pow_ne_zero 4 hκ)).2 ((mul_comm _ _).trans hD)

end PaperI.NullSlice
