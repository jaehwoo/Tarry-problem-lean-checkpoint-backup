import PaperILean.GaussAtlasScalar
import PaperILean.OriginalNormalJetCalculus

/-! The four physical graph rows on the Gauss constraint slice. -/

namespace PaperI.GaussAtlas

open Filter
open StrongAtlas StrongAtlasActualConstantColumn
open scoped Topology
noncomputable section

private abbrev ey : Tangent := Pi.single 0 1
private abbrev ez : Tangent := Pi.single 1 1
private abbrev exPhysical : Fin 3 → ℝ := ![1,0,0]
private abbrev eyPhysical : Fin 3 → ℝ := ![0,1,0]
private abbrev ezPhysical : Fin 3 → ℝ := ![0,0,1]

def physicalFourJet (f : Tangent → ℝ) : Fin 4 → ℝ :=
  ![f 0, fderiv ℝ f 0 ey, fderiv ℝ f 0 ez, fderiv ℝ (fderiv ℝ f) 0 ey ez]

def rawPhysicalFourJet (G : (Fin 3 → ℝ) → ℝ) : Fin 4 → ℝ :=
  ![G 0, fderiv ℝ G 0 eyPhysical, fderiv ℝ G 0 ezPhysical,
    fderiv ℝ (fderiv ℝ G) 0 eyPhysical ezPhysical]

def physicalJetMul (q : Tangent → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let a := physicalFourJet q
  ![![a 0,0,0,0], ![a 1,a 0,0,0], ![a 2,0,a 0,0], ![a 3,a 2,a 1,a 0]]

theorem physicalJetMul_det (q : Tangent → ℝ) :
    (physicalJetMul q).det = (q 0)^4 := by
  have hL : (physicalJetMul q).BlockTriangular OrderDual.toDual := by
    intro i j h
    change i.val < j.val at h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact (by decide : ¬ _) h)
  rw [Matrix.det_of_lowerTriangular _ hL, Fin.prod_univ_four]
  change q 0*q 0*q 0*q 0 = _
  ring

private theorem alongDiff {f : Tangent → ℝ} (u : Tangent) (hf : ContDiffAt ℝ 2 f 0) :
    DifferentiableAt ℝ (fun x => fderiv ℝ f x u) 0 :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt le_rfl

private theorem mixed_mul {a b : Tangent → ℝ} (ha : ContDiffAt ℝ 2 a 0)
    (hb : ContDiffAt ℝ 2 b 0) :
    fderiv ℝ (fderiv ℝ (fun v => a v*b v)) 0 ey ez =
      fderiv ℝ (fderiv ℝ a) 0 ey ez * b 0 + fderiv ℝ a 0 ez * fderiv ℝ b 0 ey +
        fderiv ℝ a 0 ey * fderiv ℝ b 0 ez + a 0 * fderiv ℝ (fderiv ℝ b) 0 ey ez := by
  have hfa := ha.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hfb := hb.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hap := alongDiff ez ha
  have hbp := alongDiff ez hb
  have hEq : (fun v => fderiv ℝ (fun w => a w*b w) v ez) =ᶠ[𝓝 (0 : Tangent)]
      (fun v => a v*fderiv ℝ b v ez+b v*fderiv ℝ a v ez) := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with v haV hbV
    rw [fderiv_mul (haV.differentiableAt (by norm_num)) (hbV.differentiableAt (by norm_num))]
    rfl
  rw [← originalGauss_partial_fderiv _ _ _ _ (ha.mul hb), hEq.fderiv_eq,
    fderiv_add (hfa.mul hbp) (hfb.mul hap), fderiv_mul hfa hbp, fderiv_mul hfb hap]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [originalGauss_partial_fderiv _ _ _ _ ha, originalGauss_partial_fderiv _ _ _ _ hb]
  ring

theorem physicalFourJet_mul {a b : Tangent → ℝ} (ha : ContDiffAt ℝ 2 a 0)
    (hb : ContDiffAt ℝ 2 b 0) :
    physicalFourJet (fun v => a v*b v) = (physicalJetMul a).mulVec (physicalFourJet b) := by
  have hfa := ha.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hfb := hb.differentiableAt (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, physicalJetMul, physicalFourJet,
      fderiv_mul hfa hfb, mixed_mul ha hb] <;> ring

theorem physicalFourJet_germ {f g : Tangent → ℝ} (h : f =ᶠ[𝓝 (0 : Tangent)] g) :
    physicalFourJet f = physicalFourJet g := by
  have hh := h.eventuallyEq_nhds
  have hd : fderiv ℝ f =ᶠ[𝓝 (0 : Tangent)] fderiv ℝ g := by
    filter_upwards [hh] with x hx
    exact hx.fderiv_eq
  simp only [physicalFourJet, h.eq_of_nhds, h.fderiv_eq, hd.fderiv_eq]

theorem physicalFourJet_taylor (f : Tangent → ℝ) :
    physicalFourJet f =
      ![spatialTaylorCoeff 0 0 f, spatialTaylorCoeff 1 0 f,
        spatialTaylorCoeff 0 1 f, spatialTaylorCoeff 1 1 f] := by
  ext i
  fin_cases i
  · exact (spatialTaylorCoeff_zero f).symm
  · simp [physicalFourJet, spatialTaylorCoeff, spatialSlots]
  · simp [physicalFourJet, spatialTaylorCoeff, spatialSlots]
  · simp [physicalFourJet, spatialTaylorCoeff, spatialSlots, iteratedFDeriv_two_apply]

private theorem lift_first {G : (Fin 3 → ℝ) → ℝ} {c : Tangent → ℝ} {v : Tangent}
    (u : Tangent) (hG : DifferentiableAt ℝ G (originalNormalLift c v))
    (hc : DifferentiableAt ℝ c v) :
    fderiv ℝ (G ∘ originalNormalLift c) v u =
      fderiv ℝ G (originalNormalLift c v) (originalNormalLiftLinear c v u) := by
  rw [fderiv_comp v hG (originalNormalLift_hasFDerivAt c v hc).differentiableAt,
    (originalNormalLift_hasFDerivAt c v hc).fderiv]
  rfl

private theorem lift_mixed {G : (Fin 3 → ℝ) → ℝ} {c : Tangent → ℝ} {v : Tangent}
    (u w : Tangent) (hG : ContDiffAt ℝ 2 G (originalNormalLift c v))
    (hc : ContDiffAt ℝ 2 c v) :
    fderiv ℝ (fderiv ℝ (G ∘ originalNormalLift c)) v w u =
      fderiv ℝ (fderiv ℝ G) (originalNormalLift c v)
        (originalNormalLiftLinear c v w) (originalNormalLiftLinear c v u) +
      fderiv ℝ (fderiv ℝ c) v w u * fderiv ℝ G (originalNormalLift c v) exPhysical := by
  have hX := originalNormalLift_hasFDerivAt c v (hc.differentiableAt (by norm_num))
  have hDG := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA := hDG.comp v hX.differentiableAt
  have hGs : ContDiffAt ℝ 2 (G ∘ originalNormalLift c) v := by
    apply hG.comp v
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hc
    · exact (contDiff_apply ℝ ℝ 0).contDiffAt
    · exact (contDiff_apply ℝ ℝ 1).contDiffAt
  have he : (fun t => fderiv ℝ (G ∘ originalNormalLift c) t u) =ᶠ[𝓝 v]
      (fun t => fderiv ℝ G (originalNormalLift c t) (originalNormalLiftLinear c t u)) := by
    filter_upwards [hX.continuousAt.eventually (hG.eventually (by norm_num)),
      hc.eventually (by norm_num)] with t hGt hct
    exact lift_first u (hGt.differentiableAt (by norm_num)) (hct.differentiableAt (by norm_num))
  have hm := originalNormal_clm_apply_fderiv (fun t => fderiv ℝ G (originalNormalLift c t))
    (fun t => originalNormalLiftLinear c t u) v w hA
    (originalNormalLiftLinear_differentiableAt c v u hc)
  have hComp := congrArg (fun L : Tangent →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ) => L w)
    (hDG.hasFDerivAt.comp v hX).fderiv
  simp only [Function.comp_def,ContinuousLinearMap.comp_apply] at hComp
  rw [← originalGauss_partial_fderiv _ _ _ _ hGs, he.fderiv_eq, hm,
    hComp, originalNormalLiftLinear_fderiv c v u w hc, originalNormal_linear_normal, add_comm]

private theorem zero_lift {c : Tangent → ℝ} (h : c 0 = 0) :
    originalNormalLift c 0 = 0 := by
  ext i
  fin_cases i <;> simp [originalNormalLift, h]

private theorem lift_basis_y (c : Tangent → ℝ) (h : fderiv ℝ c 0 ey = 0) :
    originalNormalLiftLinear c 0 ey = eyPhysical := by
  rw [originalNormalLiftLinear_apply, h]
  ext i
  fin_cases i <;> simp [ey, Pi.single_apply]

private theorem lift_basis_z (c : Tangent → ℝ) (h : fderiv ℝ c 0 ez = 0) :
    originalNormalLiftLinear c 0 ez = ezPhysical := by
  rw [originalNormalLiftLinear_apply, h]
  ext i
  fin_cases i <;> simp [ez, Pi.single_apply]

theorem physicalFourJet_lift_at_normalized {G : (Fin 3 → ℝ) → ℝ} {c : Tangent → ℝ}
    (hc : ContDiffAt ℝ 2 c 0) (hG : ContDiffAt ℝ 2 G 0) (hN : physicalFourJet c = 0) :
    physicalFourJet (G ∘ originalNormalLift c) = rawPhysicalFourJet G := by
  have hC : c 0 = 0 := congrFun hN (0 : Fin 4)
  have hY : fderiv ℝ c 0 ey = 0 := congrFun hN (1 : Fin 4)
  have hZ : fderiv ℝ c 0 ez = 0 := congrFun hN (2 : Fin 4)
  have hM : fderiv ℝ (fderiv ℝ c) 0 ey ez = 0 := congrFun hN (3 : Fin 4)
  have hG' : ContDiffAt ℝ 2 G (originalNormalLift c 0) := by rwa [zero_lift hC]
  ext i
  fin_cases i
  · change G (originalNormalLift c 0) = G 0
    rw [zero_lift hC]
  · change fderiv ℝ (G ∘ originalNormalLift c) 0 ey = _
    rw [lift_first ey (hG'.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num)),
      zero_lift hC, lift_basis_y c hY]
    rfl
  · change fderiv ℝ (G ∘ originalNormalLift c) 0 ez = _
    rw [lift_first ez (hG'.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num)),
      zero_lift hC, lift_basis_z c hZ]
    rfl
  · change fderiv ℝ (fderiv ℝ (G ∘ originalNormalLift c)) 0 ey ez = _
    rw [lift_mixed ez ey hG' hc, zero_lift hC, lift_basis_y c hY, lift_basis_z c hZ, hM,
      zero_mul, add_zero]
    rfl

theorem physicalFourJet_zero_of_constraints {G : (Fin 3 → ℝ) → ℝ} {c : Tangent → ℝ}
    (hc : ContDiffAt ℝ 2 c 0) (hG : ContDiffAt ℝ 2 G 0) (hC : c 0 = 0)
    (hRoot : ∀ᶠ v in 𝓝 (0 : Tangent), G (originalNormalLift c v) = 0)
    (hPivot : fderiv ℝ G 0 exPhysical ≠ 0) (hN : rawPhysicalFourJet G = 0) :
    physicalFourJet c = 0 := by
  have hRawY : fderiv ℝ G 0 eyPhysical = 0 := congrFun hN (1 : Fin 4)
  have hRawZ : fderiv ℝ G 0 ezPhysical = 0 := congrFun hN (2 : Fin 4)
  have hRawM : fderiv ℝ (fderiv ℝ G) 0 eyPhysical ezPhysical = 0 := congrFun hN (3 : Fin 4)
  have hG' : ContDiffAt ℝ 2 G (originalNormalLift c 0) := by rwa [zero_lift hC]
  have hYeq : (![0,ey 0,ey 1] : Fin 3 → ℝ) = eyPhysical := by
    ext i
    fin_cases i <;> simp [ey, Pi.single_apply]
  have hZeq : (![0,ez 0,ez 1] : Fin 3 → ℝ) = ezPhysical := by
    ext i
    fin_cases i <;> simp [ez, Pi.single_apply]
  have hY := originalNormal_root_first_equation G c 0 ey
    (hG'.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num)) hRoot
  rw [zero_lift hC, hYeq, hRawY, add_zero] at hY
  have hy := (mul_eq_zero.mp hY).resolve_right hPivot
  have hZ := originalNormal_root_first_equation G c 0 ez
    (hG'.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num)) hRoot
  rw [zero_lift hC, hZeq, hRawZ, add_zero] at hZ
  have hz := (mul_eq_zero.mp hZ).resolve_right hPivot
  have hM := originalNormal_root_second_identity G c 0 ez ey hG' hc hRoot
  rw [zero_lift hC, lift_basis_y c hy, lift_basis_z c hz, hRawM, zero_add] at hM
  have hm := (mul_eq_zero.mp hM).resolve_right hPivot
  ext i
  fin_cases i
  · exact hC
  · exact hy
  · exact hz
  · exact hm

def physicalGraphBlock (κ : Tangent → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  physicalJetMul (fun v => -(κ v)⁻¹)

theorem physicalGraphBlock_det (κ : Tangent → ℝ) :
    (physicalGraphBlock κ).det = ((κ 0)⁻¹)^4 := by
  rw [physicalGraphBlock, physicalJetMul_det]
  ring

/-- The four graph rows respond only to the same four raw polynomial
constraints, even for perturbations transverse to the constraint slice. -/
theorem physicalFourJet_graph_variation {G : (Fin 3 → ℝ) → ℝ} {c κ dc : Tangent → ℝ}
    (hc : ContDiffAt ℝ 2 c 0) (hG : ContDiffAt ℝ 2 G 0)
    (hκ : ContDiffAt ℝ 2 κ 0) (hκ₀ : κ 0 ≠ 0) (hN : physicalFourJet c = 0)
    (hδ : dc =ᶠ[𝓝 (0 : Tangent)]
      fun v => -(κ v)⁻¹ * G (originalNormalLift c v)) :
    physicalFourJet dc = (physicalGraphBlock κ).mulVec (rawPhysicalFourJet G) := by
  have hC : c 0 = 0 := congrFun hN (0 : Fin 4)
  have hG' : ContDiffAt ℝ 2 G (originalNormalLift c 0) := by rwa [zero_lift hC]
  have hS : ContDiffAt ℝ 2 (G ∘ originalNormalLift c) 0 := by
    apply hG'.comp 0
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hc
    · exact (contDiff_apply ℝ ℝ 0).contDiffAt
    · exact (contDiff_apply ℝ ℝ 1).contDiffAt
  have hInv : ContDiffAt ℝ 2 (fun v => -(κ v)⁻¹) 0 := (hκ.inv hκ₀).neg
  rw [physicalFourJet_germ hδ]
  change physicalFourJet (fun v => -(κ v)⁻¹ * (G ∘ originalNormalLift c) v) = _
  rw [physicalFourJet_mul hInv hS, physicalFourJet_lift_at_normalized hc hG hN]
  rfl

private theorem normalValue_fderiv_x_at_zero {k n : ℕ} (F : FullCoefficients k) :
    fderiv ℝ (normalValue k F n) 0 exPhysical = normalValue k F (n+1) 0 := by
  let line : ℝ → (Fin 3 → ℝ) := fun t => t • exPhysical
  have hl : HasDerivAt line exPhysical 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const exPhysical
  have hComp := ((normalValue_contDiff k F n 1).differentiable (by norm_num))
    (line 0) |>.hasFDerivAt.comp_hasDerivAt 0 hl
  have hEq : (fun t => normalValue k F n (line t)) =
      fun t => normalValue k F n ![t,(0 : Tangent) 0,(0 : Tangent) 1] := by
    funext t
    congr 1
    ext i
    fin_cases i <;> simp [line]
  change HasDerivAt (fun t => normalValue k F n (line t)) _ 0 at hComp
  rw [hEq] at hComp
  have hx := hComp.deriv.symm.trans (normalValue_hasDerivAt_x k F n 0 0).deriv
  simpa [line, show (![0,0,0] : Fin 3 → ℝ) = 0 by ext i; fin_cases i <;> rfl] using hx

/-- Exact off-slice coefficient differential of the physical Gauss graph rows.
The root is the actual branch on the original joint coefficient neighborhood. -/
theorem actual_physicalGauss_four_rows {k n : ℕ} {C : FullCoefficients k × Tangent → ℝ}
    (F R : FullCoefficients k) (hC : ContDiffAt ℝ 2 C (F,0)) (hC₀ : C (F,0) = 0)
    (hRoot : ∀ᶠ q in 𝓝 (F, (0 : Tangent)), physicalScalar n C q = 0)
    (hκ₀ : normalValue k F (n+1) 0 ≠ 0)
    (hN : rawPhysicalFourJet (normalValue k F n) = 0) :
    let κ := fun v => physicalScalar (n+1) C (F,v)
    physicalFourJet (fun v => C (F,v)) = 0 ∧
      physicalFourJet (graphDirection C F R) =
        (physicalGraphBlock κ).mulVec (rawPhysicalFourJet (normalValue k R n)) ∧
      (physicalGraphBlock κ).det = ((normalValue k F (n+1) 0)⁻¹)^4 := by
  let κ := fun v => physicalScalar (n+1) C (F,v)
  let c := fun v => C (F,v)
  let g := fun q : FullCoefficients k × Tangent => physicalScalar n C q
  have hι : ContDiffAt ℝ 2 (fun v : Tangent => (F,v)) 0 := contDiffAt_const.prodMk contDiffAt_id
  have hc : ContDiffAt ℝ 2 c 0 := hC.comp 0 hι
  have hκ : ContDiffAt ℝ 2 κ 0 := (physicalScalar_contDiffAt (n+1) C _ hC).comp 0 hι
  have hκEq : κ 0 = normalValue k F (n+1) 0 := by
    change normalValue k F (n+1) (originalNormalLift c 0) = _
    rw [zero_lift hC₀]
  have hk0 : κ 0 ≠ 0 := hκEq ▸ hκ₀
  have hRoot' : g =ᶠ[𝓝 (F, (0 : Tangent))] fun _ => 0 := hRoot
  have hRootC := hι.continuousAt.eventually hRoot
  have hNorm : physicalFourJet c = 0 :=
    physicalFourJet_zero_of_constraints hc (normalValue_contDiff k F n 2).contDiffAt hC₀ hRootC
      (normalValue_fderiv_x_at_zero F ▸ hκ₀) hN
  have hdc : graphDirection C F R =ᶠ[𝓝 (0 : Tangent)]
      fun v => -(κ v)⁻¹ * normalValue k R n (originalNormalLift c v) := by
    filter_upwards [hι.continuousAt.eventually (hC.eventually (by norm_num)),
      hι.continuousAt.eventually hRoot'.eventuallyEq_nhds,
      hκ.continuousAt.eventually (isOpen_ne.mem_nhds hk0)] with v hCv hRootv hκv
    have hin : ContinuousAt (fun P : FullCoefficients k => (P,v)) F :=
      continuousAt_id.prodMk continuousAt_const
    have hv := actualGraph_direction n C F R v (hCv.of_le (by norm_num))
      (hin.eventually hRootv) hκv
    rw [hv]
    simp only [κ,c,variationScalar,graphPhysicalPoint,originalNormalLift,div_eq_mul_inv]
    ring
  refine ⟨hNorm, physicalFourJet_graph_variation hc (normalValue_contDiff k R n 2).contDiffAt
    hκ hk0 hNorm hdc, ?_⟩
  change (physicalGraphBlock κ).det = _
  rw [physicalGraphBlock_det, hκEq]

theorem physicalFourJet_parameter_direction {k : ℕ}
    (C : FullCoefficients k × Tangent → ℝ) (F R : FullCoefficients k)
    (hC : ContDiffAt ℝ 3 C (F,0)) :
    (fun i => fderiv ℝ (fun P => physicalFourJet (fun v => C (P,v)) i) F R) =
      physicalFourJet (graphDirection C F R) := by
  simp only [physicalFourJet_taylor]
  ext i
  fin_cases i
  · exact fderiv_parameter_spatialTaylorCoeff C F R 0 0 (hC.of_le (by norm_num))
  · exact fderiv_parameter_spatialTaylorCoeff C F R 1 0
      (hC.of_le (by exact_mod_cast (Nat.le_succ 2)))
  · exact fderiv_parameter_spatialTaylorCoeff C F R 0 1
      (hC.of_le (by exact_mod_cast (Nat.le_succ 2)))
  · exact fderiv_parameter_spatialTaylorCoeff C F R 1 1 hC

theorem actual_physicalGauss_four_row_jacobian {k n : ℕ} {C : FullCoefficients k × Tangent → ℝ}
    (F R : FullCoefficients k) (hC : ContDiffAt ℝ 3 C (F,0)) (hC₀ : C (F,0) = 0)
    (hRoot : ∀ᶠ q in 𝓝 (F, (0 : Tangent)), physicalScalar n C q = 0)
    (hκ₀ : normalValue k F (n+1) 0 ≠ 0)
    (hN : rawPhysicalFourJet (normalValue k F n) = 0) :
    let κ := fun v => physicalScalar (n+1) C (F,v)
    (fun i => fderiv ℝ (fun P => physicalFourJet (fun v => C (P,v)) i) F R) =
      (physicalGraphBlock κ).mulVec (rawPhysicalFourJet (normalValue k R n)) ∧
      (physicalGraphBlock κ).det = ((normalValue k F (n+1) 0)⁻¹)^4 := by
  rw [physicalFourJet_parameter_direction C F R hC]
  have hC' : ContDiffAt ℝ 2 C (F,0) := hC.of_le (by exact_mod_cast (Nat.le_succ 2))
  exact (actual_physicalGauss_four_rows F R hC' hC₀ hRoot hκ₀ hN).2

end
end PaperI.GaussAtlas
