import PaperILean.OriginalFullParentCoreAssembly
import PaperILean.OriginalFullParentCorePhysicalStopFormula

/-! Common real formulas for the exact reference model, the original
normalization pivots, and the complete outer parent frame. -/

noncomputable section
namespace PaperI.FullParentCore
open Set FirstOrder
open scoped Matrix Classical
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev ModelDatumIndex (k : ℕ) := MonomialIndex k ⊕ Fin 5

def modelDatumCoordinates {k : ℕ} (D : CoreModelDatum k) : ModelDatumIndex k → ℝ :=
  Sum.elim D.phase ![D.r,D.B,D.gamma,D.lam,D.mu]

def modelDatumOfCoordinates {k : ℕ} (D : ModelDatumIndex k → ℝ) : CoreModelDatum k :=
  ⟨D ∘ Sum.inl,D (Sum.inr 0),D (Sum.inr 1),D (Sum.inr 2),D (Sum.inr 3),D (Sum.inr 4)⟩

theorem modelDatumOfCoordinates_modelDatumCoordinates {k : ℕ} (D : CoreModelDatum k) :
    modelDatumOfCoordinates (modelDatumCoordinates D) = D := by
  cases D
  rfl

theorem modelDatumCondition_definable {α : Type*} [Finite α] {k : ℕ} (n : ℕ)
    (F : MonomialIndex k → MvPolynomial α ℝ) (r B γ lam mu H b : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      let e := MvPolynomial.eval v
      e r*e γ=0 ∧ |e r|≤e H ∧ |e B|≤e H ∧ |e γ|≤e H ∧ e b≤|e B| ∧
      isOriginalProfileModel (fun i => e (F i)) (e r) (e B) (e γ) (e lam) (e mu) ∧
      coefficientEuclideanNorm (fun i => e (F i))≤e H ∧
      originalNormalPhase (fun i => e (F i)) n 0=0 ∧ e b≤|originalNormalPhase (fun i => e (F i)) (n+1) 0|} := by
  have hRG := realPolynomial_zero_definable (r*γ)
  have hr := polynomialAbs_le_definable r H
  have hB := polynomialAbs_le_definable B H
  have hγ := polynomialAbs_le_definable γ H
  have hb := polynomial_le_abs_definable b B
  have hPr := isOriginalProfileModel_definable F r B γ lam mu
  have hN := polynomial_coefficient_defect_definable F (fun _ => 0) H
  have hZ := realPolynomial_zero_definable (originalNormalValuePolynomial F 0 n)
  have hM := polynomial_le_abs_definable b (originalNormalValuePolynomial F 0 (n+1))
  convert hRG.inter (hr.inter (hB.inter (hγ.inter (hb.inter (hPr.inter (hN.inter (hZ.inter hM))))))) using 1
  ext v
  have hzero : (fun i : MonomialIndex k => MvPolynomial.eval v (0 : MvPolynomial α ℝ)) = 0 := by
    ext i; simp
  have hOrigin : (fun j : Fin 3 => MvPolynomial.eval v ((0 : Fin 3 → MvPolynomial α ℝ) j)) = 0 := by
    ext i; simp
  simp only [Set.mem_setOf_eq,mem_inter_iff,map_mul,originalNormalValuePolynomial_eval,hzero,hOrigin,sub_zero]

theorem existsConditionedCloseModel_definable {α : Type*} [Finite α] {k : ℕ} (n : ℕ)
    (F : MonomialIndex k → MvPolynomial α ℝ) (H b R : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      ∃ D : CoreModelDatum k,
        let e := MvPolynomial.eval v
        D.r*D.gamma=0 ∧ |D.r|≤e H ∧ |D.B|≤e H ∧ |D.gamma|≤e H ∧ e b≤|D.B| ∧
        isOriginalProfileModel D.phase D.r D.B D.gamma D.lam D.mu ∧ coefficientEuclideanNorm D.phase≤e H ∧
        originalNormalPhase D.phase n 0=0 ∧ e b≤|originalNormalPhase D.phase (n+1) 0| ∧
        coefficientEuclideanNorm ((fun i => e (F i))-D.phase)≤e R} := by
  let ex : α → α ⊕ ModelDatumIndex k := Sum.inl
  let F' : MonomialIndex k → MvPolynomial (α ⊕ ModelDatumIndex k) ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inl i))
  let G' := fun i => MvPolynomial.rename ex (F i)
  let X : Fin 5 → MvPolynomial (α ⊕ ModelDatumIndex k) ℝ := fun i => MvPolynomial.X (Sum.inr (Sum.inr i))
  have hc := modelDatumCondition_definable n F' (X 0) (X 1) (X 2) (X 3) (X 4)
    (MvPolynomial.rename ex H) (MvPolynomial.rename ex b)
  have hd := polynomial_coefficient_defect_definable G' F' (MvPolynomial.rename ex R)
  convert realDefinable_exists (hc.inter hd) using 1
  ext v
  simp only [Set.mem_setOf_eq,mem_inter_iff,MvPolynomial.eval_X,MvPolynomial.eval_rename,Function.comp_def,ex,F',G',X,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨D,h⟩
    exact ⟨modelDatumCoordinates D,by simpa [modelDatumCoordinates,and_assoc] using h⟩
  · rintro ⟨w,h⟩
    exact ⟨modelDatumOfCoordinates w,by simpa [modelDatumOfCoordinates,Function.comp_def,and_assoc] using h⟩

theorem innerModelCertificate_definable {α : Type*} [Finite α] {k : ℕ} (n : ℕ)
    (F J D : MonomialIndex k → MvPolynomial α ℝ) (g : Fin 6 → MvPolynomial α ℝ)
    (r B γ lam mu : MvPolynomial α ℝ) (H invH δ : ℝ) (hH : 1 ≤ H) (hinv : invH=1/H) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      let e := MvPolynomial.eval v
      let G : CoefficientSpace k := fun i => e (J i)
      let f : Fin 6 → ℝ := fun i => e (g i)
      let model : CoreModelDatum k := ⟨fun i => e (D i),e r,e B,e γ,e lam,e mu⟩
      ‖f‖≤H ∧ originalNullFrameRows (fun i => e (F i)) n f ∧ model.conditioned n H ∧
      coefficientEuclideanNorm (G-model.phase)≤δ ∧ originalNormalPhase G (n+1) 0≠0 ∧
      normalSecondForm G n 0 ![0,0,1] ![0,1,0]≠0} := by
  let a := originalNormalValuePolynomial J 0 (n+1)
  let z : Fin 3 → MvPolynomial α ℝ := ![0,0,1]
  let y : Fin 3 → MvPolynomial α ℝ := ![0,1,0]
  let b := originalNormalSecondPolynomial J 0 z y n
  have hN := realDefinable_finite_all (fun i => polynomialAbs_le_definable (g i) (MvPolynomial.C H))
  have hR := originalNullFrameRows_definable F g n
  have hD := modelDatumCondition_definable n D r B γ lam mu (MvPolynomial.C H) (MvPolynomial.C invH)
  have hδ := polynomial_coefficient_defect_definable J D (MvPolynomial.C δ)
  have hK := (realPolynomial_zero_definable a).compl
  have hB := (realPolynomial_zero_definable b).compl
  convert hN.inter (hR.inter (hD.inter (hδ.inter (hK.inter hB)))) using 1
  ext v
  have hO : (fun j : Fin 3 => MvPolynomial.eval v ((0 : Fin 3 → MvPolynomial α ℝ) j)) = 0 := by
    ext i; simp
  have hZ : (fun j : Fin 3 => MvPolynomial.eval v (z j)) = ![0,0,1] := by
    ext i; fin_cases i <;> simp [z]
  have hY : (fun j : Fin 3 => MvPolynomial.eval v (y j)) = ![0,1,0] := by
    ext i; fin_cases i <;> simp [y]
  simp only [Set.mem_setOf_eq,mem_inter_iff,mem_compl_iff,MvPolynomial.eval_C,a,b,
    originalNormalValuePolynomial_eval,originalNormalSecondPolynomial_eval,CoreModelDatum.conditioned,
    hO,hZ,hY,hinv,pi_norm_le_iff_of_nonneg (by linarith : 0≤H),Real.norm_eq_abs]

theorem mixed_pivot_polynomial_definable {α : Type*} [Finite α] (pivot a b : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      0≤MvPolynomial.eval v pivot ∧ MvPolynomial.eval v pivot * |MvPolynomial.eval v a| ≤ |MvPolynomial.eval v b|} := by
  have h := (realPolynomial_nonneg_definable pivot).inter
    ((polynomial_le_abs_definable (pivot*a) b).inter (polynomial_le_abs_definable (pivot*(-a)) b))
  convert h using 1
  ext v
  simp only [Set.mem_setOf_eq,mem_inter_iff,map_mul,map_neg]
  apply and_congr_right
  intro hpos
  nth_rw 1 [abs_eq_max_neg]
  rw [mul_max_of_nonneg _ _ hpos,max_le_iff]

theorem physicalFrameWindowWithPivots_definable {α : Type*} [Finite α] {k : ℕ} (n : ℕ)
    (F J : MonomialIndex k → MvPolynomial α ℝ) (g : Fin 6 → MvPolynomial α ℝ)
    (q : Fin 3 → MvPolynomial α ℝ) (B : Matrix (Fin 3) (Fin 3) (MvPolynomial α ℝ))
    (P defect center matrix det slope pivot additionalStop H invH : MvPolynomial α ℝ)
    (lo hi : Fin 3 → MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v : α → ℝ |
      let e := MvPolynomial.eval v
      let G : CoefficientSpace k := fun i => e (J i)
      let p : PhysicalSpace := fun i => e (q i)
      let C : Matrix (Fin 3) (Fin 3) ℝ := fun i j => e (B i j)
      originalNullFrameRows (fun i => e (F i)) n (fun i => e (g i)) ∧ |e (g 3)| ≤ e slope ∧
      e pivot ≤ |originalNormalPhase G (n+1) 0| ∧
      (0≤e pivot ∧ e pivot*|originalNormalPhase G (n+1) 0| ≤ |normalSecondForm G n 0 ![0,0,1] ![0,1,0]|) ∧
      (∃ D : CoreModelDatum k, D.r*D.gamma=0 ∧ |D.r|≤e H ∧ |D.B|≤e H ∧ |D.gamma|≤e H ∧ e invH≤|D.B| ∧
        isOriginalProfileModel D.phase D.r D.B D.gamma D.lam D.mu ∧ coefficientEuclideanNorm D.phase≤e H ∧
        originalNormalPhase D.phase n 0=0 ∧ e invH≤|originalNormalPhase D.phase (n+1) 0| ∧
        coefficientEuclideanNorm (G-D.phase)≤e defect) ∧
      (physicalEuclideanNorm p≤e center ∧ matrixFullHSNorm C≤e matrix ∧
      0<C.det ∧ C.det=e det ∧
      (∀ i : Fin 3, e (lo i)≤descendingSingularValues C i.rev ∧ descendingSingularValues C i.rev≤e (hi i)) ∧
      2≤e P ∧ AugmentedTranslationStopped (e P) (G,p,C)) ∧
      (∀ u : PhysicalSpace, (e additionalStop)^2*physicalEuclideanNorm u^2≤
        coefficientEuclideanNorm (directionalCoefficientMap k u G)^2+physicalEuclideanNorm (C*ᵥu)^2)} := by
  let a := originalNormalValuePolynomial J 0 (n+1)
  let b := originalNormalSecondPolynomial J 0 ![0,0,1] ![0,1,0] n
  have hR := originalNullFrameRows_definable F g n
  have hSlope := polynomialAbs_le_definable (g 3) slope
  have hN := polynomial_le_abs_definable pivot a
  have hM := mixed_pivot_polynomial_definable pivot a b
  have hC := existsConditionedCloseModel_definable n J H invH defect
  have hW := polynomialFullParentWindows_definable J J q B P 0 center matrix det lo hi
  have hS := polynomialQuantitativeStop_definable J q B additionalStop
  convert hR.inter (hSlope.inter (hN.inter (hM.inter (hC.inter (hW.inter hS))))) using 1
  ext v
  simp only [Set.mem_setOf_eq,mem_inter_iff,map_mul,map_neg,a,b,originalNormalValuePolynomial_eval,
    originalNormalSecondPolynomial_eval,Pi.zero_apply,map_zero,sub_self,coefficientEuclideanNorm_eq_norm,norm_zero,le_refl,true_and]
  have hZ : (fun j : Fin 3 => MvPolynomial.eval v ((![0,0,1] : Fin 3 → MvPolynomial α ℝ) j)) = ![0,0,1] := by
    ext i; fin_cases i <;> simp
  have hY : (fun j : Fin 3 => MvPolynomial.eval v ((![0,1,0] : Fin 3 → MvPolynomial α ℝ) j)) = ![0,1,0] := by
    ext i; fin_cases i <;> simp
  have hO : (fun _ : Fin 3 => (0 : ℝ)) = 0 := by
    ext i; simp
  rw [hY,hZ,hO]
  rfl

def jointCoreFramePolynomial {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (g : Fin 6 → MvPolynomial α ℝ) (i : MonomialIndex k) : MvPolynomial α ℝ :=
  MvPolynomial.bind₁ (Sum.elim F g) (jointOrbitPolynomial i)

theorem jointCoreFramePolynomial_eval {α : Type*} {k : ℕ} (F : MonomialIndex k → MvPolynomial α ℝ)
    (g : Fin 6 → MvPolynomial α ℝ) (v : α → ℝ) :
    (fun i => MvPolynomial.eval v (jointCoreFramePolynomial F g i)) =
      originalUpperCoefficientPullback (fun i => MvPolynomial.eval v (F i)) (fun i => MvPolynomial.eval v (g i)) := by
  funext i
  rw [jointCoreFramePolynomial,eval_polynomial_substitution]
  have he : (fun j => MvPolynomial.eval v (Sum.elim F g j)) =
      Sum.elim (fun j => MvPolynomial.eval v (F j)) (fun j => MvPolynomial.eval v (g j)) := by funext j; cases j <;> rfl
  rw [he,jointOrbitPolynomial_eval]

theorem coreOuterFrame_definable {k : ℕ} (n : ℕ) (q : PhysicalSpace) (C : PositiveFrame)
    (W : CoreOuterThresholds) (H : ℝ) (hP : 2≤W.stop) (hpiv : 0≤W.pivot) :
    (univ : Set ℝ).Definable Language.ring {x : (MonomialIndex k ⊕ Fin 6) → ℝ |
      CoreOuterFrame (x ∘ Sum.inl) n q C W H (x ∘ Sum.inr)} := by
  let F : MonomialIndex k → MvPolynomial (MonomialIndex k ⊕ Fin 6) ℝ := fun i => MvPolynomial.X (Sum.inl i)
  let g : Fin 6 → MvPolynomial (MonomialIndex k ⊕ Fin 6) ℝ := fun i => MvPolynomial.X (Sum.inr i)
  let J := jointCoreFramePolynomial F g
  let C' : Matrix (Fin 3) (Fin 3) (MvPolynomial (MonomialIndex k ⊕ Fin 6) ℝ) :=
    Matrix.of (fun i j => MvPolynomial.C (C.val i j)) * !![1,g 0,g 1;0,1,g 3;0,0,1]
  let q' : Fin 3 → MvPolynomial (MonomialIndex k ⊕ Fin 6) ℝ :=
    (fun i => MvPolynomial.C (q i)) + Matrix.of (fun i j => MvPolynomial.C (C.val i j)) *ᵥ ![g 2,g 4,g 5]
  have h := physicalFrameWindowWithPivots_definable n F J g q' C' (MvPolynomial.C W.stop)
    (MvPolynomial.C W.defect) (MvPolynomial.C W.center) (MvPolynomial.C W.matrix) (MvPolynomial.C W.determinant)
    (MvPolynomial.C W.slope) (MvPolynomial.C W.pivot) (MvPolynomial.C W.additionalStop) (MvPolynomial.C H)
    (MvPolynomial.C (1/H)) (fun i => MvPolynomial.C (W.lo i)) (fun i => MvPolynomial.C (W.hi i))
  convert h using 1
  ext x
  have hEval (j : Fin 6) : MvPolynomial.eval x (g j) = x (Sum.inr j) := MvPolynomial.eval_X (Sum.inr j)
  have hC : (fun i j => MvPolynomial.eval x (C' i j)) = (originalModelBoxPhysicalFrame C (x ∘ Sum.inr)).val := by
    ext i j
    have he' : (MvPolynomial.eval x).mapMatrix C' =
        (MvPolynomial.eval x).mapMatrix (Matrix.of (fun i j => MvPolynomial.C (C.val i j))) *
          (MvPolynomial.eval x).mapMatrix !![1,g 0,g 1;0,1,g 3;0,0,1] := by
      unfold C'
      exact map_mul _ _ _
    have hC₁ : (MvPolynomial.eval x).mapMatrix (Matrix.of (fun i j => MvPolynomial.C (C.val i j))) = C.val := by
      ext a b; simp
    have hC₂ : (MvPolynomial.eval x).mapMatrix !![1,g 0,g 1;0,1,g 3;0,0,1] = originalUpperLinearMatrix (x ∘ Sum.inr) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [originalUpperLinearMatrix,Function.comp_apply,g]
    rw [hC₁,hC₂] at he'
    exact congrFun (congrFun he' i) j
  have hQ : (fun i => MvPolynomial.eval x (q' i)) = originalModelBoxPhysicalCenter q C (x ∘ Sum.inr) := by
    funext i
    simp [q',originalModelBoxPhysicalCenter,Matrix.mulVec,dotProduct,MvPolynomial.eval_sum,
      Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,g,Function.comp_apply]
    ring
  have hJ : (fun i => MvPolynomial.eval x (J i)) = originalUpperCoefficientPullback (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    simpa only [F,g,MvPolynomial.eval_X,Function.comp_def] using jointCoreFramePolynomial_eval F g x
  simp only [Set.mem_setOf_eq,CoreOuterFrame,F,g,MvPolynomial.eval_X,hJ,hC,hQ,MvPolynomial.eval_C,hP,hpiv,
    true_and,(originalModelBoxPhysicalFrame C (x ∘ Sum.inr)).property,CoreModelDatum.conditioned,Function.comp_def,and_assoc]
  constructor
  · rintro ⟨hRows,hSlope,hN,hM,hMod,hCenter,hMat,hDet,⟨e,he,h01,h12,hE⟩,hS,hStop⟩
    have he' := (frameAscendingSingularValues_source _ e).mp ⟨he,h01,h12⟩
    exact ⟨hRows,hSlope,hN,hM,hMod,hCenter,hMat,(originalModelBoxPhysicalFrame C (x ∘ Sum.inr)).property,
      hDet,fun i => he' i ▸ hE i,hS,hStop⟩
  · rintro ⟨hRows,hSlope,hN,hM,hMod,hCenter,hMat,_,hDet,hE,hS,hStop⟩
    let e := fun i : Fin 3 => descendingSingularValues (originalModelBoxPhysicalFrame C (x ∘ Sum.inr)).val i.rev
    obtain ⟨he,h01,h12⟩ := (frameAscendingSingularValues_source _ e).mpr (fun _ => rfl)
    exact ⟨hRows,hSlope,hN,hM,hMod,hCenter,hMat,hDet,⟨e,he,h01,h12,hE⟩,hS,hStop⟩

end PaperI.FullParentCore
