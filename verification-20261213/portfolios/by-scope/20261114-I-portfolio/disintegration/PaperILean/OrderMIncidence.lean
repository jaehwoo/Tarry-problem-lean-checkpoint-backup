import PaperILean.OrderMSliceRows
import PaperILean.NullFiberCoordinates
import PaperILean.UpperAffineCoefficientDetOne
import PaperILean.NecessitySeedJacobianDifferential
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! The square incidence derivative, using every free ordinary monomial coordinate.
An endpoint chart retains the physical point in the null case and the Gauss point in the
Gauss case. The nonlinear null change to the manuscript's Haar coordinates follows separately. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PaperI.OrderMIncidence

open OrderMSlice
open NormalFibers (FrameSpace)

abbrev Center := Fin 2 → ℝ

def FreeIndex {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :=
  {a : MonomialIndex k // a ∉ Set.range r}

instance {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) : Fintype (FreeIndex r) := by
  classical
  unfold FreeIndex
  infer_instance

abbrev FreeCoordinates {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) := FreeIndex r → ℝ
abbrev Parameters {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :=
  (FreeCoordinates r × FrameSpace) × Center
abbrev PhysicalCoordinates (k : ℕ) := CoefficientSpace k × Center

theorem card_freeIndex {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    Fintype.card (FreeIndex r) = dimension k - 4 := by
  classical
  have hrange : Fintype.card (Set.range r) = 4 := by
    rw [← Fintype.card_congr (Equiv.ofInjective r r.injective)]
    exact Fintype.card_fin 4
  change Fintype.card {a : MonomialIndex k // a ∉ Set.range r} = _
  rw [Fintype.card_subtype_compl, hrange, card_monomialIndex]


/-- Decompose the actual monomial coordinates into the four raw rows and their complement. -/
def coefficientIndices {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) : FreeIndex r ⊕ Fin 4 ≃ MonomialIndex k := by
  classical
  exact ((Equiv.sumCongr (Equiv.refl _)
    (Equiv.ofInjective _ r.injective)).trans (Equiv.sumComm _ _)).trans
      (Equiv.sumCompl (· ∈ Set.range r))

@[simp] theorem coefficientIndices_free {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (a : FreeIndex r) :
    coefficientIndices r (Sum.inl a) = a.val := by
  classical
  rfl

@[simp] theorem coefficientIndices_normal {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (i : Fin 4) :
    coefficientIndices r (Sum.inr i) = r i := by
  classical
  rfl

def splitCoefficients {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    CoefficientSpace k ≃L[ℝ] FreeCoordinates r × FrameSpace :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (coefficientIndices r)).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ))

@[simp] theorem splitCoefficients_free {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (F : CoefficientSpace k)
    (a : FreeIndex r) : (splitCoefficients r F).1 a = F a.val := by
  change F (coefficientIndices r (Sum.inl a)) = F a.val
  rw [coefficientIndices_free]

@[simp] theorem splitCoefficients_normal {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (F : CoefficientSpace k)
    (i : Fin 4) : (splitCoefficients r F).2 i = F (r i) := by
  change F (coefficientIndices r (Sum.inr i)) = F (r i)
  rw [coefficientIndices_normal]

def splitCoefficientMeasurable {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    CoefficientSpace k ≃ᵐ FreeCoordinates r × FrameSpace :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (coefficientIndices r)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

theorem splitCoefficientMeasurable_eq {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    (splitCoefficientMeasurable r : CoefficientSpace k → _) = splitCoefficients r := rfl

theorem measurePreserving_splitCoefficients {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    MeasurePreserving (splitCoefficients r) := by
  rw [← splitCoefficientMeasurable_eq]
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)).comp
    (MeasurePreserving.symm _ (volume_measurePreserving_piCongrLeft (fun _ => ℝ)
      (coefficientIndices r)))

def zeroNormal {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    FreeCoordinates r →L[ℝ] CoefficientSpace k :=
  (splitCoefficients r).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ _ _)


def splitPhysical {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    PhysicalCoordinates k ≃L[ℝ] Parameters r :=
  (splitCoefficients r).prod (ContinuousLinearEquiv.refl ℝ Center)

def splitPhysicalMeasurable {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    PhysicalCoordinates k ≃ᵐ Parameters r :=
  (splitCoefficientMeasurable r).prodCongr (MeasurableEquiv.refl Center)

theorem measurePreserving_splitPhysical {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    MeasurePreserving (splitPhysicalMeasurable r) :=
  (measurePreserving_splitCoefficients r).prod (MeasurePreserving.id volume)

@[simp] theorem splitPhysicalMeasurable_apply {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (p : PhysicalCoordinates k) :
    splitPhysicalMeasurable r p = splitPhysical r p := rfl


private theorem smooth_affineCoefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (c : E → PhysicalSpace) (B : E → Fin 3 → Fin 3 → ℝ)
    (J : E → CoefficientSpace k) (hc : ContDiff ℝ ⊤ c) (hB : ContDiff ℝ ⊤ B)
    (hJ : ContDiff ℝ ⊤ J) :
    ContDiff ℝ ⊤ (fun x => affineCoefficientMap k (c x) (B x) (J x)) := by
  classical
  rw [contDiff_pi]
  intro a
  have he (x : E) :
      (affineCoefficientMap k (c x) (B x) (J x)) a =
      ∑ b, (J x) b * MvPolynomial.coeff (monomialExponent a)
        (affinePolynomialMap (c x) (B x) (MvPolynomial.monomial (monomialExponent b) 1)) := by
    rw [← coefficientPolynomial_coeff (affineCoefficientMap k (c x) (B x) (J x)) a,
      polynomial_affineCoefficientMap, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
      if_neg (Ne.symm (monomialExponent_ne_zero a)), sub_zero,
      coefficientPolynomial_eq_sum, map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro b _
    conv_lhs => rw [← mul_one ((J x) b), ← MvPolynomial.C_mul_monomial]
    rw [map_mul]
    change MvPolynomial.coeff _ ((MvPolynomial.aeval (affineCoordinate (c x) (B x)))
      (MvPolynomial.C (J x b)) * _) = _
    rw [MvPolynomial.aeval_C]
    change MvPolynomial.coeff _ (MvPolynomial.C (J x b) * _) = _
    rw [MvPolynomial.coeff_C_mul]
  simp_rw [he]
  apply ContDiff.sum
  intro b _
  apply ((contDiff_pi.mp hJ) b).mul
  exact NecessitySeedJacobian.contDiff_coeff_affinePolynomialMap c B hc hB _ _

theorem smooth_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (J : E → CoefficientSpace k) (g : E → Fin 6 → ℝ)
    (hJ : ContDiff ℝ ⊤ J) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun x => originalUpperCoefficientPullback (J x) (g x)) := by
  have hg' := contDiff_pi.mp hg
  apply smooth_affineCoefficient
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hg' 2
    · exact hg' 4
    · exact hg' 5
  · rw [contDiff_pi]
    intro i
    rw [contDiff_pi]
    intro j
    fin_cases i <;> fin_cases j <;>
      first | exact contDiff_const | exact hg' 0 | exact hg' 1 | exact hg' 3
  · exact hJ


theorem smooth_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → Fin 6 → ℝ) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun x => originalUpperAffineInv (g x)) := by
  have h := contDiff_pi.mp hg
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (h 0).neg
  · exact ((h 0).mul (h 3)).sub (h 1)
  · exact ((((h 2).neg.add ((h 0).mul (h 4))).add ((h 1).mul (h 5))).sub
      (((h 0).mul (h 3)).mul (h 5)))
  · exact (h 3).neg
  · exact ((h 3).mul (h 5)).sub (h 4)
  · exact (h 5).neg

/-- The actual subgroup coordinates, ordered by the four normalization columns. -/
def body : Chart → FrameSpace → Fin 6 → ℝ
  | .null => OrderMSlice.nullSubgroup
  | .gauss => GaussHTransverseJacobian.sourceCoordinates

/-- The fixed coset representative has the actual endpoint coordinates prescribed by the chart. -/
def seed : Chart → Center → Fin 6 → ℝ
  | .null => fun v => ![0, 0, 0, 0, v 0, v 1]
  | .gauss => fun v => ![v 0, 0, 0, 0, 0, v 1]

def frame (chart : Chart) (w : FrameSpace) (v : Center) : Fin 6 → ℝ :=
  originalUpperAffineComp (seed chart v) (body chart w)

theorem frame_null (w : FrameSpace) (v : Center) :
    frame .null w v = ![w 1, w 2, w 0, w 3, v 0, v 1] := by
  funext i
  fin_cases i <;> simp [frame, seed, body, OrderMSlice.nullSubgroup, originalUpperAffineComp]

theorem frame_gauss (w : FrameSpace) (v : Center) :
    frame .gauss w v = ![v 0, w 2 + v 0 * w 3, w 0 + v 0 * w 1, w 3, w 1, v 1] := by
  funext i
  fin_cases i <;> simp [frame, seed, body, GaussHTransverseJacobian.sourceCoordinates,
    originalUpperAffineComp]

theorem smooth_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (chart : Chart) (w : E → FrameSpace) (v : E → Center)
    (hw : ContDiff ℝ ⊤ w) (hv : ContDiff ℝ ⊤ v) :
    ContDiff ℝ ⊤ (fun x => frame chart (w x) (v x)) := by
  have hw' := contDiff_pi.mp hw
  have hv' := contDiff_pi.mp hv
  rw [contDiff_pi]
  intro i
  cases chart <;> fin_cases i <;> simp only [frame_null, frame_gauss,
    Matrix.cons_val_succ, Matrix.cons_val_zero] <;>
    first | exact hw' _ | exact hv' _ | exact (hw' _).add ((hv' _).mul (hw' _))

theorem smooth_body (chart : Chart) : ContDiff ℝ ⊤ (body chart) := by
  rw [contDiff_pi]
  intro i
  cases chart <;> fin_cases i <;> simp [body, OrderMSlice.nullSubgroup,
    GaussHTransverseJacobian.sourceCoordinates] <;> fun_prop

private theorem pullback_inv_right {k : ℕ} (F : CoefficientSpace k) (g : Fin 6 → ℝ) :
    originalUpperCoefficientPullback (originalUpperCoefficientPullback F
      (originalUpperAffineInv g)) g = F := by
  rw [originalUpperCoefficientPullback_comp, (originalUpperAffineComp_inv g).1,
    NullFiberCoordinates.coefficient_zero]

/-- The incidence map reconstructs the original coefficient vector through the inverse frame. -/
def incidenceMap {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k)
    (p : Parameters r) : PhysicalCoordinates k :=
  (originalUpperCoefficientPullback (zeroNormal r p.1.1)
    (originalUpperAffineInv (frame chart p.1.2 p.2)), p.2)

def squareIncidence {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) :
    Parameters r → Parameters r :=
  splitPhysical r ∘ incidenceMap chart r

theorem smooth_incidenceMap {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) :
    ContDiff ℝ ⊤ (incidenceMap chart r) := by
  apply ContDiff.prodMk _ (contDiff_id.snd)
  apply smooth_pullback
  · exact (zeroNormal r).contDiff.comp contDiff_id.fst.fst
  · exact smooth_inv _ (smooth_frame chart _ _ contDiff_id.fst.snd contDiff_id.snd)

theorem smooth_squareIncidence {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) :
    ContDiff ℝ ⊤ (squareIncidence chart r) :=
  (splitPhysical r).toContinuousLinearMap.contDiff.comp (smooth_incidenceMap chart r)

private def fixedPullback {k : ℕ} (g : Fin 6 → ℝ) : CoefficientSpace k →L[ℝ] CoefficientSpace k :=
  (affineCoefficientMap k ![g 2, g 4, g 5] (originalUpperLinearMatrix g)).toContinuousLinearMap

private def physicalFixed {k : ℕ} (g : Fin 6 → ℝ) :
    PhysicalCoordinates k →L[ℝ] PhysicalCoordinates k :=
  (fixedPullback g).prodMap (ContinuousLinearMap.id ℝ Center)

private def fixedAct {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (g : Fin 6 → ℝ) :
    Parameters r →L[ℝ] Parameters r :=
  (splitPhysical r).toContinuousLinearMap.comp
    ((physicalFixed g).comp (splitPhysical r).symm.toContinuousLinearMap)

private theorem fixedAct_det {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (g : Fin 6 → ℝ) :
    (fixedAct r g).det = 1 := by
  let L : PhysicalCoordinates k →ₗ[ℝ] PhysicalCoordinates k :=
    LinearMap.prodMap (affineCoefficientMap k ![g 2, g 4, g 5]
      (originalUpperLinearMatrix g)) LinearMap.id
  let e := (splitPhysical r).toLinearEquiv
  change LinearMap.det ((e : PhysicalCoordinates k →ₗ[ℝ] Parameters r) ∘ₗ
    (L ∘ₗ (e.symm : Parameters r →ₗ[ℝ] PhysicalCoordinates k))) = 1
  calc
    _ = LinearMap.det L := LinearMap.det_conj L e
    _ = 1 := by
      simp [L, LinearMap.det_prodMap, originalUpperAffineCoefficient_det_one]

private def normalizedMap {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) (g : Fin 6 → ℝ) :
    Parameters r → Parameters r :=
  fixedAct r g ∘ squareIncidence chart r

private theorem hasFDerivAt_normalizedMap {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) (g : Fin 6 → ℝ)
    (p : Parameters r) :
    HasFDerivAt (normalizedMap chart r g)
      ((fixedAct r g).comp (fderiv ℝ (squareIncidence chart r) p)) p :=
  (fixedAct r g).hasFDerivAt.comp p
    ((smooth_squareIncidence chart r).differentiable (by simp) p).hasFDerivAt

private theorem normalizedMap_apply {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) (g : Fin 6 → ℝ)
    (p : Parameters r) :
    normalizedMap chart r g p = (splitCoefficients r
      (originalUpperCoefficientPullback (incidenceMap chart r p).1 g), p.2) := by
  unfold normalizedMap fixedAct squareIncidence
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem split_zeroNormal {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) (u : FreeCoordinates r) :
    splitCoefficients r (zeroNormal r u) = (u, 0) :=
  (splitCoefficients r).apply_symm_apply _

private theorem restrict_free_derivative {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) (p : Parameters r)
    (v : FreeCoordinates r) :
    (fderiv ℝ (normalizedMap chart r (frame chart p.1.2 p.2)) p) ((v, 0), 0) =
      ((v, 0), 0) := by
  let ins : FreeCoordinates r →L[ℝ] Parameters r :=
    (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)
  let embed : FreeCoordinates r → Parameters r := fun a => ((a, p.1.2), p.2)
  have he : HasFDerivAt embed ins p.1.1 := by
    have h := ins.hasFDerivAt (x := p.1.1)
    simpa [embed, ins, ContinuousLinearMap.comp_apply] using h.add_const ((0, p.1.2), p.2)
  let g := frame chart p.1.2 p.2
  let E : FreeCoordinates r → Parameters r := fun a => ((a, 0), p.2)
  have hsame : normalizedMap chart r g ∘ embed = E := by
    funext a
    rw [Function.comp_apply, normalizedMap_apply]
    change (splitCoefficients r (originalUpperCoefficientPullback
      (originalUpperCoefficientPullback (zeroNormal r a) (originalUpperAffineInv g)) g), p.2)
      = ((a, 0), p.2)
    rw [pullback_inv_right, split_zeroNormal]
  have hE : HasFDerivAt E ins p.1.1 := by
    have h := ins.hasFDerivAt (x := p.1.1)
    simpa [E, ins, ContinuousLinearMap.comp_apply] using h.add_const ((0, 0), p.2)
  have hder := (hasFDerivAt_normalizedMap chart r g p).comp p.1.1 he
  have hlin := hder.fderiv
  rw [hsame, hE.fderiv] at hlin
  have h := congrArg (fun T : FreeCoordinates r →L[ℝ] Parameters r => T v) hlin.symm
  change ((fixedAct r g).comp (fderiv ℝ (squareIncidence chart r) p)) ((v, 0), 0) =
    ((v, 0), 0) at h
  rw [(hasFDerivAt_normalizedMap chart r g p).fderiv]
  exact h

private theorem restrict_center_derivative {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) (g : Fin 6 → ℝ)
    (p v : Parameters r) :
    ((fderiv ℝ (normalizedMap chart r g) p) v).2 = v.2 := by
  let pr := ContinuousLinearMap.snd ℝ (FreeCoordinates r × FrameSpace) Center
  have hd := pr.hasFDerivAt.comp p (hasFDerivAt_normalizedMap chart r g p)
  have he : (pr ∘ normalizedMap chart r g) = pr := by
    funext q
    rw [Function.comp_apply, normalizedMap_apply]
    rfl
  rw [he] at hd
  have hd' := hd.fderiv
  rw [pr.fderiv] at hd'
  have hh := congrArg (fun T : Parameters r →L[ℝ] Center => T v) hd'.symm
  have hj := (hasFDerivAt_normalizedMap chart r g p).fderiv
  change (((fixedAct r g).comp (fderiv ℝ (squareIncidence chart r) p)) v).2 = v.2 at hh
  rw [hj]
  exact hh

theorem det_product_triangle {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℝ A] [Module ℝ B] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
    (L : (A × B) →ₗ[ℝ] A × B) (L₁ : A →ₗ[ℝ] A) (L₂ : B →ₗ[ℝ] B)
    (h₁ : ∀ a, L (a, 0) = (L₁ a, 0)) (h₂ : ∀ b, (L (0, b)).2 = L₂ b) :
    LinearMap.det L = LinearMap.det L₁ * LinearMap.det L₂ := by
  classical
  let a := Module.Free.chooseBasis ℝ A
  let b := Module.Free.chooseBasis ℝ B
  rw [← LinearMap.det_toMatrix (a.prod b), ← LinearMap.det_toMatrix a,
    ← LinearMap.det_toMatrix b]
  let M := LinearMap.toMatrix (a.prod b) (a.prod b) L
  let V := fun i j => M (Sum.inl i) (Sum.inr j)
  have he : M = Matrix.fromBlocks (LinearMap.toMatrix a a L₁) V 0
      (LinearMap.toMatrix b b L₂) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp [M, LinearMap.toMatrix_apply, Basis.prod_apply, Basis.prod_repr_inl, h₁]
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        simp [M, LinearMap.toMatrix_apply, Basis.prod_apply, Basis.prod_repr_inr, h₁]
      | inr j =>
        simp [M, LinearMap.toMatrix_apply, Basis.prod_apply, Basis.prod_repr_inr, h₂]
  change M.det = _
  rw [he, Matrix.det_fromBlocks_zero₂₁]


def relative (chart : Chart) (base w : FrameSpace) : FrameSpace :=
  match chart with
  | .null => ![base 0 - w 0, base 1 - w 1,
      base 2 - w 2 - w 1 * (base 3 - w 3), base 3 - w 3]
  | .gauss => base - w

@[simp] theorem relative_self (chart : Chart) (w : FrameSpace) : relative chart w w = 0 := by
  cases chart <;> ext i <;> fin_cases i <;> simp [relative]

theorem relative_frame (chart : Chart) (base w : FrameSpace) (v : Center) :
    originalUpperAffineComp (originalUpperAffineInv (frame chart w v)) (frame chart base v) =
      body chart (relative chart base w) := by
  cases chart
  · rw [frame_null, frame_null]
    ext i
    fin_cases i <;> simp [relative, body, OrderMSlice.nullSubgroup, originalUpperAffineInv,
      originalUpperAffineComp] <;> ring
  · rw [frame_gauss, frame_gauss]
    ext i
    fin_cases i <;> simp [relative, body, GaussHTransverseJacobian.sourceCoordinates,
      originalUpperAffineInv, originalUpperAffineComp] <;> ring

def relativeD (chart : Chart) (base : FrameSpace) : FrameSpace →L[ℝ] FrameSpace :=
  match chart with
  | .null => ContinuousLinearMap.pi ![-ContinuousLinearMap.proj 0,
      -ContinuousLinearMap.proj 1,
      -ContinuousLinearMap.proj 2 + base 1 • ContinuousLinearMap.proj 3,
      -ContinuousLinearMap.proj 3]
  | .gauss => -(ContinuousLinearMap.id ℝ FrameSpace)

theorem relative_hasFDerivAt (chart : Chart) (w : FrameSpace) :
    HasFDerivAt (relative chart w) (relativeD chart w) w := by
  cases chart
  · apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [relative, relativeD] using (hasFDerivAt_apply (𝕜 := ℝ) 0 w).const_sub (w 0)
    · simpa [relative, relativeD] using (hasFDerivAt_apply (𝕜 := ℝ) 1 w).const_sub (w 1)
    · have hd := ((hasFDerivAt_apply (𝕜 := ℝ) 2 w).const_sub (w 2)).sub
        ((hasFDerivAt_apply (𝕜 := ℝ) 1 w).mul
          ((hasFDerivAt_apply (𝕜 := ℝ) 3 w).const_sub (w 3)))
      convert hd using 1
      ext u
      simp [relativeD, sub_eq_add_neg]
    · simpa [relative, relativeD] using (hasFDerivAt_apply (𝕜 := ℝ) 3 w).const_sub (w 3)
  · exact (hasFDerivAt_id w).const_sub w

theorem det_relativeD (chart : Chart) (w : FrameSpace) : (relativeD chart w).det = 1 := by
  let M := LinearMap.toMatrix' (relativeD chart w).toLinearMap
  change LinearMap.det (relativeD chart w).toLinearMap = 1
  rw [← LinearMap.det_toMatrix']
  change M.det = 1
  have hu : M.BlockTriangular id := by
    intro i j h
    cases chart <;> fin_cases i <;> fin_cases j <;>
      simp_all [M, LinearMap.toMatrix'_apply, relativeD]
  rw [Matrix.det_of_upperTriangular hu]
  have hd (i : Fin 4) : M i i = -1 := by
    cases chart <;> fin_cases i <;> simp [M, LinearMap.toMatrix'_apply, relativeD]
  simp only [hd, Fin.prod_univ_succ, Fin.prod_univ_zero]
  norm_num

/-- Extract the four ordinary monomial coefficients after the actual relative pullback. -/
def transverse {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k)
    (J : CoefficientSpace k) (q : FrameSpace) : FrameSpace :=
  (splitCoefficients r (originalUpperCoefficientPullback J (body chart q))).2

theorem smooth_transverse {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k)
    (J : CoefficientSpace k) : ContDiff ℝ ⊤ (transverse chart r J) := by
  exact ((splitCoefficients r).toContinuousLinearMap.contDiff.comp
    (smooth_pullback (fun _ => J) _ contDiff_const (smooth_body chart))).snd

private theorem restrict_normal_derivative {k : ℕ} (chart : Chart)
    (r : Fin 4 ↪ MonomialIndex k) (p : Parameters r) (v : FrameSpace) :
    ((fderiv ℝ (normalizedMap chart r (frame chart p.1.2 p.2)) p)
      ((0, v), 0)).1.2 =
      (fderiv ℝ (transverse chart r (zeroNormal r p.1.1)) 0) (relativeD chart p.1.2 v) := by
  let a := p.1.2
  let g := frame chart a p.2
  let E : FrameSpace → Parameters r := fun w => ((p.1.1, w), p.2)
  let i : FrameSpace →L[ℝ] Parameters r :=
    (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)
  let pr : Parameters r →L[ℝ] FrameSpace :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  have hE : HasFDerivAt E i a := by
    simpa [E, i, ContinuousLinearMap.comp_apply] using
      (i.hasFDerivAt (x := a)).add_const ((p.1.1, 0), p.2)
  have hd := pr.hasFDerivAt.comp a ((hasFDerivAt_normalizedMap chart r g p).comp a hE)
  change HasFDerivAt (fun w => pr (normalizedMap chart r g (E w)))
    (pr.comp (((fixedAct r g).comp (fderiv ℝ (squareIncidence chart r) p)).comp i)) a at hd
  have heq : (fun w => pr (normalizedMap chart r g (E w))) =
      fun w => transverse chart r (zeroNormal r p.1.1) (relative chart a w) := by
    funext w
    rw [normalizedMap_apply]
    change (splitCoefficients r (originalUpperCoefficientPullback
      (originalUpperCoefficientPullback (zeroNormal r p.1.1)
        (originalUpperAffineInv (frame chart w p.2))) g)).2 = _
    rw [originalUpperCoefficientPullback_comp, relative_frame]
    rfl
  rw [heq] at hd
  have hr : HasFDerivAt (fun w => transverse chart r (zeroNormal r p.1.1) (relative chart a w))
      ((fderiv ℝ (transverse chart r (zeroNormal r p.1.1)) 0).comp (relativeD chart a)) a := by
    have htrans := ((smooth_transverse chart r (zeroNormal r p.1.1)).differentiable
      (by simp) 0).hasFDerivAt
    have htrans' : HasFDerivAt (transverse chart r (zeroNormal r p.1.1))
        (fderiv ℝ (transverse chart r (zeroNormal r p.1.1)) 0) (relative chart a a) := by
      rw [relative_self]
      exact htrans
    exact htrans'.comp a (relative_hasFDerivAt chart a)
  have h := congrArg (fun L : FrameSpace →L[ℝ] FrameSpace => L v)
    (hd.fderiv.symm.trans hr.fderiv)
  rw [(hasFDerivAt_normalizedMap chart r g p).fderiv]
  exact h

theorem incidence_det_eq_transverse_det {k : ℕ} (chart : Chart)
    (r : Fin 4 ↪ MonomialIndex k) (p : Parameters r) :
    (fderiv ℝ (squareIncidence chart r) p).det =
      (fderiv ℝ (transverse chart r (zeroNormal r p.1.1)) 0).det := by
  let g := frame chart p.1.2 p.2
  let L := fderiv ℝ (normalizedMap chart r g) p
  let M : (FreeCoordinates r × FrameSpace) →L[ℝ] FreeCoordinates r × FrameSpace :=
    (ContinuousLinearMap.fst ℝ _ _).comp (L.comp (ContinuousLinearMap.inl ℝ _ _))
  let N := fderiv ℝ (transverse chart r (zeroNormal r p.1.1)) 0
  have hL (v : FreeCoordinates r × FrameSpace) : L (v, 0) = (M v, 0) :=
    Prod.ext rfl (restrict_center_derivative chart r g p (v, 0))
  have hM (v : FreeCoordinates r) : M (v, 0) = (v, 0) :=
    congrArg Prod.fst (restrict_free_derivative chart r p v)
  have hN (v : FrameSpace) : (M (0, v)).2 = (N.comp (relativeD chart p.1.2)) v :=
    restrict_normal_derivative chart r p v
  have hA := det_product_triangle L.toLinearMap M.toLinearMap
    (LinearMap.id : Center →ₗ[ℝ] Center) hL
    (fun v => restrict_center_derivative chart r g p (0, v))
  have hB := det_product_triangle M.toLinearMap
    (LinearMap.id : FreeCoordinates r →ₗ[ℝ] FreeCoordinates r)
    (N.comp (relativeD chart p.1.2)).toLinearMap hM hN
  have h := (hasFDerivAt_normalizedMap chart r g p).fderiv
  change LinearMap.det L.toLinearMap = _ at hA
  have hlo : L.det = (fderiv ℝ (squareIncidence chart r) p).det := by
    change (fderiv ℝ (normalizedMap chart r g) p).det = _
    rw [h]
    change LinearMap.det ((fixedAct r g).toLinearMap ∘ₗ
      (fderiv ℝ (squareIncidence chart r) p).toLinearMap) = _
    rw [LinearMap.det_comp]
    exact (congrArg (fun x : ℝ => x * _) (fixedAct_det r g)).trans (one_mul _)
  rw [← hlo]
  change LinearMap.det L.toLinearMap = LinearMap.det N.toLinearMap
  rw [hA, hB, LinearMap.det_id, LinearMap.det_id, one_mul, mul_one]
  change LinearMap.det (N.toLinearMap ∘ₗ (relativeD chart p.1.2).toLinearMap) =
    LinearMap.det N.toLinearMap
  rw [LinearMap.det_comp]
  change N.det * (relativeD chart p.1.2).det = N.det
  rw [det_relativeD, mul_one]

end PaperI.OrderMIncidence
