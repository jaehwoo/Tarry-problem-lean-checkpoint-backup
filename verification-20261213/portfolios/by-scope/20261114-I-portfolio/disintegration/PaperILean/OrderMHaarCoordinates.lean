import PaperILean.OrderMIncidenceDensity
import PaperILean.OriginalFrameHaarFiberLiteral
import PaperILean.PhysicalH0Conditional

/-! Literal Haar and ordinary endpoint coordinates for the order-m incidence. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace PaperI.OrderMIncidence

open OrderMSlice NormalFibers OriginalHaarWindowMeasures

abbrev Upper := Fin 6 → ℝ

/-- Joint null parameters use precisely the body coordinates of H0 and `(η,f)`. -/
def nullCoordinates (p : FrameSpace × Center) : FrameSpace × Center :=
  let w := p.1
  let v := p.2
  (![w 0 + w 1 * v 0 + w 2 * v 1, w 1, w 2, w 3], ![v 0 + w 3 * v 1, v 1])

def nullCoordinatesInv (p : FrameSpace × Center) : FrameSpace × Center :=
  let w := p.1
  let v := p.2
  let η := v 0 - w 3 * v 1
  (![w 0 - w 1 * η - w 2 * v 1, w 1, w 2, w 3], ![η, v 1])

theorem nullCoordinates_leftInverse : Function.LeftInverse nullCoordinatesInv nullCoordinates := by
  intro p
  apply Prod.ext <;> ext i <;> fin_cases i
  all_goals simp [nullCoordinates, nullCoordinatesInv]
  ring

theorem nullCoordinates_rightInverse : Function.RightInverse nullCoordinatesInv nullCoordinates := by
  intro p
  apply Prod.ext <;> ext i <;> fin_cases i
  all_goals simp [nullCoordinates, nullCoordinatesInv]
  ring

theorem smooth_nullCoordinates : ContDiff ℝ ⊤ nullCoordinates := by
  apply ContDiff.prodMk
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [nullCoordinates] <;> fun_prop
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [nullCoordinates] <;> fun_prop

theorem smooth_nullCoordinatesInv : ContDiff ℝ ⊤ nullCoordinatesInv := by
  apply ContDiff.prodMk
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [nullCoordinatesInv] <;> fun_prop
  · rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [nullCoordinatesInv] <;> fun_prop

def nullCoordinateEquiv : (FrameSpace × Center) ≃ᵐ FrameSpace × Center where
  toFun := nullCoordinates
  invFun := nullCoordinatesInv
  left_inv := nullCoordinates_leftInverse
  right_inv := nullCoordinates_rightInverse
  measurable_toFun := smooth_nullCoordinates.continuous.measurable
  measurable_invFun := smooth_nullCoordinatesInv.continuous.measurable

private def flattenCoordinates : (FrameSpace × Center) ≃L[ℝ] (Fin 6 → ℝ) :=
  ((ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin 4) (Fin 2)
     (fun _ => ℝ)).symm.trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) finSumFinEquiv)).trans
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 6 => ℝ) (Equiv.swap 3 4))

theorem flattenCoordinates_apply (p : FrameSpace × Center) :
    flattenCoordinates p = ![p.1 0, p.1 1, p.1 2, p.2 0, p.1 3, p.2 1] := by
  ext i
  fin_cases i <;> rfl

private def nullCoordinatesD (p : FrameSpace × Center) :
    (FrameSpace × Center) →L[ℝ] FrameSpace × Center :=
  let w := p.1
  let v := p.2
  let x (i : Fin 4) := (ContinuousLinearMap.proj i : FrameSpace →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ FrameSpace Center)
  let y (i : Fin 2) := (ContinuousLinearMap.proj i : Center →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ FrameSpace Center)
  (ContinuousLinearMap.pi ![x 0 + w 1 • y 0 + v 0 • x 1 + w 2 • y 1 + v 1 • x 2,
    x 1, x 2, x 3]).prod (ContinuousLinearMap.pi ![y 0 + w 3 • y 1 + v 1 • x 3, y 1])

private theorem nullCoordinates_hasFDerivAt (p : FrameSpace × Center) :
    HasFDerivAt nullCoordinates (nullCoordinatesD p) p := by
  let x (i : Fin 4) := (ContinuousLinearMap.proj i : FrameSpace →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ FrameSpace Center)
  let y (i : Fin 2) := (ContinuousLinearMap.proj i : Center →L[ℝ] ℝ).comp
    (ContinuousLinearMap.snd ℝ FrameSpace Center)
  apply HasFDerivAt.prodMk
  · apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · have h := ((x 0).hasFDerivAt.add
        ((x 1).hasFDerivAt.mul ((y 0).hasFDerivAt (x := p)))).add
        ((x 2).hasFDerivAt.mul ((y 1).hasFDerivAt (x := p)))
      simpa [nullCoordinates, nullCoordinatesD, x, y, add_assoc] using h
    · simpa [nullCoordinates, nullCoordinatesD, x] using (x 1).hasFDerivAt (x := p)
    · simpa [nullCoordinates, nullCoordinatesD, x] using (x 2).hasFDerivAt (x := p)
    · simpa [nullCoordinates, nullCoordinatesD, x] using (x 3).hasFDerivAt (x := p)
  · apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · have h := (y 0).hasFDerivAt.add ((x 3).hasFDerivAt.mul ((y 1).hasFDerivAt (x := p)))
      simpa [nullCoordinates, nullCoordinatesD, x, y, add_assoc] using h
    · simpa [nullCoordinates, nullCoordinatesD, y] using (y 1).hasFDerivAt (x := p)

private theorem det_nullCoordinatesD (p : FrameSpace × Center) : (nullCoordinatesD p).det = 1 := by
  let E := flattenCoordinates.toLinearEquiv
  let A : Upper →ₗ[ℝ] Upper := (E : (FrameSpace × Center) →ₗ[ℝ] Upper) ∘ₗ
    ((nullCoordinatesD p).toLinearMap ∘ₗ E.symm.toLinearMap)
  have hA : LinearMap.det A = (nullCoordinatesD p).det :=
    LinearMap.det_conj (nullCoordinatesD p).toLinearMap E
  let M : Matrix (Fin 6) (Fin 6) ℝ := ![![1, p.2 0, p.2 1, p.1 1, 0, p.1 2],
    ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, p.2 1, p.1 3],
    ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]
  have hmatrix : A = Matrix.toLin' M := by
    apply LinearMap.ext
    intro u
    funext i
    let q := flattenCoordinates.symm u
    have he : u = ![q.1 0, q.1 1, q.1 2, q.2 0, q.1 3, q.2 1] :=
      (flattenCoordinates.apply_symm_apply u).symm.trans (flattenCoordinates_apply q)
    change flattenCoordinates (nullCoordinatesD p q) i = _
    rw [flattenCoordinates_apply]
    rw [he]
    fin_cases i <;> simp [nullCoordinatesD, Matrix.toLin'_apply, M, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring
  have hM : M.det = 1 := by
    have hu : M.BlockTriangular id := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [M]
    have hd (i : Fin 6) : M i i = 1 := by fin_cases i <;> rfl
    rw [Matrix.det_of_upperTriangular hu]
    simp [hd]
  rw [← hA, hmatrix, LinearMap.det_toLin', hM]

theorem nullCoordinates_preserves_volume : MeasurePreserving nullCoordinates := by
  letI : (volume : Measure (FrameSpace × Center)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h := map_withDensity_abs_det_fderiv_eq_addHaar volume (s := Set.univ)
    MeasurableSet.univ (fun p _ => (nullCoordinates_hasFDerivAt p).hasFDerivWithinAt)
    nullCoordinates_leftInverse.injective.injOn smooth_nullCoordinates.continuous.measurable
  have hr := nullCoordinates_rightInverse.surjective.range_eq
  simp only [det_nullCoordinatesD, abs_one, ENNReal.ofReal_one, Measure.restrict_univ,
    withDensity_one, Set.image_univ, hr] at h
  have ho : (fun _ : FrameSpace × Center => (1 : ℝ≥0∞)) =
      (1 : FrameSpace × Center → ℝ≥0∞) := rfl
  rw [ho, withDensity_one] at h
  exact ⟨smooth_nullCoordinates.continuous.measurable, h⟩

theorem frame_nullCoordinates (w : FrameSpace) (v : Center) :
    frame .null (nullCoordinates (w, v)).1 (nullCoordinates (w, v)).2 =
      originalUpperAffineComp (body .null w) (seed .null v) := by
  rw [frame_null]
  ext i
  fin_cases i <;> simp [nullCoordinates, body, OrderMSlice.nullSubgroup, seed, originalUpperAffineComp]

def haarIncidence {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k)
    (p : Parameters r) : PhysicalCoordinates k :=
  match chart with
  | .null =>
    let q := nullCoordinates (p.1.2, p.2)
    incidenceMap .null r ((p.1.1, q.1), q.2)
  | .gauss => incidenceMap .gauss r p

/-- The actual endpoint frame for the joint null Haar or fixed Gauss coset variables. -/
def haarFrame (chart : Chart) (w : FrameSpace) (v : Center) : Upper :=
  match chart with
  | .null => originalUpperAffineComp (body .null w) (seed .null v)
  | .gauss => frame .gauss w v

theorem haarIncidence_coefficients {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k)
    (p : Parameters r) :
    (haarIncidence chart r p).1 = originalUpperCoefficientPullback (zeroNormal r p.1.1)
      (originalUpperAffineInv (haarFrame chart p.1.2 p.2)) := by
  cases chart
  · exact congrArg (fun g => originalUpperCoefficientPullback (zeroNormal r p.1.1)
      (originalUpperAffineInv g)) (frame_nullCoordinates p.1.2 p.2)
  · rfl


def haarChange {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k)
    (p : Parameters r) : Parameters r :=
  match chart with
  | .null =>
    let q := nullCoordinates (p.1.2, p.2)
    ((p.1.1, q.1), q.2)
  | .gauss => p

theorem haarChange_free {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) (p : Parameters r) :
    (haarChange chart r p).1.1 = p.1.1 := by cases chart <;> rfl

theorem haarIncidence_eq_comp {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) :
    haarIncidence chart r = incidenceMap chart r ∘ haarChange chart r := by cases chart <;> rfl

private def parameterAssoc {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    Parameters r ≃L[ℝ] FreeCoordinates r × (FrameSpace × Center) :=
  (LinearEquiv.prodAssoc ℝ _ _ _).toContinuousLinearEquiv

private theorem haarChange_null_eq {k : ℕ} (r : Fin 4 ↪ MonomialIndex k) :
    haarChange .null r = (parameterAssoc r).symm ∘
      Prod.map id nullCoordinates ∘ parameterAssoc r := by
  funext p
  rfl

theorem smooth_haarChange {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) :
    ContDiff ℝ ⊤ (haarChange chart r) := by
  cases chart
  · rw [haarChange_null_eq]
    exact (parameterAssoc r).symm.contDiff.comp
      ((contDiff_id.prodMap smooth_nullCoordinates).comp (parameterAssoc r).contDiff)
  · exact contDiff_id

theorem haarChange_det {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) (p : Parameters r) :
    (fderiv ℝ (haarChange chart r) p).det = 1 := by
  cases chart
  · let e := parameterAssoc r
    let d := (ContinuousLinearMap.id ℝ (FreeCoordinates r)).prodMap
      (nullCoordinatesD (p.1.2, p.2))
    have hd : HasFDerivAt (Prod.map id nullCoordinates) d (e p) :=
      (hasFDerivAt_id _).prodMap (e p) (nullCoordinates_hasFDerivAt (p.1.2, p.2))
    have h := e.symm.toContinuousLinearMap.hasFDerivAt.comp p
      (hd.comp p e.toContinuousLinearMap.hasFDerivAt)
    change HasFDerivAt (e.symm ∘ Prod.map id nullCoordinates ∘ e) _ p at h
    rw [haarChange_null_eq]
    rw [show (parameterAssoc r) = e by rfl, h.fderiv]
    change LinearMap.det
      (e.symm.toLinearEquiv.toLinearMap ∘ₗ (d.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap)) = 1
    have hdet := LinearMap.det_conj d.toLinearMap e.symm.toLinearEquiv
    change LinearMap.det
      (e.symm.toLinearEquiv.toLinearMap ∘ₗ (d.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap)) =
      LinearMap.det d.toLinearMap at hdet
    rw [hdet]
    change LinearMap.det ((LinearMap.id : FreeCoordinates r →ₗ[ℝ] FreeCoordinates r).prodMap
      (nullCoordinatesD (p.1.2, p.2)).toLinearMap) = (1 : ℝ)
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    exact det_nullCoordinatesD _
  · change (fderiv ℝ id p).det = 1
    rw [fderiv_id]
    exact LinearMap.det_id

def squareHaarIncidence {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) :
    Parameters r → Parameters r :=
  splitPhysical r ∘ haarIncidence chart r

theorem smooth_squareHaarIncidence {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k) :
    ContDiff ℝ ⊤ (squareHaarIncidence chart r) := by
  change ContDiff ℝ ⊤ (splitPhysical r ∘ haarIncidence chart r)
  rw [haarIncidence_eq_comp]
  exact (smooth_squareIncidence chart r).comp (smooth_haarChange chart r)

theorem squareHaarIncidence_det {k : ℕ} (chart : Chart) (r : Fin 4 ↪ MonomialIndex k)
    (p : Parameters r) :
    (fderiv ℝ (squareHaarIncidence chart r) p).det =
      (fderiv ℝ (squareIncidence chart r) (haarChange chart r p)).det := by
  have h := (((smooth_squareIncidence chart r).differentiable (by simp)
    (haarChange chart r p)).hasFDerivAt).comp p
      (((smooth_haarChange chart r).differentiable (by simp) p).hasFDerivAt)
  change HasFDerivAt (splitPhysical r ∘ incidenceMap chart r ∘ haarChange chart r) _ p at h
  rw [← haarIncidence_eq_comp] at h
  rw [squareHaarIncidence, h.fderiv]
  change LinearMap.det ((fderiv ℝ (squareIncidence chart r) (haarChange chart r p)).toLinearMap ∘ₗ
    (fderiv ℝ (haarChange chart r) p).toLinearMap) = _
  rw [LinearMap.det_comp]
  change (fderiv ℝ (squareIncidence chart r) (haarChange chart r p)).det *
    (fderiv ℝ (haarChange chart r) p).det = _
  rw [haarChange_det, mul_one]

end PaperI.OrderMIncidence
