import DTerminalMinor
import PaperILean.GeneralAffineCharacter

/-! I1454–1460. The affine coefficient operator for a common left
change of the tuple acts on the input. Its absolute determinant is
one, so each selected square minor retains its own determinant magnitude.
The right comparisons are performed after this step. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
namespace PaperII.DChart

theorem common_left_map {k m : ℕ} (l : Gp) (p : Fin m → Gp)
    (rows : MonomialIndex k → Fin m × MonomialIndex k) :
    sampleMinor k m (fun i => originalUpperAffineComp l (p i)) rows =
      (sampleMinor k m p rows).comp
        (affineCoefficientMap k ![l 2,l 4,l 5] (originalUpperLinearMatrix l)) := by
  apply LinearMap.ext
  intro F
  funext i
  change originalUpperCoefficientPullback F
    (originalUpperAffineComp l (p (rows i).1)) (rows i).2 =
      originalUpperCoefficientPullback (originalUpperCoefficientPullback F l)
        (p (rows i).1) (rows i).2
  rw [originalUpperCoefficientPullback_comp]

theorem common_left_abs_det {k m : ℕ} (l : Gp) (p : Fin m → Gp)
    (rows : MonomialIndex k → Fin m × MonomialIndex k) :
    |LinearMap.det (sampleMinor k m (fun i => originalUpperAffineComp l (p i)) rows)| =
      |LinearMap.det (sampleMinor k m p rows)| := by
  have hu : (originalUpperLinearMatrix l).det = 1 := by
    simp [originalUpperLinearMatrix,Matrix.det_fin_three]
  rw [common_left_map,LinearMap.det_comp,abs_mul,affineCoefficientMap_abs_det,hu,abs_one,
    one_pow,mul_one]

theorem common_left_minor {k r : ℕ} (l : Gp) {p : Tuple r} {Δ : ℝ}
    (hp : Minor k Δ p) :
    Minor k Δ (r:=r) (fun i => originalUpperAffineComp l (p i)) := by
  obtain ⟨rows,hrows⟩ := hp
  refine ⟨rows,?_⟩
  rw [common_left_abs_det]
  exact hrows

theorem shifted_minor {K e : ℕ} (st : Stable K) (r : Row) {P Q A H V W : ℝ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hA : 0 ≤ A) (he : 106*A + K ≤ (e:ℝ))
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) (l : Gp) {p : Fin r.cert.m → Gp}
    (hp : ∃ q, Normal r K P A H V W q ∧ Compatible r.cert p q) :
    Minor 4 (r.gain H V W / Q^e) (shiftedTuple r.cert l p) :=
by
  obtain ⟨q,hq,hcomp⟩ := hp
  apply common_left_minor (p := asTuple r.cert p) l
  apply minor_of_det
  rw [compatible_det hcomp]
  refine le_trans ?_ (normal_det st r hP hA hH hV hW hq)
  apply div_le_div_of_nonneg_left (gain_pos r hH hV hW).le
    (Real.rpow_pos_of_pos (by linarith) _)
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ P) he).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by linarith) hQ _

/-- A unit shear on the left can force a right correction of size
at least |d|, in both directions. -/
theorem left_shear_obstruction {R : ℝ} (p : Gp) (hR : R < |p 3|) :
    ¬ RightMove R (originalUpperAffineComp ![1,0,0,0,0,0] p) p := by
  rintro (⟨u,he,hu⟩ | ⟨u,he,hu⟩)
  · have h1 := congrFun he 1
    have h3 := congrFun he 3
    simp [originalUpperAffineComp] at h1 h3
    have hz : u 3 = 0 := by linarith
    rw [hz,mul_zero] at h1
    have hb : u 1 = p 3 := by linarith
    have h : |u 1| ≤ R := (norm_le_pi_norm u 1).trans hu
    rw [hb] at h
    exact (not_le_of_gt hR) h
  · have h1 := congrFun he 1
    have h3 := congrFun he 3
    simp [originalUpperAffineComp] at h1 h3
    have hz : u 3 = 0 := by linarith
    rw [hz,mul_zero] at h1
    have hb : u 1 = -p 3 := by linarith
    have h : |u 1| ≤ R := (norm_le_pi_norm u 1).trans hu
    rw [hb,abs_neg] at h
    exact (not_le_of_gt hR) h

#print axioms common_left_map
#print axioms common_left_abs_det
#print axioms common_left_minor
#print axioms shifted_minor
#print axioms left_shear_obstruction
end PaperII.DChart
