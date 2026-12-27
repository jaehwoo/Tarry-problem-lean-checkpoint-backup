import SXVRateNodes
import PaperILean.GeneralAffineCharacter

/-! II1339–1360. Since the P4 output x-weight equals the input
x-weight, its determinant ignores the entire first coordinate polynomial.
Dilation by (λ,1,1) proves the claim even for separate shears and
translations that grow with the length of the curve. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

def shrinkX (g : Gp) (a : ℝ) : Gp :=
  ![a*g 0,a*g 1,a*g 2,g 3,g 4,g 5]

private theorem continuous_shrinkX (g : Gp) : Continuous (shrinkX g) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [shrinkX] <;> fun_prop

private theorem contractX {n : ℕ} (F : (Fin n → Gp) → ℝ) (hc : Continuous F)
    (h : Fin n → Gp) (he : ∀ a : ℝ, a ≠ 0 → F (fun t => shrinkX (h t) a) = F h) :
    F (fun t => shrinkX (h t) 0) = F h := by
  have hg : Continuous (fun a : ℝ => fun t => shrinkX (h t) a) :=
    continuous_pi fun t => continuous_shrinkX (h t)
  have hd : IsClosed {a | F (fun t => shrinkX (h t) a) = F h} :=
    isClosed_eq (hc.comp hg) continuous_const
  have sub : ({(0:ℝ)}ᶜ : Set ℝ) ⊆ {a | F (fun t => shrinkX (h t) a) = F h} := fun a ha => he a ha
  exact closure_minimal sub hd ((dense_compl_singleton (0:ℝ)) 0)

attribute [local irreducible] minorMatrix literalRows inputEquiv inputIndex

theorem contract_P4 (h : Fin Cert.P4.m → Gp) :
    (minorMatrix .P4 (fun t => shrinkX (h t) 0)).det = (minorMatrix .P4 h).det := by
  refine contractX (n:=sampleCount .P4) (fun g => (minorMatrix .P4 g).det)
    (continuous_minorDet .P4) h ?_
  intro a ha
  have he (g : Gp) : shrinkX g a = diagonalState ![a,1,1] g := by
    simp [diagonalState,shrinkX]
  have hm : Cert.P4.factor a 1 1 = 1 := by
    simp [Cert.factor,Cert.rx,Cert.ry,Cert.rz,ha]
  simp only [he,character .P4 ha one_ne_zero one_ne_zero h,hm,one_mul]

theorem compatible_det {c : Cert} {p q : Fin c.m → Gp} (h : Compatible c p q) :
    (minorMatrix c p).det = (minorMatrix c q).det := by
  rcases h with rfl | ⟨rfl,h⟩
  · rfl
  have he : (fun t => shrinkX (p t) 0) = fun t => shrinkX (q t) 0 := by
    funext i
    obtain ⟨h3,h4,h5⟩ := h i
    simp [shrinkX,h3,h4,h5]
  rw [← contract_P4 p,he,contract_P4 q]

#print axioms contract_P4
#print axioms compatible_det
#print axioms contractX
#print axioms continuous_shrinkX
end PaperII.SVChart
end

/-! I1454–1460. The affine coefficient operator for a common left
change of the tuple acts on the input. Its absolute determinant is
one, so each selected square minor retains its own determinant magnitude.
The right comparisons are performed after this step. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
namespace PaperII.SVChart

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
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hA : 0 ≤ A) (he : 378*A + K ≤ (e:ℝ))
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) (l : Gp) {p : Fin r.cert.m → Gp}
    (hp : ∃ q, Normal r K P A H V W q ∧ Compatible r.cert p q) :
    Minor 6 (r.gain H V W / Q^e) (shiftedTuple r.cert l p) :=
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
end PaperII.SVChart
end

/-! I1454–1460 and II1339–1360. A single left change of input and
different right changes of output produce the coefficient-volume input
on the original RQ event with its actual number of additional samples. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet PaperII.SexticD
namespace PaperII.SVChart

theorem left_to_sheets (a : ℕ) :
    ∃ n : ℕ, ∀ {K f b e : ℕ} {A t β P Q H : ℝ} {U : Set (CoefficientSpace 6)},
      Stable K → 2 ≤ P → P ≤ Q → 0 ≤ A → 378*A + K ≤ (e:ℝ) → 0 < H →
      (n:ℝ) ≤ β → LeftCover K f b e a A P Q H U → LongSheet f b e t β P Q H U := by
  obtain ⟨n,hn⟩ := gram_at_identity a
  refine ⟨n,?_⟩
  rintro K f b e A t β P Q H U st hP hQ hA he hH hβ ⟨k,m,d,tag,hm,hu,hr,hw,hcov⟩
  have hq : 0 < Q := by linarith
  have hv (i) : 0 < (d i).V := zero_lt_one.trans_le ((d i).row.band_one (hr i))
  have hw' (i) : 0 < (d i).W := zero_lt_one.trans_le (le_max_left _ _)
  let s : Fin k → DSheet := fun i =>
    ⟨(d i).row,(d i).u,(d i).w,(d i).row.gain H (d i).V (d i).W / Q^e,
      div_pos (gain_pos _ hH (hv i) (hw' i)) (by positivity),(d i).q⟩
  refine ⟨k,s,?_,fun i _ => hr i,fun i _ => hw i,?_,sheet_multiplicity s tag hm hu⟩
  · intro Z hZ
    obtain ⟨i,l,h,p,hwin,h0,hfit,hp,hsize,hmove⟩ := hcov Z hZ
    refine ⟨i,h,hwin,?_,hfit,?_⟩
    · rw [h0,norm_zero]
      exact Real.rpow_nonneg (by linarith) _
    have hmin := shifted_minor st _ hP hQ hA he hH (hv i) (hw' i) l hp
    change OriginalNets.Alternative 6 P _ β h
    exact Or.inr ⟨_,hmin,hn P β hP hβ h _ h0 hsize hmove⟩
  · intro i _
    change (d i).row.gain H (d i).V (d i).W ≤ Q^e *
      ((d i).row.gain H (d i).V (d i).W / Q^e)
    rw [mul_div_cancel₀ _ (by positivity : Q^e ≠ 0)]

theorem left_cover_of_frames {K f b e a : ℕ} {A P Q H : ℝ} {U : Set (CoefficientSpace 6)}
    (hc : FrameCover K f b e a A P Q H U) : LeftCover K f b e a A P Q H U := by
  obtain ⟨n,m,d,tag,hm,hu,hr,hw,hcov⟩ := hc
  refine ⟨n,m,d,tag,hm,hu,hr,hw,?_⟩
  intro Z hZ
  obtain ⟨i,h,p,hwin,h0,hfit,hp,hsize,hmove⟩ := hcov Z hZ
  refine ⟨i,0,h,p,hwin,h0,hfit,⟨p,hp,Or.inl rfl⟩,?_⟩
  rw [shiftedTuple_zero]
  exact ⟨hsize,hmove⟩

#print axioms left_to_sheets
#print axioms left_cover_of_frames
end PaperII.SVChart
end
