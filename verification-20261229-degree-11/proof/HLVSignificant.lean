import CurveSlot
import PaperILean.IndexCombinatorics
import PaperILean.AugmentedOrbit
import PaperILean.DirectionalPolynomialDerivatives
import PaperILean.SampleMinorVolume
import PaperILean.TensorFrameBounds
import HLVSlotVelocity
import HLVAllJets
import HLVMotion
import HLVSection

section
/-! I1510–1514. For the field (z+e)(b∂x+∂y), division by z+e
uses the next higher z exponent at each step. All coefficients read
from the orbit are nonconstant, even to recover a constant of the
full directional derivative. The physical z column gives the same
translation direction on the physical block. -/
noncomputable section
open PaperI Matrix
namespace PaperII.LVChart

theorem stopped_factor (b e : ℝ) (F : MvPolynomial (Fin 3) ℝ) :
    affineFieldPolynomialMap (upperAffineFieldTranslation ![0,b,b*e,1,e,0])
      (upperAffineFieldLinear ![0,b,b*e,1,e,0]) F =
    (MvPolynomial.X 2 + MvPolynomial.C e) * directionalPolynomialPartial ![b,1,0] F := by
  simp [affineFieldPolynomialMap_apply,affineCoordinate,upperAffineFieldTranslation,
    upperAffineFieldLinear,directionalPolynomialPartial,Fin.sum_univ_succ,MvPolynomial.smul_eq_C_mul]
  ring

private theorem shifted_nonzero (m : Fin 3 →₀ ℕ) :
    Finsupp.single 2 1 + m ≠ 0 := by
  intro h
  have h2 := congrArg (fun a : Fin 3 →₀ ℕ => a 2) h
  simp at h2

theorem stopped_division {Q : MvPolynomial (Fin 3) ℝ} {e N : ℝ}
    (hQ : Q.totalDegree ≤ 10) (hn : 0 ≤ N)
    (hf : ∀ m : Fin 3 →₀ ℕ, m ≠ 0 →
      |MvPolynomial.coeff m ((MvPolynomial.X 2 + MvPolynomial.C e)*Q)| ≤ N)
    (m : Fin 3 →₀ ℕ) :
    |MvPolynomial.coeff m Q| ≤ (1+|e|)^11*N := by
  have rec_bound (n : ℕ) (l : Fin 3 →₀ ℕ) (hl : 11 ≤ l 2 + n) :
      |MvPolynomial.coeff l Q| ≤ (1+|e|)^n*N := by
    induction n generalizing l with
    | zero =>
      have hz : MvPolynomial.coeff l Q = 0 := by
        apply MvPolynomial.not_mem_support_iff.mp
        intro hm
        have := (exponent_le_sum l 2).trans ((MvPolynomial.le_totalDegree hm).trans hQ)
        omega
      rw [hz,abs_zero,pow_zero,one_mul]
      exact hn
    | succ n ih =>
      let p : Fin 3 →₀ ℕ := Finsupp.single 2 1 + l
      have hp : 11 ≤ p 2 + n := by
        have eq : p 2 = 1 + l 2 := by simp [p]
        omega
      have h := hf _ (shifted_nonzero l)
      rw [add_mul,MvPolynomial.coeff_add,MvPolynomial.coeff_X_mul,
        MvPolynomial.coeff_C_mul] at h
      have hu : 1 ≤ (1+|e|)^n := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
      calc
        _ = |MvPolynomial.coeff l Q + e*MvPolynomial.coeff p Q -
              e*MvPolynomial.coeff p Q| := by rw [add_sub_cancel_right]
        _ ≤ |MvPolynomial.coeff l Q + e*MvPolynomial.coeff p Q| +
              |e*MvPolynomial.coeff p Q| := abs_sub _ _
        _ ≤ (1+|e|)^n*N + |e| *((1+|e|)^n*N) := by
          rw [abs_mul]
          exact add_le_add (h.trans (le_mul_of_one_le_left hn hu))
            (mul_le_mul_of_nonneg_left (ih p hp) (abs_nonneg _))
        _ = _ := by rw [pow_succ]; ring
  exact rec_bound 11 m (by omega)

private theorem stopped_coeff (S : AugmentedState 11) (m : Fin 3 →₀ ℕ) :
    |MvPolynomial.coeff m (coefficientPolynomial S.1)| ≤ augmentedStateNorm S := by
  by_cases hz : MvPolynomial.coeff m (coefficientPolynomial S.1) = 0
  · rw [hz,abs_zero]
    exact augmentedStateNorm_nonneg _
  have hm := MvPolynomial.mem_support_iff.mpr hz
  have hs : m ∈ nonconstantExponentSet 11 :=
    (show (↑(coefficientPolynomial S.1).support ⊆ nonconstantExponentSet 11) from
      (coefficientPolynomialEquiv 11 S.1).property) hm
  let α := (monomialIndexEquiv 11).symm ⟨m,hs⟩
  have he : monomialExponent α = m :=
    congrArg Subtype.val ((monomialIndexEquiv 11).apply_symm_apply ⟨m,hs⟩)
  rw [← he,coefficientPolynomial_coeff]
  exact SampleMinorVolume.abs_le_coordinateL2Norm (augmentedStateCoordinates 11 S) (.inl α)

theorem stopped_phase (S : AugmentedState 11) (b e : ℝ) (α : MonomialIndex 11) :
    |directionalCoefficientMap 11 ![b,1,0] S.1 α| ≤
    (1+|e|)^11 * augmentedStateNorm (augmentedOrbitDifferential 11 S ![0,b,b*e,1,e,0]) := by
  rw [← coefficientPolynomial_coeff (directionalCoefficientMap 11 ![b,1,0] S.1) α,polynomial_directionalCoefficientMap,
    MvPolynomial.coeff_sub,MvPolynomial.coeff_C,if_neg (Ne.symm (monomialExponent_ne_zero α)),
    sub_zero]
  refine stopped_division ?_ (augmentedStateNorm_nonneg _) ?_ _
  · exact (totalDegree_directionalPolynomialPartial_le _ _).trans
      (Nat.sub_le_sub_right (coefficientPolynomial_totalDegree S.1) 1)
  · intro m hm
    let V : Fin 6 → ℝ := ![0,b,b*e,1,e,0]
    have hb := stopped_coeff (augmentedOrbitDifferential 11 S V) m
    change |MvPolynomial.coeff m (coefficientPolynomial
      (affineFieldCoefficientMap 11 (upperAffineFieldTranslation V) (upperAffineFieldLinear V) S.1))|
        ≤ _ at hb
    rw [coeff_affineFieldCoefficientMap _ _ _ _ hm,stopped_factor] at hb
    exact hb

theorem stopped_physical (S : AugmentedState 11) (b e : ℝ) (i : Fin 3) :
    (S.2.2 *ᵥ ![b,1,0]) i =
      (augmentedOrbitDifferential 11 S ![0,b,b*e,1,e,0]).2.2 i 2 := by
  change (S.2.2 *ᵥ ![b,1,0]) i =
    (S.2.2 * upperAffineFieldLinear ![0,b,b*e,1,e,0]) i 2
  simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,upperAffineFieldLinear]

theorem stopped_translation_le (S : AugmentedState 11) (b e : ℝ) :
    augmentedStateNorm
      (augmentedOrbitDifferential 11 S (upperAffineTranslationCoordinates ![b,1,0])) ≤
    20*(1+|e|)^11*augmentedStateNorm (augmentedOrbitDifferential 11 S ![0,b,b*e,1,e,0]) := by
  let T := augmentedOrbitDifferential 11 S ![0,b,b*e,1,e,0]
  let R := (1+|e|)^11*augmentedStateNorm T
  have hn := augmentedStateNorm_nonneg T
  have hr : augmentedStateNorm T ≤ R :=
    le_mul_of_one_le_left hn (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  have hc : Real.sqrt (Fintype.card (AugmentedCoordinateIndex 11) : ℝ) ≤ 20 := by
    have eq : Fintype.card (AugmentedCoordinateIndex 11) = 375 := by
      unfold AugmentedCoordinateIndex
      rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,
        Fintype.card_fin,card_monomialIndex]
      rfl
    rw [eq,Real.sqrt_le_iff]
    norm_num
  rw [mul_assoc,augmentedOrbit_translation]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (hn.trans hr))
  apply coordinateL2Norm_le_of_component_bound _ R (hn.trans hr)
  intro i
  rcases i with α | (j | ij)
  · exact stopped_phase S b e α
  · change |(S.2.2 *ᵥ ![b,1,0]) j| ≤ R
    rw [stopped_physical S b e j]
    exact (SampleMinorVolume.abs_le_coordinateL2Norm (augmentedStateCoordinates 11 T)
      (.inr (.inr (j,2)))).trans hr
  · change |(0:ℝ)| ≤ R
    rw [abs_zero]
    exact hn.trans hr

theorem stopped_lower {K : ℝ} {S : AugmentedState 11} (hK : 0 < K)
    (hstop : AugmentedTranslationStopped K S) (b e : ℝ) :
    K⁻¹ ≤ 20*(1+|e|)^11*coordinateL2Norm (augmentedOrbitMatrix 11 S *ᵥ ![0,b,b*e,1,e,0]) := by
  rw [augmentedOrbitMatrix_norm]
  refine le_trans ?_ (stopped_translation_le S b e)
  have hu : 1 ≤ physicalEuclideanNorm ![b,1,0] := by
    have h := SampleMinorVolume.abs_le_coordinateL2Norm ![b,1,0] 1
    change |(1:ℝ)| ≤ _ at h
    rw [abs_one] at h
    exact h
  have ht := ((augmentedTranslationStopped_iff_orbit K S).mp hstop).2 ![b,1,0]
  refine (sq_le_sq₀ (inv_nonneg.mpr hK.le) (augmentedStateNorm_nonneg _)).mp ?_
  refine le_trans ?_ ht
  have he : K ^ (-2:ℤ) = (K⁻¹)^2 := by
    change K ^ (-(↑(2:ℕ):ℤ)) = (K⁻¹)^2
    rw [_root_.zpow_neg,zpow_natCast,inv_pow]
  rw [he]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hu)

#print axioms stopped_factor
#print axioms stopped_division
#print axioms stopped_phase
#print axioms stopped_physical
#print axioms stopped_translation_le
#print axioms stopped_lower
#print axioms shifted_nonzero
#print axioms stopped_coeff
end PaperII.LVChart
end
end

section
/-! Read only the original six rates and the three mixed expressions
at an ordinary parameter of the same allocated sheet. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.LVChart

def Row.gauged : Row → Bool
  | .shear | .shearQ | .terminal | .terminalQ => false
  | _ => true

def selectField (r : Row) (d : ℝ) (a : Gp) (v : Fin 3 → ℝ) : Gp :=
  if r.gauged then ![d*v 0,0,d*v 2,d,0,d*v 1] else d • a

def InitialBox (C H u w : ℝ) (a : Gp) : Prop :=
  2*|a 0| ≤ C*max 1 u ∧ 2*|a 1| ≤ C*H ∧ 2*|a 2| ≤ C*H ∧
  2*|a 3| ≤ C*H ∧ 2*|a 4| ≤ C*H ∧ 2*|a 5| ≤ C*max 1 w

def InitialGauge (r : Row) (C : ℝ) (a : Gp) : Prop :=
  r.gauged = true → 2*|a 1| ≤ C ∧ 2*|a 4| ≤ C

variable {K M : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 11)

def extrasAt (y : ℝ) (i : Fin 3) : ℝ := (A.F j).val h x (mixed 11 i) y

def ratePrime (y : ℝ) (i : Fin 6) : ℝ :=
  (A.F j).val h x (jet (observed (.inl i)) 1) y

theorem mixed_at {y : ℝ} (hn : slotRate A j h x y 3 = 1) (r : Row) (d : ℝ) :
    let a := slotRate A j h x y
    let p := ratePrime A j h x y
    movedRate (d • a) (if r.gauged then a 1 else 0) (if r.gauged then a 4 else 0)
      (if r.gauged then d*p 1 else 0) (if r.gauged then d*p 4 else 0) =
        selectField r d a (extrasAt A j h x y) := by
  intro a p
  unfold selectField
  by_cases hg : r.gauged = true
  · simp only [if_pos hg]
    exact mixed_rates_spaced hn d (p 1) (p 4)
  · simp only [if_neg hg,movedRate_zero_gauge]

#print axioms mixed_at
end PaperII.LVChart
end

/-! A single algebraic comparison at the corrected anchor suffices.
The bounds on the rest of the section are derived in sample time. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.LVChart

theorem select_rel {ε : ℝ} {a b : Gp} {v w : Fin 3 → ℝ} (r : Row) (D : ℝ)
    (he : 0 ≤ ε) (ha : ∀ i, Rel ε (a i) (b i)) (hv : ∀ i, Rel ε (v i) (w i)) :
    ∀ i, Rel ε (selectField r D a v i) (selectField r D b w i) := by
  unfold selectField
  split
  · intro i
    have h0 (t : ℝ) : Rel ε t t := by simp [Rel,mul_nonneg he (abs_nonneg t)]
    fin_cases i
    · exact (hv 0).mul D
    · exact h0 0
    · exact (hv 2).mul D
    · exact h0 D
    · exact h0 0
    · exact (hv 1).mul D
  · exact fun i => (ha i).mul D

structure AnchorComparison (r : Row) (K c : ℕ) (P A H u w D ε : ℝ)
    (a : Gp) (v : Fin 3 → ℝ) : Prop where
  box : InitialBox (P^c) H u w (D • a)
  gauge : InitialGauge r (P^c) a
  reference : ∃ s : Fin 3 → ℝ,
    (∀ i, TwoSidedPowerBound P A (s i / coarse r H (r.band u w) (max 1 w) i)) ∧
    RawClose r.cert ε s (selectField r D a v)
  small : 0 ≤ ε ∧ 3*ε ≤ 1 ∧ 6000*ε ≤ P^(-(K:ℝ))

theorem transfer_rates {K c : ℕ} {P A H u w D ε : ℝ} {r : Row}
    {x a p : ℝ → Gp} {v : ℝ → Fin 3 → ℝ}
    (hP : 2 ≤ P) (hH : 0 < H) (hreg : r.regime (P^c) H u w)
    (h : AnchorComparison r K c P A H u w D ε (a 0) (v 0))
    (hx : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt x
      (originalUpperBodyVelocity (x t) (D • a t)) (Icc (0:ℝ) 4) t)
    (hd : ∀ t ∈ Icc (0:ℝ) 4, ∀ i, HasDerivWithinAt (fun y => a y i)
      (D*p t i) (Icc (0:ℝ) 4) t)
    (ha : ∀ t ∈ Icc (0:ℝ) 4, ∀ i, Rel ε (a t i) (a 0 i))
    (hv : ∀ t ∈ Icc (0:ℝ) 4, ∀ i, Rel ε (v t i) (v 0 i))
    (heq : ∀ t ∈ Icc (0:ℝ) 4,
      movedRate (D • a t) (if r.gauged then a t 1 else 0) (if r.gauged then a t 4 else 0)
        (if r.gauged then D*p t 1 else 0) (if r.gauged then D*p t 4 else 0) =
        selectField r D (a t) (v t)) :
    SampleRates K c A P H r u w x := by
  obtain ⟨hbox,hg,⟨s,hs,hraw⟩,he,he1,heK⟩ := h
  have h1 : ε ≤ 1 := by linarith
  let b := fun (i : Fin 6) (t : ℝ) => if r.gauged then a t i else 0
  let db := fun (i : Fin 6) (t : ℝ) => if r.gauged then D*p t i else 0
  refine ⟨fun t => D • a t,b 1,b 4,db 1,db 4,hx,?_,?_,?_⟩
  · intro t ht
    have hh (i) : |(D • a t) i| ≤ 2*|(D • a 0) i| := ((ha t ht i).mul D).bound h1
    obtain ⟨h0,h₁,h2,h3,h4,h5⟩ := hbox
    exact ⟨(hh 0).trans h0,(hh 1).trans h₁,(hh 2).trans h2,(hh 3).trans h3,
      (hh 4).trans h4,(hh 5).trans h5⟩
  · intro t ht
    by_cases hm : r.gauged = true
    · simp only [b,db,if_pos hm]
      exact ⟨((ha t ht 1).bound h1).trans (hg hm).1,((ha t ht 4).bound h1).trans (hg hm).2,
        hd t ht 1,hd t ht 4⟩
    · simp only [b,db,if_neg hm,abs_zero]
      have hp : 0 ≤ P^c := pow_nonneg (by linarith) _
      exact ⟨hp,hp,hasDerivWithinAt_const _ _ _,hasDerivWithinAt_const _ _ _⟩
  · have hh := heq 0 ⟨le_rfl,by norm_num⟩
    rw [← hh] at hraw
    refine reference_close hH (zero_lt_one.trans_le (r.band_one hreg))
      (zero_lt_one.trans_le (le_max_left _ _)) hs he he1 heK hraw ?_
    intro t ht i
    dsimp only [b,db]
    rw [heq t ht,hh]
    exact select_rel r D he (ha t ht) (hv t ht) i

#print axioms select_rel
#print axioms transfer_rates
end PaperII.LVChart
end

/-! A common parameter B dominates the conditioning factors. Large
and small ranges can be selected at the reference point before sampling. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LVChart

def stepSize (B H : ℝ) (r : Row) : ℝ := match r with
  | .mixed => H/B^24
  | .mixedR => H/B^13
  | _ => H/B^4

structure Span (B H a u : ℝ) : Prop where
  lo : H*|a| ≤ u
  hi : u ≤ B*(H*|a|)

structure StoppedPoint (B H : ℝ) (a : Gp) (v : Fin 3 → ℝ) : Prop where
  unit : a 3 = 1
  bound : ∀ i, |a i| ≤ B
  mixed : ∀ i, |v i| ≤ B
  shear : H*|a 0-v 0| ≤ B
  terminal : H*|a 5-v 1| ≤ B
  significant : 1 ≤ B*|a 0| ∨ 1 ≤ B*|a 5| ∨ 1 ≤ B*|v 2|

def Ready (P B H σ : ℝ) (n : ℕ) (a : Gp) (v : Fin 3 → ℝ) (r : Row) (u w : ℝ) : Prop :=
  let D := σ*stepSize B H r
  let z := selectField r D a v
  0 ≤ u ∧ 0 ≤ w ∧ u ≤ B^24*H ∧ w ≤ B^24*H ∧ r.regime (B^24) H u w ∧
  InitialBox (B^24) H u w (D • a) ∧ InitialGauge r (B^24) a ∧
  ReferenceSize r P ((26*n:ℕ):ℝ) H u w z ∧ Residual r.cert B⁻¹ z

end PaperII.LVChart
end

/-! I1516–1525 and I1541–1550. Recover the initial unmodified rate
bounds from displacements, even in the presence of gauge cancellation. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.LVChart

variable {B H σ u w : ℝ} {a : Gp} {v : Fin 3 → ℝ}

theorem spacing_bounds (hB : 8 ≤ B) (hH : B^24 ≤ H) (r : Row) :
    0 < stepSize B H r ∧ stepSize B H r ≤ H/B^4 := by
  have h : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hs (n : ℕ) (hn : 4 ≤ n) : 0 < H/B^n ∧ H/B^n ≤ H/B^4 :=
    ⟨by positivity,div_le_div_of_nonneg_left h.le (by positivity)
      (pow_le_pow_right₀ (by linarith) hn)⟩
  cases r <;> simp only [stepSize] <;> apply hs <;> decide

theorem abs_signed {x : ℝ} (hs : σ*σ = 1) (hx : 0 ≤ x) : |σ*x| = x := by
  have h : |σ| = 1 := by nlinarith [sq_abs σ,abs_nonneg σ]
  rw [abs_mul,h,one_mul,abs_of_nonneg hx]

theorem short_enough {U : ℝ} (hB : 8 ≤ B) (hH : B^24 ≤ H) (hs : σ*σ = 1)
    (hU : |U| ≤ B) (r : Row) :
    stepSize B H r * 4 ≤ H/2 ∧ 8*|σ*stepSize B H r| *U^2 ≤ B⁻¹*H := by
  have h : 0 < H := lt_of_lt_of_le (by positivity) hH
  obtain ⟨h0,hd⟩ := spacing_bounds hB hH r
  have h4 : 8 ≤ B^4 := hB.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide : 1 ≤ 4))
  rw [abs_signed hs h0.le]
  constructor
  · have ht := hd.trans (div_le_div_of_nonneg_left h.le (by norm_num) h4)
    linarith
  · have h2 : U^2 ≤ B^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hU 2
    calc
      _ ≤ B*(H/B^4)*B^2 := by gcongr
      _ = B⁻¹*H := by field_simp; ring

theorem Span.bounds {x : ℝ} (h : Span B H x u) (hB : 8 ≤ B) (hH : B^24 ≤ H)
    (hx : |x| ≤ B) :
    0 ≤ u ∧ u ≤ B^24*H ∧ max 1 u ≤ B^24*H := by
  have h1 : 1 ≤ B := by linarith
  have hh : 1 ≤ B^24 := one_le_pow₀ h1
  have hp := hh.trans hH
  have hu : u ≤ B^24*H := calc
    _ ≤ B*(H*B) := h.hi.trans (by gcongr)
    _ = B^2*H := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by decide)) (by positivity)
  exact ⟨le_trans (by positivity) h.lo,hu,max_le (one_le_mul_of_one_le_of_one_le hh hp) hu⟩

theorem Span.large {x : ℝ} (h : Span B H x u) (hB : 8 ≤ B) (hH : B^24 ≤ H)
    (hx : 1 ≤ B*|x|) : B^20 ≤ u ∧ H ≤ B^24 * max 1 u := by
  have h1 : 1 ≤ B := by linarith
  have hh : 1 ≤ H := (one_le_pow₀ h1).trans hH
  have ht : H ≤ B*u := calc
    _ ≤ H*(B*|x|) := le_mul_of_one_le_right (by positivity) hx
    _ = B*(H*|x|) := by ring
    _ ≤ _ := by gcongr; exact h.lo
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < B by linarith)
    rw [← pow_succ']
    exact (pow_le_pow_right₀ h1 (by decide : 21 ≤ 24)).trans (hH.trans ht)
  · have hu : 0 ≤ u := le_trans (by positivity) h.lo
    exact ht.trans (mul_le_mul (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 24))
      (le_max_right _ _) hu (by positivity))

#print axioms spacing_bounds
#print axioms abs_signed
#print axioms short_enough
#print axioms Span.bounds
#print axioms Span.large
end PaperII.LVChart
end
end

section
/-! I1502–1514 and II1592–1632. Use the actual closed ordinary slot for the
suprema, and evaluate the normalized rates at any point of that slot. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.OriginalPiecePacking PaperI.ShellAssembly PaperI.RegularSectionDifferential
open PaperI.RegularArcExpressions PaperI.CorrectionMotion PaperI.RegularJointOrbit
open scoped Topology
namespace PaperII.LVChart

variable {K M : ℝ} {b : Five 11} {q : Fin 5 → ℝ}

def rateSpan (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 11) (e : ℕ) (I : Set ℝ) (i : Fin 6) :=
  (2:ℝ)^e * sSup ((fun y => |slotRate A j h x y i|) '' I)

def mixedSpan (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 11) (e : ℕ) (I : Set ℝ) (i : Fin 3) :=
  (2:ℝ)^e * sSup ((fun y => |extrasAt A j h x y i|) '' I)

private theorem span_of_bound {g : ℝ → ℝ} {y B H : ℝ} {I : Set ℝ} (hy : y ∈ I)
    (hH : 0 ≤ H) (hg : ∀ s ∈ I, |g s| ≤ B*|g y|) :
    Span B H (g y) (H*sSup ((fun s => |g s|) '' I)) := by
  let S := (fun s => |g s|) '' I
  have hu : B*|g y| ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    exact hg s hs
  have hm : |g y| ∈ S := ⟨y,hy,rfl⟩
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ hm) hH,?_⟩
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (csSup_le ⟨_,hm⟩ hu) hH

variable {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count} {t : Fin ((A.T j h).n+1)}
    {x : Base 11} {r e : ℕ} {U B : ℝ} {I : Set ℝ}

theorem AllJets.rate_span (ha : AllJets A j h x r U e I) (hU : U ≤ B)
    (y : ℝ) (hy : y ∈ I) (i : Fin 6) :
    Span B ((2:ℝ)^e) (slotRate A j h x y i) (rateSpan A j h x e I i) := by
  apply span_of_bound (g:=fun s => slotRate A j h x s i) hy (by positivity)
  intro s hs
  have hb := ha.rates i y hy 0 (Nat.zero_le _) s hs
  rw [pow_zero,one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))

theorem AllJets.mixed_span (ha : AllJets A j h x r U e I) (hU : U ≤ B)
    (y : ℝ) (hy : y ∈ I) (i : Fin 3) :
    Span B ((2:ℝ)^e) (extrasAt A j h x y i) (mixedSpan A j h x e I i) := by
  apply span_of_bound (g:=fun s => extrasAt A j h x s i) hy (by positivity)
  intro s hs
  have hb := ha.mixed i y hy 0 (Nat.zero_le _) s hs
  rw [pow_zero,one_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))

private theorem controlled_sheet (A : Sheet b K M q) (x : Base 11) (j : Fin 6)
    (hK : 1 ≤ K) : Controlled (A.F j) x (Wbound 11 b.1 K) := by
  intro g hg
  have hi : Inside b.2 b.1.index.succAbove (2*K) (atFrame (Sum.elim x g)) :=
    (A.sub j hg).1.2
  have hs : Inside b.2 b.1.index.succAbove (2*K)
      (augmentedPullback ((augmentedStateCoordinates 11).symm x) g) := by
    simpa only [atFrame,Function.comp_def,Sum.elim_inl,Sum.elim_inr] using hi
  have hk := zero_lt_one.trans_le hK
  unfold Wbound
  rw [add_mul,one_mul]
  exact ⟨fun i l => (inverse_entry hs i l).trans (le_add_of_nonneg_right (by positivity)),
    fun i => (omitted_entry hs.1 (b.2 i) b.1.index).trans (le_add_of_nonneg_left (by positivity))⟩

theorem signed_rate_bound (hest : SlotEstimate A j h t x r U e I) (hK : 1 ≤ K)
    (y : ℝ) (hy : y ∈ I) (i : Fin 6) : |slotRate A j h x y i| ≤ 1+5*(Wbound 11 b.1 K)^2 := by
  let g := path (A.F j) h x
  have hm := hest.gap hy
  have he : g =ᶠ[𝓝 y] sheetPath A j h x := by
    filter_upwards [isOpen_Ioo.mem_nhds hm] with s hs
    exact indicator_of_mem (((A.T j h).range t (A.F j).hM x).2.2 s hs) _
  have hh := sheet_body_bound (A.F j) h (A.T j h) t x (wbound_ge 11 b.1 hK)
    (controlled_sheet A x j hK) hm
  have h1 := (norm_le_pi_norm (originalAffineBodyCoordinates (g y) (deriv g y)) i).trans hh
  rw [Real.norm_eq_abs,he.self_of_nhds,he.deriv_eq] at h1
  rw [slotRate,hest.rate y hy,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (hest.clock y hy))).mpr h1

theorem AllJets.stopped_point (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (hb : b.1.index = 3) (hK : 1 ≤ K)
    (hr : 1 ≤ r) (hU0 : 0 ≤ U)
    (hB : let C := 1+5*(Wbound 11 b.1 K)^2
          C + C^2 + 2*U^2*C ≤ B)
    (y : ℝ) (hy : y ∈ I)
    (hsig : 1 ≤ B*|slotRate A j h x y 0| ∨ 1 ≤ B*|slotRate A j h x y 5| ∨
      1 ≤ B*|extrasAt A j h x y 2|) :
    StoppedPoint B ((2:ℝ)^e) (slotRate A j h x y) (extrasAt A j h x y) := by
  let a := slotRate A j h x y
  let v := extrasAt A j h x y
  let p := ratePrime A j h x y
  let C := 1+5*(Wbound 11 b.1 K)^2
  let H := (2:ℝ)^e
  have hC : 0 ≤ C := by unfold C; positivity
  have h0 : 1 ≤ H := one_le_pow₀ (by norm_num)
  have h1 : 0 < H := zero_lt_one.trans_le h0
  have h2 : 0 ≤ 2*U^2*C := by positivity
  have h3 : C + C^2 + 2*U^2*C ≤ B := hB
  have h4 : 0 ≤ C^2 := sq_nonneg C
  have haz (i : Fin 6) : |a i| ≤ C := signed_rate_bound hest hK y hy i
  have hp (i : Fin 6) : H * |p i| ≤ 2*U^2*C := by
    have hpi := ha.rates i y hy 1 hr y hy
    rw [pow_one] at hpi
    calc
      _ ≤ H * ((2*U/H)*(U*C)) := mul_le_mul_of_nonneg_left
        (hpi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (haz i) hU0)
          (by positivity))) h1.le
      _ = _ := by field_simp; ring
  have hp' (i : Fin 6) : |p i| ≤ 2*U^2*C :=
    (le_mul_of_one_le_left (abs_nonneg _) h0).trans (hp i)
  have hv0 : v 0 = a 0 + p 1 := rfl
  have hv1 : v 1 = a 5 - p 4 := rfl
  have hv2 : v 2 = a 2 - a 1*a 4 := rfl
  refine ⟨?_,fun i => (haz i).trans (by linarith only [h3,h4,h2]),?_,?_,?_,hsig⟩
  · rw [← hb]
    exact hest.normalized y hy
  · intro i
    change |v i| ≤ B
    fin_cases i
    · change |v 0| ≤ B
      rw [hv0]
      exact (abs_add_le _ _).trans (by linarith only [haz 0,hp' 1,h3,h4])
    · change |v 1| ≤ B
      rw [hv1]
      exact (abs_sub _ _).trans (by linarith only [haz 5,hp' 4,h3,h4])
    · change |v 2| ≤ B
      rw [hv2]
      have hm : |a 1*a 4| ≤ C^2 := by
        rw [abs_mul,sq]
        exact mul_le_mul (haz 1) (haz 4) (abs_nonneg _) hC
      exact (abs_sub _ _).trans (by linarith only [haz 2,hm,h3,h2])
  · change H*|a 0 - v 0| ≤ B
    rw [hv0,sub_add_cancel_left,abs_neg]
    linarith only [hp 1,hC,h3,h4]
  · change H*|a 5 - v 1| ≤ B
    rw [hv1,sub_sub_cancel]
    linarith only [hp 4,hC,h3,h4]

#print axioms AllJets.rate_span
#print axioms AllJets.mixed_span
#print axioms signed_rate_bound
#print axioms AllJets.stopped_point
#print axioms span_of_bound
#print axioms controlled_sheet
end PaperII.LVChart
end

/-! I1510–1514. Isolate the translated shear by deleting exactly the three
significant components of the field. All powers are fixed before the scale. -/
noncomputable section
open Set PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.OriginalPiecePacking
open PaperI.RegularSectionDifferential PaperI.ShellAssembly
open scoped Matrix
namespace PaperII.LVChart

def ShearLower : Prop :=
  ∀ {K : ℝ} {S : AugmentedState 11}, 0 < K → AugmentedTranslationStopped K S →
    ∀ b e : ℝ, K⁻¹ ≤ 20*(1+|e|)^11 *
      coordinateL2Norm (augmentedOrbitMatrix 11 S *ᵥ ![0,b,b*e,1,e,0])

private def sensors : ℝ :=
  1 + ‖observation 11 0‖ + ‖observation 11 2‖ + ‖observation 11 5‖

private theorem sensors_pos : 0 < sensors := by unfold sensors; positivity

private def loss : ℝ := 40960 * dim 11 * sensors

private theorem loss_nonneg : 0 ≤ loss :=
  mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) sensors_pos.le

def significantExponent (g : ℕ) := ⌈loss⌉₊ + 2 + 13*g

private theorem large_power {g n : ℕ} {P : ℝ} (hP : 2 ≤ P)
    (hn : significantExponent g ≤ n) :
    loss * (P^g)^13 < P^n ∧ 4*(P^g)^3 ≤ P^n := by
  have hP1 : 1 ≤ P := by linarith
  unfold significantExponent at hn
  constructor
  · have ha : loss < (2:ℝ)^⌈loss⌉₊ := (Nat.le_ceil _).trans_lt
      (by exact_mod_cast (show ⌈loss⌉₊ < 2^⌈loss⌉₊ from Nat.lt_two_pow_self))
    have hb := ha.trans_le (pow_le_pow_left₀ (by norm_num) hP _)
    refine (mul_lt_mul_of_pos_right hb (by positivity : 0 < (P^g)^13)).trans_le ?_
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hP1 (by omega)
  · have hb : (4:ℝ) ≤ P^2 := (show (4:ℝ) ≤ 2^2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hP _)
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (P^g)^3)).trans ?_
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ hP1 (by omega)

private theorem translated_shear {S : AugmentedState 11} {K V B : ℝ} {a : Gp}
    (hs : AugmentedTranslationStopped K S) (hK : K ≤ V) (hV : 1 ≤ V) (hB : 0 < B)
    (ha : a 3 = 1) (h0 : B*|a 0| ≤ 1) (h5 : B*|a 5| ≤ 1)
    (h2 : B*|a 2-a 1*a 4| ≤ 1)
    (hv : coordinateL2Norm (augmentedOrbitMatrix 11 S *ᵥ a) ≤ V / B) :
    coordinateL2Norm (augmentedOrbitMatrix 11 S *ᵥ ![0,a 1,a 1*a 4,1,a 4,0]) ≤
      dim 11 * (sensors * (V / B)) := by
  let R := augmentedOrbitMatrix 11 S
  have hV0 := zero_lt_one.trans_le hV
  apply vector_bound _ (mul_nonneg sensors_pos.le (by positivity))
  intro i
  have hcol (j : Fin 6) (d : ℝ) (hd : B*|d| ≤ 1) :
      |R i j * d| ≤ ‖observation 11 j‖ * (V/B) := by
    have hd' : |d| ≤ 1/B := (le_div_iff₀' hB).mpr hd
    rw [abs_mul]
    refine (mul_le_mul ((omitted_entry hs i j).trans
      (mul_le_mul_of_nonneg_left hK (norm_nonneg _))) hd' (abs_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have hj : |(R *ᵥ a) i| ≤ V/B := (SampleMinorVolume.abs_le_coordinateL2Norm _ i).trans hv
  have he : (R *ᵥ ![0,a 1,a 1*a 4,1,a 4,0]) i =
      (R *ᵥ a) i - R i 0*a 0 - R i 2*(a 2-a 1*a 4) - R i 5*a 5 := by
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,ha]
    ring
  change |(R *ᵥ ![0,a 1,a 1*a 4,1,a 4,0]) i| ≤ _
  rw [he]
  have hu := (abs_sub _ _).trans (add_le_add hj (hcol 0 _ h0))
  have ht := (abs_sub _ _).trans (add_le_add hu (hcol 2 _ h2))
  refine ((abs_sub _ _).trans (add_le_add ht (hcol 5 _ h5))).trans_eq ?_
  unfold sensors
  ring

private theorem significant_of_lower (hlow : ShearLower)
    {S : AugmentedState 11} {K V B : ℝ} {a : Gp}
    (hk : 0 < K) (hs : AugmentedTranslationStopped K S) (hK : K ≤ V)
    (hV : 1 ≤ V) (hB : loss * V^13 < B)
    (ha : a 3 = 1) (h4 : |a 4| ≤ V)
    (hv : coordinateL2Norm (augmentedOrbitMatrix 11 S *ᵥ a) ≤ V/B) :
    1 ≤ B*|a 0| ∨ 1 ≤ B*|a 5| ∨ 1 ≤ B*|a 2-a 1*a 4| := by
  by_contra! hn
  obtain ⟨h0,h5,h2⟩ := hn
  have hB' := (mul_nonneg loss_nonneg (pow_nonneg (zero_le_one.trans hV) 13)).trans_lt hB
  have h := translated_shear hs hK hV hB' ha h0.le h5.le h2.le hv
  have h1 := hlow hk hs (a 1) (a 4)
  have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity : 0 ≤ 1+|a 4|) (by linarith : 1+|a 4| ≤ 2*V) 11) (by norm_num : (0:ℝ) ≤ 20)
  have h2' := h1.trans (mul_le_mul hmul h (coordinateL2Norm_nonneg _) (by positivity))
  have h3 := (inv_anti₀ hk hK).trans h2'
  have hV' := hk.trans_le hK
  have h4' := (inv_le_iff_one_le_mul₀ hV').mp h3
  have h5' : 1 ≤ loss * V^13 / B := h4'.trans_eq (by unfold loss; ring)
  exact (not_le_of_gt hB) ((one_le_div hB').mp h5')

variable {K M U P : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 11} {r e g n : ℕ} {I : Set ℝ}
    {C : Five 11 → ℝ}

theorem slot_significant (hest : SlotEstimate A j h t x r U e I)
    (hlow : ShearLower) (hc : ComparisonBound 11 r K U C (P^g))
    (hb : b.1.index = 3) (hK : 1 ≤ K) (hP : 2 ≤ P) (hr : 1 ≤ r)
    (hn : significantExponent g ≤ n) (hl : (P^n)^24 ≤ (2:ℝ)^e)
    (y : ℝ) (hy : y ∈ I) :
    1 ≤ P^n * |slotRate A j h x y 0| ∨ 1 ≤ P^n * |slotRate A j h x y 5| ∨
      1 ≤ P^n * |extrasAt A j h x y 2| := by
  have hs := (sheet_inside A j h t x y (hest.gap hy)).1
  have h1 : 1 ≤ P := by linarith
  have ha := hest.normalized y hy
  rw [hb] at ha
  have h4 := (signed_rate_bound hest hK y hy 4).trans (hc.speed b)
  apply significant_of_lower hlow (by linarith : 0 < 2*K) hs hc.pivot (one_le_pow₀ h1)
    (large_power hP hn).1 ha h4
  rw [hest.orbit y hy]
  have hJ := hest.output 1 hr y hy
  refine hJ.trans ?_
  have hH : P^n ≤ (2:ℝ)^e :=
    (pow_le_pow_right₀ (one_le_pow₀ h1 : 1 ≤ P^n) (by decide : 1 ≤ 24) |>.trans hl)
      |> (fun h => by simpa only [pow_one] using h)
  calc
    _ = 2*dim 11*K*(2*U)^1 / 2^e := by ring
    _ ≤ P^g / 2^e := div_le_div_of_nonneg_right (hc.output 1 hr) (by positivity)
    _ ≤ P^g / P^n := div_le_div_of_nonneg_left (by positivity) (by positivity) hH

theorem significant_width (hc : ComparisonBound 11 r K U C (P^g))
    (hP : 2 ≤ P) (hn : significantExponent g ≤ n) : U ≤ P^n := by
  have hg : g ≤ n := by unfold significantExponent at hn; omega
  exact (show U ≤ P^g by linarith [hc.comparison,show (0:ℝ) ≤ P^g by positivity]).trans
    (pow_le_pow_right₀ (by linarith : 1 ≤ P) hg)

theorem AllJets.long_stopped (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I)
    (hlow : ShearLower) (hc : ComparisonBound 11 r K U C (P^g))
    (hb : b.1.index = 3) (hK : 1 ≤ K) (hP : 2 ≤ P) (hr : 1 ≤ r)
    (hU : 0 ≤ U) (hn : significantExponent g ≤ n) (hl : (P^n)^24 ≤ (2:ℝ)^e)
    (y : ℝ) (hy : y ∈ I) :
    StoppedPoint (P^n) ((2:ℝ)^e) (slotRate A j h x y) (extrasAt A j h x y) := by
  apply ha.stopped_point hest hb hK hr hU _ y hy
    (slot_significant hest hlow hc hb hK hP hr hn hl y hy)
  let L := 1 + 5*(Wbound 11 b.1 K)^2
  have hL : 0 ≤ L := by unfold L; positivity
  have h0 : L ≤ P^g := hc.speed b
  have h1 : 1 ≤ P^g := one_le_pow₀ (by linarith)
  have h2 : U ≤ P^g := by linarith [hc.comparison]
  have h3 := pow_le_pow_right₀ h1 (show 2 ≤ 3 by decide)
  have h4 := (show P^g ≤ (P^g)^2 by nlinarith only [h1])
  have h5 := pow_le_pow_left₀ hL h0 2
  have h6 : U^2*L ≤ (P^g)^3 :=
    (mul_le_mul (pow_le_pow_left₀ hU h2 2) h0 hL (by positivity)).trans_eq (by ring)
  change L + L^2 + 2*U^2*L ≤ P^n
  exact (show _ ≤ 4*(P^g)^3 by linarith only [h0,h3,h4,h5,h6]).trans (large_power hP hn).2

#print axioms slot_significant
#print axioms significant_width
#print axioms AllJets.long_stopped
#print axioms sensors_pos
#print axioms loss_nonneg
#print axioms large_power
#print axioms translated_shear
#print axioms significant_of_lower
end PaperII.LVChart
end
end
