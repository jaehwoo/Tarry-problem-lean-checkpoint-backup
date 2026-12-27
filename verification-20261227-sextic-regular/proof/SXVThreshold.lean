import SXVSlotVelocity
import SXVAllJets
import SXVMotion
import SXVVariation

/-! Read only the original six rates and the three mixed expressions
at an ordinary parameter of the same allocated sheet. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.SVChart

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

variable {K M : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 6)

def extrasAt (y : ℝ) (i : Fin 3) : ℝ := (A.F j).val h x (mixed 6 i) y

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
end PaperII.SVChart
end

/-! A single algebraic comparison at the corrected anchor suffices.
The bounds on the rest of the section are derived in sample time. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.SVChart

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
end PaperII.SVChart
end

/-! A common parameter B dominates the conditioning factors. Large
and small ranges can be selected at the reference point before sampling. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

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

end PaperII.SVChart
end

/-! I1516–1525 and I1541–1550. Recover the initial unmodified rate
bounds from displacements, even in the presence of gauge cancellation. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.SVChart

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
end PaperII.SVChart
end
