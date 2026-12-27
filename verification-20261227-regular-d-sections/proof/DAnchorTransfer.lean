import DAtAnchor
import DVariation

/-! A single algebraic comparison at the corrected anchor suffices.
The bounds on the rest of the section are derived in sample time. -/
noncomputable section
open Set PaperI PaperI.OriginalNets PaperI.GlobalChart
open PaperI.RegularSectionDifferential PaperI.RegularArcExpressions
open PaperI.ShellAssembly PaperI.RegularOrdinarySheets
namespace PaperII.DChart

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
end PaperII.DChart
