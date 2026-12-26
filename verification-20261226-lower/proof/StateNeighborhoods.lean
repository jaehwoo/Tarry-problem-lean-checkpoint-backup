import Containment
import WindowMass
import Mathlib.Tactic.FinCases
noncomputable section
namespace PaperII.Regular

def shapeRatios (E : Sides) (i j : I) : ℝ := E.e i / E.e j
theorem ratios_le (E : Sides) (i j : I) (h : i < j) : |shapeRatios E i j| ≤ 1 := by
  rw [shapeRatios,abs_of_pos (div_pos (E.pos i) (E.pos j)),div_le_one (E.pos j)]
  fin_cases i <;> fin_cases j
  all_goals first | exact absurd h (by decide) | exact E.first | exact E.last | exact E.first.trans E.last

/-- Paper II, uniform local frame neighborhoods, II487–494. The differential
is in the normalized physical output coordinates of II481/II363. The
radius bound and comparison constants precede the side lengths and phase. -/
theorem state_neighborhoods :
    ∃ c C A : ℝ, 0 < c ∧ c ≤ C ∧ 1 ≤ A ∧
    ∀ (E : Sides) (p : Pose) (s : ℝ), 0 < s → s < 1/10 →
      window E p s ∈ nhds p ∧ MeasurableSet (window E p s) ∧
      c*s^6 ≤ (mu E).real (window E p s) ∧ (mu E).real (window E p s) ≤ C*s^6 ∧
      (∀ q ∈ window E p s, p ∈ window E q (8*s) ∧
        ∀ v ∈ window E q s, v ∈ window E p (20*s)) ∧
      ∀ (P : Vec → ℝ) (f : Jet) (H K : ℝ),
        Realizes P (frame E p) f → 1 ≤ H → 1 ≤ K → ‖f.1‖ ≤ H → ‖f.2‖ ≤ K →
        ∀ q ∈ window E p s,
          let g := pull f (rel (frame E p) (frame E q))
          Realizes P (frame E q) g ∧ ‖g‖ ≤ A*K*H ∧ ‖g.2‖ ≤ A*K ∧
          ∀ h u : V, UnitPair h u →
            ‖J E.e (shapeRatios E) g h u - J E.e (shapeRatios E) f h u‖ ≤ A*K*H*s := by
  obtain ⟨c,C,hc,hC,hv⟩ := uniform_volume
  obtain ⟨A,hA,ht⟩ := local_control
  refine ⟨c,C,A,hc,hC,hA,fun E p s hs hs' => ?_⟩
  obtain ⟨lo,hi⟩ := hv E p s hs hs'
  refine ⟨window_nhds E p hs, measurable_window E p hs, lo, hi, fun q hq =>
    ⟨window_inv E p q hs hs' hq, fun v hv' => window_comp E p q v hs hs' hq hv'⟩, ?_⟩
  intro P f H K hF hH hK hl hq q hq'
  exact ⟨moved hF _,ht E.e (shapeRatios E) (ratios_le E) f _ H K s hH hK hl hq
    (in_window_relative E p q hs hq') (by linarith)⟩

#print axioms state_neighborhoods



/-- The whole thickening step of II518, in the normalized coordinates of II481. -/
theorem thickening {ι : Type} (K : ℝ) (hK : 1 ≤ K) :
    ∃ c b A : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < b ∧ 1 ≤ A ∧
    ∀ (E : Sides) (P : Vec → ℝ) (p : ι → Pose) (f : ι → Jet) (S : Finset ι)
      (H σ a : ℝ), 1 ≤ H → 0 < σ → σ ≤ 1 → 0 < a → a ≤ 1 →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → a ≤ ‖rel (frame E (p i)) (frame E (p j))‖) →
      (∀ i ∈ S, Realizes P (frame E (p i)) (f i) ∧ ‖(f i).1‖ ≤ H ∧ ‖(f i).2‖ ≤ K ∧
        (Lower (J E.e (shapeRatios E) (f i)) σ ∨ Lower (higherJ (shapeRatios E) (f i)) σ)) →
      let s := c*a*σ/H
      let U := ⋃ i ∈ S, window E (p i) s
      (S.card : ℝ) * (b*s^6) ≤ (mu E).real U ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (window E (p i) s) (window E (p j) s)) ∧
      ∀ q ∈ U, ∃ g : Jet, Realizes P (frame E q) g ∧ ‖g‖ ≤ A*K*H ∧
        ‖g.2‖ ≤ A*K ∧ Lower (J E.e (shapeRatios E) g) (σ/2) := by
  obtain ⟨c,hc,hc',hc0⟩ := stable_lower K hK
  obtain ⟨A,hA,ht⟩ := local_control
  obtain ⟨b,hb,hm⟩ := window_mass (ι := ι)
  have hp : 0 < c/12 := by linarith
  refine ⟨c/12,b,A,hp,by linarith,hb,hA,fun E P p f S H σ a hH hσ hσ' h₀ h₁ sep data => ?_⟩
  have hh : 0 < H := by linarith
  let s := c/12*a*σ/H
  have hs : s ≤ a/12 := by
    apply (div_le_iff₀ hh).mpr
    have x := mul_le_mul_of_nonneg_right hc' h₀.le
    have y := mul_le_of_le_one_right (show 0 ≤ c/12*a by positivity) hσ'
    nlinarith [mul_le_mul_of_nonneg_left hH h₀.le]
  have hs₀ : 0 < s := by unfold s; positivity
  have hs₁ : s < 1/10 := by linarith
  have ha : 10*s < a := by linarith
  refine ⟨hm E p S a s hs₀ hs₁ ha sep, fun i hi j hj h =>
    window_disjoint E _ _ hs₀ hs₁ ha (sep i hi j hj h), ?_⟩
  intro q hq
  obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨hp',hl,hg,lo⟩ := data i hi
  have hz := in_window_relative E (p i) q hs₀ hi'
  obtain ⟨hu,hv,_⟩ := ht E.e (shapeRatios E) (ratios_le E) (f i) _ H K s
    hH hK hl hg hz (by linarith)
  refine ⟨_,moved hp' (frame E q),hu,hv,hc0 E.e _ (ratios_le E) _ _ H σ a hH hσ hσ'
    h₀ h₁ hl hg (hz.trans ?_) lo⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : c/12 ≤ c) h₀.le) hσ.le) hh.le
#print axioms thickening
