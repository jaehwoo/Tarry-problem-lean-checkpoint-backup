import PaperILean.ModerateCorridorGeometry
import PaperILean.PublishedOriginalScalarSubdivision
import PaperILean.PreparationIntervalSelection

/-! Bounded actual regularity pieces of the supplied cell, used only inside the proof. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal BigOperators
namespace PaperI.ModerateCorridor
open PaperI.CorridorBands PaperI.BoundedCharacteristic

/-- All polynomials in a fixed graph format describe the actual function on the indicated domain. -/
def GraphFormat (s D : ℕ) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ (A : Finset (MvPolynomial (Fin 2) ℝ)) (G : Set (Fin 2 → ℝ)),
    A.card ≤ s ∧ (∀ q ∈ A, q.totalDegree ≤ D) ∧ PolynomialSignDetermined A G ∧
      ∀ z ∈ I, ∀ y : ℝ, ![z,y] ∈ G ↔ y = f z

/-- A finite subdivision with quantitative cardinality, ordered cuts and
actual analytic/sign information on each open interval. -/
structure RegularSubdivision (a b : ℝ) (l r : ℝ → ℝ) (K : ℕ) where
  n : ℕ
  lengths : n ≤ K
  cut : ℕ → ℝ
  first : cut 0 = a
  last : cut n = b
  sorted : MonotoneOn cut (Icc 0 n)
  strict : ∀ j < n, cut j < cut (j+1)
  left_analytic : ∀ j < n, AnalyticOnNhd ℝ l (Ioo (cut j) (cut (j+1)))
  right_analytic : ∀ j < n, AnalyticOnNhd ℝ r (Ioo (cut j) (cut (j+1)))
  left_sign : ∀ j < n, DerivativeSignOn l (Ioo (cut j) (cut (j+1)))
  right_sign : ∀ j < n, DerivativeSignOn r (Ioo (cut j) (cut (j+1)))
  middle_sign : ∀ j < n, DerivativeSignOn (corridorMid l r) (Ioo (cut j) (cut (j+1)))
  width_sign : ∀ j < n, DerivativeSignOn (corridorWidth l r) (Ioo (cut j) (cut (j+1)))

def displayedCurves (l r : ℝ → ℝ) : Fin 4 → ℝ → ℝ := ![l,r,corridorMid l r,corridorWidth l r]

/-- Use the saved bounded-format definition, so a monotonicity bound is a
consequence and each original cell can retain its complete physical ribbon. -/
theorem exists_regular_subdivision (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (hNash : PublishedOneVariableNashRegularity) (hPiece : PublishedPiecewiseNashExtensions)
    (s D : ℕ) :
    ∃ K : ℕ, ∀ (a b : ℝ) (l r : ℝ → ℝ), a ≤ b →
      ContinuousOn l (Icc a b) → ContinuousOn r (Icc a b) →
      (∀ i : Fin 4, GraphFormat s D (displayedCurves l r i) (Icc a b)) →
      Nonempty (RegularSubdivision a b l r K) := by
  obtain ⟨K,hK⟩ := published_bounded_sign_format_original_common_subdivision
    hCell hHardt hQE hNash hPiece (Fin 4) s D
  refine ⟨K,?_⟩
  intro a b l r hab hl hr hgraph
  have hc (i : Fin 4) : ContinuousOn (displayedCurves l r i) (Icc a b) := by
    fin_cases i
    · exact hl
    · exact hr
    · exact (hl.add hr).div_const 2
    · exact (hr.sub hl).div_const 2
  obtain ⟨C,ha,hb,hC,hbound,hprop⟩ := hK (displayedCurves l r) a b hab hc hgraph
  obtain ⟨n,t,hn,h0,hlast,ht,hgap⟩ := exists_sorted_cut_partition C ha hb hC
  have hh (j : ℕ) (hj : j<n) (i : Fin 4) :=
    hprop (t j) (hgap j hj).1 (t (j+1)) (hgap j hj).2.1 (hgap j hj).2.2.1
      (hgap j hj).2.2.2 i
  exact ⟨⟨n,by omega,t,h0,hlast,ht,fun j hj => (hgap j hj).2.2.1,
    fun j hj => (hh j hj 0).1,fun j hj => (hh j hj 1).1,fun j hj => (hh j hj 0).2,
    fun j hj => (hh j hj 1).2,fun j hj => (hh j hj 2).2,fun j hj => (hh j hj 3).2⟩⟩

theorem RegularSubdivision.cut_mem {a b : ℝ} {l r : ℝ → ℝ} {K : ℕ}
    (S : RegularSubdivision a b l r K) {j : ℕ} (hj : j ≤ S.n) : S.cut j ∈ Icc a b := by
  have hL := S.sorted ⟨le_rfl,Nat.zero_le _⟩ ⟨Nat.zero_le _,hj⟩ (Nat.zero_le _)
  have hR := S.sorted ⟨Nat.zero_le _,hj⟩ ⟨Nat.zero_le _,le_rfl⟩ hj
  exact ⟨S.first.symm.le.trans hL,hR.trans S.last.le⟩

theorem RegularSubdivision.interval_subset {a b : ℝ} {l r : ℝ → ℝ} {K : ℕ}
    (S : RegularSubdivision a b l r K) {j : ℕ} (hj : j < S.n) :
    Ioo (S.cut j) (S.cut (j+1)) ⊆ Ioo a b :=
  Ioo_subset_Ioo (S.cut_mem hj.le).1 (S.cut_mem (Nat.succ_le_of_lt hj)).2

theorem RegularSubdivision.closed_interval_subset {a b : ℝ} {l r : ℝ → ℝ} {K : ℕ}
    (S : RegularSubdivision a b l r K) {j : ℕ} (hj : j < S.n) :
    Icc (S.cut j) (S.cut (j+1)) ⊆ Icc a b :=
  Icc_subset_Icc (S.cut_mem hj.le).1 (S.cut_mem (Nat.succ_le_of_lt hj)).2

theorem RegularSubdivision.sum_lengths {a b : ℝ} {l r : ℝ → ℝ} {K : ℕ}
    (S : RegularSubdivision a b l r K) :
    (∑ j ∈ Finset.range S.n, (S.cut (j+1)-S.cut j)) = b-a := by
  have h (n : ℕ) : (∑ j ∈ Finset.range n, (S.cut (j+1)-S.cut j)) = S.cut n - S.cut 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  rw [h,S.first,S.last]

/-- An interior height is either in one of the regular open pieces or is an actual cut. -/
theorem RegularSubdivision.cover {a b : ℝ} {l r : ℝ → ℝ} {K : ℕ}
    (S : RegularSubdivision a b l r K) {z : ℝ} (hz : z ∈ Ioo a b) :
    (∃ j < S.n, z ∈ Ioo (S.cut j) (S.cut (j+1))) ∨ (∃ j ≤ S.n, z = S.cut j) := by
  classical
  by_cases h : ∃ j ≤ S.n, z = S.cut j
  · exact Or.inr h
  left
  have he : ∃ j, j ≤ S.n ∧ z < S.cut j := ⟨S.n,le_rfl,by rw [S.last]; exact hz.2⟩
  let j := Nat.find he
  have hj₁ : j ≤ S.n := (Nat.find_spec he).1
  have hj₂ : z < S.cut j := (Nat.find_spec he).2
  have hj₀ : j ≠ 0 := by
    intro hh
    rw [hh, S.first] at hj₂
    linarith [hz.1]
  let i := j-1
  have hij : i+1 = j := by dsimp [i]; omega
  have hi : i < S.n := by omega
  refine ⟨i,hi,?_,?_⟩
  · have hn : ¬ (i ≤ S.n ∧ z < S.cut i) := Nat.find_min he (by omega : i < j)
    have hge : S.cut i ≤ z := not_lt.mp (fun hs => hn ⟨hi.le,hs⟩)
    exact lt_of_le_of_ne hge (fun hh => h ⟨i,hi.le,hh.symm⟩)
  · simpa only [hij] using hj₂

theorem ordinary_sign_of_derivativeSign {f : ℝ → ℝ} {I : Set ℝ}
    (h : DerivativeSignOn f I) : (∀ z ∈ I, 0 ≤ deriv f z) ∨ (∀ z ∈ I, deriv f z ≤ 0) := by
  rcases h with h | h | h
  · exact Or.inl fun z hz => (h z hz).le
  · exact Or.inr fun z hz => (h z hz).le
  · exact Or.inl fun z hz => (h z hz).ge

end PaperI.ModerateCorridor
