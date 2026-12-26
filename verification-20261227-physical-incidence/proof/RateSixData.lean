import IncMoment

/-! II5065–5085, II5166. Positive rates are enumerated from the
top dyadic rate V downward, without truncation. Zero has no such index.
Only pieces hit by a label need enumeration on each finite physical family. -/
noncomputable section
open scoped ENNReal Classical
open PaperI MeasureTheory Finset
namespace PaperII.RateSix

def geo (z : ℝ) : ℝ := (1-(2:ℝ)^(-z))⁻¹

def price (p η : ℝ) : ℝ :=
  (geo (1/(2*(p-1))))^(p-1) * (geo (1/2) * (geo (513/4 - (1+η)*(p-1)) * geo (1/4)))

def factor (z : ℝ) (n : ℕ) : ℝ := ((2:ℝ)^n)^z

def gain (p η : ℝ) (r n : ℕ) := factor (-(1/(2*(p-1)))) r * factor (-η) n

def charge (q : ℝ) (r n : ℕ) := factor (1/2) r * factor q n

def tail (r n t : ℕ) := factor (-1) r * factor (-(513/4)) n * factor (-(1/4)) t

structure Data {κ : Type} [Fintype κ] (vol : κ → ℝ)
    (sel : CoefficientSpace 6 → κ → Prop) (U : Set (CoefficientSpace 6)) (D M V W : ℝ) where
  hU : MeasurableSet U
  hD : 0 ≤ D
  hM : 0 ≤ M
  hV : 1 ≤ V
  hW : 0 ≤ W
  bin : κ → ℕ → ℕ → ℕ → Set (CoefficientSpace 6)
  bound : ∀ j r n t, coefficientMeasure 6 (bin j r n t) ≤
    ENNReal.ofReal (W*V*(vol j)^(-(chi 6 : ℝ)) * tail r n t)
  assign : ∀ F ∈ U, ∃ (a : κ → ℕ) (r n t : ℕ → ℕ),
    let s := (univ : Finset κ).filter (sel F)
    let I := s.image (a : κ → ℕ)
    (∀ z, (((I.filter (fun i => (r : ℕ → ℕ) i = z)).card) : ℝ) ≤ M) ∧
    (∀ i ∈ I, ((s.filter (fun j => a j = i)).card : ℝ) ≤ D * (2:ℝ)^((n : ℕ → ℕ) i)) ∧
    ∀ j ∈ s, F ∈ bin j (r (a j)) (n (a j)) ((t : ℕ → ℕ) (a j))

theorem factor_pos (z : ℝ) (n : ℕ) : 0 < factor z n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem geo_pos {z : ℝ} (hz : 0 < z) : 0 < geo z :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))

theorem price_pos {p η : ℝ} (hp : 1 < p) (hq : (1+η)*(p-1) < 513/4) : 0 < price p η := by
  have h : 0 < 1/(2*(p-1)) := by
    have : 0 < p-1 := by linarith
    positivity
  exact mul_pos (Real.rpow_pos_of_pos (geo_pos h) _)
    (mul_pos (geo_pos (by norm_num)) (mul_pos (geo_pos (by linarith)) (geo_pos (by norm_num))))

#print axioms factor_pos
#print axioms geo_pos
#print axioms price_pos
end PaperII.RateSix
