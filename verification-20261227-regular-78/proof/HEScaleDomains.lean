import HEScaleData

/-! I1927–1989, II1459–1464 and II1481–1501. Use x, y, z for the
ordered logarithms on each row. Unused coordinates are padded by zero.
The nonnegative slack d may be chosen uniformly for all affine inequalities.
Case 9 keeps the original logarithm of u, and case 22 uses the enlarged
(T,W) region. Each additional sample costs n. -/
noncomputable section
namespace PaperII.Finite78

def window (d t : ℝ) : Prop := -d ≤ t ∧ t ≤ 1+d

def enlarged (i : ℕ) (d x y z : ℝ) : Prop :=
  match i with
  | 1 | 3 | 5 | 10 => x = 0 ∧ y = 0 ∧ z = 0
  | 2 | 4 | 6 | 7 | 12 => window d x ∧ y = 0 ∧ z = 0
  | 8 | 22 => window d x ∧ window d y ∧ z = 0
  | 9 => -1-d ≤ x ∧ x ≤ d ∧ window d y ∧ -x-y ≤ d ∧ z = 0
  | 11 | 13 => 1-d ≤ x ∧ x ≤ 2+d ∧ y = 0 ∧ z = 0
  | 14 => window d x ∧ 1-d ≤ y ∧ y ≤ 2+d ∧ -x-y ≤ -2+d ∧ z = 0
  | 15 => window d x ∧ window d y ∧ x+y ≤ 1+d ∧ z = 0
  | 16 | 19 => window d x ∧ window d y ∧ -x-y ≤ -1+d ∧ z = 0
  | 17 => window d x ∧ window d y ∧ window d z ∧ x+y ≤ 1+d ∧ y+z ≤ 1+d ∧ -x+z ≤ d
  | 18 => window d x ∧ window d y ∧ window d z ∧ x+y ≤ 1+d ∧ y+z ≤ 1+d ∧ x-z ≤ d
  | 20 => window d x ∧ window d y ∧ window d z ∧ -x-y ≤ -1+d ∧ -y-z ≤ -1+d
  | 21 => window d x ∧ window d y ∧ window d z ∧ x+y ≤ 1+d ∧ -y-z ≤ -1+d
  | _ => False

def region (i : ℕ) (x y z : ℝ) : Prop := enlarged i 0 x y z

structure ScaleRow where
  ax : ℝ
  ay : ℝ
  az : ℝ
  n : ℝ

def costs (i : ℕ) (x y z : ℝ) : ScaleRow :=
  match i with
  | 1  => ⟨2, 1, 0, 6⟩
  | 2  => ⟨2+x, 1+x, x, 6+3*x⟩
  | 3  => ⟨2, 2, 1, 6⟩
  | 4  => ⟨2+x, 2, 1, 6+3*x⟩
  | 5  => ⟨1, 1, 0, 3⟩
  | 6  => ⟨1+x, 1, 0, 3+3*x⟩
  | 7  => ⟨1, 1+x, x, 3+3*x⟩
  | 8  => ⟨1+x+y, 1+y, y, 3+3*x+3*y⟩
  | 9  => ⟨1+x+y, 1+y, y, 3+3*y⟩
  | 10 => ⟨1, 0, 1, 5⟩
  | 11 => ⟨1, 0, 1, 1+4*x⟩
  | 12 => ⟨2, x, 1, 5⟩
  | 13 => ⟨2, x, 1, 3+2*x⟩
  | 14 => ⟨x+y, y, 1, -2+3*x+4*y⟩
  | 15 => ⟨2, 1, y, 4+2*x+y⟩
  | 16 => ⟨1+x+y, x+y, y, 2+4*x+3*y⟩
  | 17 => ⟨1+x, 1, x, 2+2*x+2*y+z⟩
  | 18 => ⟨1+z, 1, z, 2+x+2*y+2*z⟩
  | 19 => ⟨1+x, 1, 1-y, 3+3*x⟩
  | 20 => ⟨x+y+z, y+z, z, 3*x+3*y+3*z⟩
  | 21 => ⟨1, 1+z, z, 1+2*x+2*y+3*z⟩
  | 22 => ⟨1+x, 1+y, y, 3+3*y⟩
  | _  => ⟨0, 0, 0, 0⟩

/-- II1461. Subtraction takes place in the reals, including when Rᵢ > χₖ. -/
def exponent (k m : ℕ) (R : Fin 3 → ℕ) (v : ScaleRow) : ℝ :=
  ((PaperI.chi k : ℝ) - R 0) * v.ax + ((PaperI.chi k : ℝ) - R 1) * v.ay +
    ((PaperI.chi k : ℝ) - R 2) * v.az - ((m : ℝ) - 1) * v.n

def price (k i : ℕ) (x y z : ℝ) : ℝ :=
  exponent k (samples i) (sums k i) (costs i x y z)

def Tight (k i : ℕ) : Prop :=
  (∀ d x y z : ℝ, 0 ≤ d → enlarged i d x y z →
    (minimumTail k i : ℝ) - 4096*d ≤ price k i x y z) ∧
  (∃ x y z : ℝ, region i x y z ∧ price k i x y z = minimumTail k i)

end PaperII.Finite78
