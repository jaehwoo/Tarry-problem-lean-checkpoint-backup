import HEScaleDomains

/-! II1592 onward. Row sums, residues in the supplied order modulo 1000033,
and minimum exponents of the degree-ten complete minors. -/
namespace PaperII.Finite10

def entry : ℕ → Finite78.LedgerEntry
  | 1 => ⟨94, 697, 1354, 55973, 1242⟩
  | 2 => ⟨194, 442, 1011, 317389, 1303⟩
  | 3 => ⟨715, 295, 310, 860374, 1227⟩
  | 4 => ⟨306, 403, 754, 337710, 1391⟩
  | 5 => ⟨121, 309, 1121, 198054, 988⟩
  | 6 => ⟨295, 211, 1639, 746734, 912⟩
  | 7 => ⟨292, 295, 736, 480255, 834⟩
  | 8 => ⟨232, 238, 1080, 700572, 951⟩
  | 9 => ⟨366, 202, 817, 14588, 853⟩
  | 10 => ⟨319, 1111, 174, 453491, 922⟩
  | 11 => ⟨319, 1111, 174, 453491, 910⟩
  | 12 => ⟨295, 715, 310, 139659, 1230⟩
  | 13 => ⟨295, 715, 310, 139659, 1224⟩
  | 14 => ⟨293, 413, 547, 192676, 1299⟩
  | 15 => ⟨295, 310, 715, 689411, 1227⟩
  | 16 => ⟨178, 516, 911, 466162, 1067⟩
  | 17 => ⟨319, 174, 1111, 546542, 922⟩
  | 18 => ⟨319, 174, 1111, 546542, 922⟩
  | 19 => ⟨295, 307, 719, 409212, 819⟩
  | 20 => ⟨253, 339, 1092, 71314, 832⟩
  | 21 => ⟨292, 295, 736, 480255, 834⟩
  | 22 => ⟨297, 217, 927, 481883, 907⟩
  | _ => ⟨0, 0, 0, 0, 0⟩

def rx (i : ℕ) : ℕ := (entry i).x
def ry (i : ℕ) : ℕ := (entry i).y
def rz (i : ℕ) : ℕ := (entry i).z
def residue (i : ℕ) : ℕ := (entry i).res
def minimumTail (i : ℕ) : ℕ := (entry i).tailPower
def sums (i : ℕ) : Fin 3 → ℕ := ![rx i, ry i, rz i]

noncomputable def price (i : ℕ) (x y z : ℝ) : ℝ :=
  Finite78.exponent 10 (Finite78.samples i) (sums i) (Finite78.costs i x y z)

theorem chi_ten : PaperI.chi 10 = 715 := by decide

#print axioms chi_ten
end PaperII.Finite10
