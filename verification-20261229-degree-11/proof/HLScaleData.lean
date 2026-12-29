import HEScaleDomains

/-! II1592 onward. Row sums, residues in the supplied order modulo 1000033,
and minimum exponents of the degree-eleven complete minors. -/
namespace PaperII.Finite11

def entry : ℕ → Finite78.LedgerEntry
  | 1 => ⟨140, 980, 1883, 958196, 1725⟩
  | 2 => ⟨280, 622, 1412, 123149, 1809⟩
  | 3 => ⟨1001, 420, 437, 326937, 1708⟩
  | 4 => ⟨435, 572, 1047, 262, 1932⟩
  | 5 => ⟨177, 440, 1562, 187378, 1373⟩
  | 6 => ⟨420, 304, 2279, 857485, 1266⟩
  | 7 => ⟨419, 420, 1020, 6284, 1154⟩
  | 8 => ⟨330, 344, 1503, 302136, 1319⟩
  | 9 => ⟨514, 293, 1141, 390167, 1186⟩
  | 10 => ⟨452, 1550, 245, 461952, 1290⟩
  | 11 => ⟨452, 1550, 245, 461952, 1278⟩
  | 12 => ⟨420, 1001, 437, 673096, 1711⟩
  | 13 => ⟨420, 1001, 437, 326937, 1705⟩
  | 14 => ⟨416, 583, 767, 315683, 1807⟩
  | 15 => ⟨420, 437, 1001, 573780, 1708⟩
  | 16 => ⟨257, 728, 1268, 618404, 1484⟩
  | 17 => ⟨452, 245, 1550, 538081, 1290⟩
  | 18 => ⟨452, 245, 1550, 538081, 1290⟩
  | 19 => ⟨420, 434, 1004, 994638, 1139⟩
  | 20 => ⟨361, 481, 1522, 732361, 1154⟩
  | 21 => ⟨419, 420, 1020, 6284, 1154⟩
  | 22 => ⟨424, 313, 1285, 396672, 1256⟩
  | _ => ⟨0, 0, 0, 0, 0⟩

def rx (i : ℕ) : ℕ := (entry i).x
def ry (i : ℕ) : ℕ := (entry i).y
def rz (i : ℕ) : ℕ := (entry i).z
def residue (i : ℕ) : ℕ := (entry i).res
def minimumTail (i : ℕ) : ℕ := (entry i).tailPower
def sums (i : ℕ) : Fin 3 → ℕ := ![rx i, ry i, rz i]

noncomputable def price (i : ℕ) (x y z : ℝ) : ℝ :=
  Finite78.exponent 11 (Finite78.samples i) (sums i) (Finite78.costs i x y z)

theorem chi_eleven : PaperI.chi 11 = 1001 := by decide

#print axioms chi_eleven
end PaperII.Finite11
