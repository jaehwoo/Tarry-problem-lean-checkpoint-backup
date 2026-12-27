import HEScaleDomains

/-! II1578–1590. Row sums, full determinants modulo 1000033 (up to row-order
sign), and printed minima for the lifted, fixed degree-nine rows. -/
namespace PaperII.Finite9

def entry : ℕ → Finite78.LedgerEntry
  | 1 => ⟨60, 480, 945, 204554, 867⟩
  | 2 => ⟨121, 364, 765, 842262, 867⟩
  | 3 => ⟨495, 154, 448, 904926, 711⟩
  | 4 => ⟨205, 281, 680, 328461, 811⟩
  | 5 => ⟨216, 151, 839, 388834, 611⟩
  | 6 => ⟨200, 141, 1144, 404703, 637⟩
  | 7 => ⟨294, 154, 652, 760221, 533⟩
  | 8 => ⟨165, 179, 866, 840758, 637⟩
  | 9 => ⟨276, 129, 719, 628799, 576⟩
  | 10 => ⟨165, 825, 240, 301531, 570⟩
  | 11 => ⟨165, 825, 240, 301531, 558⟩
  | 12 => ⟨154, 495, 448, 904926, 714⟩
  | 13 => ⟨154, 495, 448, 904926, 708⟩
  | 14 => ⟨154, 346, 565, 833975, 746⟩
  | 15 => ⟨154, 448, 495, 187569, 711⟩
  | 16 => ⟨114, 399, 717, 693954, 626⟩
  | 17 => ⟨165, 240, 825, 698502, 570⟩
  | 18 => ⟨165, 240, 825, 698502, 570⟩
  | 19 => ⟨154, 301, 643, 432834, 526⟩
  | 20 => ⟨182, 251, 835, 531495, 518⟩
  | 21 => ⟨294, 154, 652, 760221, 533⟩
  | 22 => ⟨202, 165, 785, 422553, 614⟩
  | _ => ⟨0, 0, 0, 0, 0⟩

def rx (i : ℕ) : ℕ := (entry i).x
def ry (i : ℕ) : ℕ := (entry i).y
def rz (i : ℕ) : ℕ := (entry i).z
def residue (i : ℕ) : ℕ := (entry i).res
def minimumTail (i : ℕ) : ℕ := (entry i).tailPower
def sums (i : ℕ) : Fin 3 → ℕ := ![rx i, ry i, rz i]

noncomputable def price (i : ℕ) (x y z : ℝ) : ℝ :=
  Finite78.exponent 9 (Finite78.samples i) (sums i) (Finite78.costs i x y z)

theorem chi_nine : PaperI.chi 9 = 495 := by decide

#print axioms chi_nine
end PaperII.Finite9
