import HELink

/-! II1457 and II1470. Interpretation with the reduced numerator and
denominator of the rational determinant. Only 2 and 3 can divide the
denominator, and 6 is invertible modulo 1000033. -/
namespace PaperII.Finite78.LU

variable {q : ℚ} {r : ℕ}

theorem modResidue.den_dvd (h : modResidue q r) : ∃ s : ℕ, q.den ∣ 6^s := by
  obtain ⟨_,_,_,z,s,he,_⟩ := h
  refine ⟨s,?_⟩
  have hd : q = Rat.divInt z ((6^s : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]
    exact (eq_div_iff (by positivity)).mpr he
  rw [hd, ← Int.natCast_dvd_natCast]
  exact Rat.den_dvd _ _

private theorem sixUnit : IsUnit (6 : ZMod 1000033) := by
  have h := (ZMod.isUnit_iff_coprime 6 1000033).mpr (by decide)
  simpa only [Nat.cast_ofNat] using h

theorem modResidue.canonical (h : modResidue q r) :
    IsUnit (q.den : ZMod 1000033) ∧
      ((q.num : ZMod 1000033) = (r : ZMod 1000033) * q.den ∨
       (q.num : ZMod 1000033) = -((r : ZMod 1000033) * q.den)) := by
  constructor
  · obtain ⟨s,hs⟩ := h.den_dvd
    have hd : (q.den : ZMod 1000033) ∣ ((6^s : ℕ) : ZMod 1000033) := Nat.cast_dvd_cast hs
    rw [Nat.cast_pow,Nat.cast_ofNat] at hd
    obtain ⟨x,hx⟩ := hd
    have hu := sixUnit.pow s
    rw [hx] at hu
    exact isUnit_of_mul_isUnit_left hu
  · obtain ⟨_,_,_,z,s,he,hz⟩ := h
    have hi : q.num * (6 : ℤ)^s = z * q.den := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,Int.cast_natCast,
        ← Rat.mul_den_eq_num, ← he, mul_right_comm]
    have hm := congrArg (Int.cast : ℤ → ZMod 1000033) hi
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,Int.cast_natCast] at hm
    rcases hz with hz|hz
    · left
      apply (sixUnit.pow s).mul_right_cancel
      rw [hm,hz,mul_right_comm]
    · right
      apply (sixUnit.pow s).mul_right_cancel
      rw [hm,hz,neg_mul,neg_mul,mul_right_comm]

theorem modResidue.num_ne_zero (h : modResidue q r) : (q.num : ZMod 1000033) ≠ 0 := by
  obtain ⟨hd,he⟩ := h.canonical
  have hr : (r : ZMod 1000033) ≠ 0 := by
    intro hz
    have hm := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    rw [Nat.mod_eq_of_lt h.2.2.1] at hm
    exact h.2.1.ne' hm
  intro hz
  rw [hz] at he
  apply hr
  apply hd.mul_right_cancel
  rw [zero_mul]
  exact he.elim Eq.symm (fun he => neg_eq_zero.mp he.symm)

#print axioms modResidue.den_dvd
#print axioms sixUnit
#print axioms modResidue.canonical
#print axioms modResidue.num_ne_zero
end PaperII.Finite78.LU

