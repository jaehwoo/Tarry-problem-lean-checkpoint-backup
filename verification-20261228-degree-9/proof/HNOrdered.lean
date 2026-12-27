import HNSign
import HENumerator
namespace PaperII.Finite9.Signed
open PaperII.Finite78.LU

def Ordered (q : ℚ) (s r : ℕ) : Prop :=
  ∃ z : ℤ, q * (6:ℚ)^s = z ∧ (z : ZMod P) = (r:ZMod P) * 6^s

private theorem cast_det {n : ℕ} (A : List ℕ) (R : Type) [CommRing R] :
    ((Matrix.det (fun i j : Fin n => (mat A i j : ℤ)) : ℤ) : R) =
      Matrix.det (fun i j : Fin n => (mat A i j : R)) := by
  let Z : Matrix (Fin n) (Fin n) ℤ := fun i j => mat A i j
  change (Int.castRingHom R) Z.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change (((mat A i j : ℕ) : ℤ) : R) = (mat A i j : R)
  rw [Int.cast_natCast]

theorem link {n : ℕ} {A : List ℕ} {s r : ℕ} {M : Matrix (Fin n) (Fin n) ℚ}
    {deg : Fin n → ℕ} (hc : (reduced A : Matrix (Fin n) (Fin n) _).det = ((r*6^s : ℕ) : ZMod P)) (hs : ∑ j, deg j = s)
    (he : ∀ i j, M i j * 6^(deg j) = (mat A : Matrix (Fin n) (Fin n) ℕ) i j) :
    Ordered M.det s r := by
  let z := Matrix.det (fun i j : Fin n => (mat A i j : ℤ))
  have hz : M.det * 6^s = (z : ℚ) := by
    have h : Matrix.of (fun i j => (6:ℚ)^(deg j) * M i j) =
        (fun i j : Fin n => (mat A i j : ℚ)) := by
      ext i j
      rw [Matrix.of_apply, mul_comm]
      exact he i j
    rw [show (z : ℚ) = _ from cast_det (n := n) A ℚ, ← h,
      Matrix.det_mul_row, Finset.prod_pow_eq_pow_sum, hs, mul_comm]
  have hm : (z : ZMod P) = (reduced A : Matrix (Fin n) (Fin n) _).det :=
    cast_det (n := n) A (ZMod P)
  refine ⟨z,hz,?_⟩
  rw [hm,hc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem multiply {q q' : ℚ} {a b r s t : ℕ} (ha : Ordered q s a) (hb : Ordered q' t b)
    (hm : a*b % P = r) (hr : r < P) : Ordered (q*q') (s+t) r := by
  obtain ⟨u,hu,heu⟩ := ha
  obtain ⟨v,hv,hev⟩ := hb
  refine ⟨u*v,?_,?_⟩
  · rw [pow_add,mul_mul_mul_comm,hu,hv,Int.cast_mul]
  · have he : (a : ZMod P) * b = r := by
      rw [← Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.trans (Nat.mod_eq_of_lt hr).symm)
    rw [Int.cast_mul,heu,hev,mul_mul_mul_comm,he,pow_add]

theorem numerator {q : ℚ} {s r : ℕ} (h : Ordered q s r) :
    (q.num : ZMod P) = (r:ZMod P) * q.den := by
  have six : IsUnit (6 : ZMod P) := by
    have hh := (ZMod.isUnit_iff_coprime 6 P).mpr (by decide)
    simpa only [Nat.cast_ofNat] using hh
  obtain ⟨z,he,hz⟩ := h
  have hi : q.num * (6 : ℤ)^s = z * q.den := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,Int.cast_natCast,
      ← Rat.mul_den_eq_num, ← he, mul_right_comm]
  have hm := congrArg (Int.cast : ℤ → ZMod P) hi
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_mul,Int.cast_natCast] at hm
  apply (six.pow s).mul_right_cancel
  rw [hm,hz,mul_right_comm]

#print axioms cast_det
#print axioms link
#print axioms multiply
#print axioms numerator
end PaperII.Finite9.Signed
