import HEVerified

/-! II1455–1457 and II1470. Recover the determinant over the rationals by
undoing the column factors. The sign of the residue depends on the ordering. -/
namespace PaperII.Finite78.LU

def modResidue (q : ℚ) (r : ℕ) : Prop :=
  q ≠ 0 ∧ 0 < r ∧ r < 1000033 ∧ ∃ z : ℤ, ∃ s : ℕ, q * (6:ℚ)^s = z ∧
    ((z : ZMod 1000033) = (r:ZMod 1000033) * 6^s ∨
     (z : ZMod 1000033) = -((r:ZMod 1000033) * 6^s))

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
    {deg : Fin n → ℕ} (hc : Verified n A s r) (hs : ∑ j, deg j = s)
    (he : ∀ i j, M i j * 6^(deg j) = (mat A : Matrix (Fin n) (Fin n) ℕ) i j) :
    modResidue M.det r := by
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
  obtain ⟨hr,hp,hn,hv⟩ := hc
  rw [← hm] at hv
  refine ⟨?_,hr,hp,z,s,hz,?_⟩
  · intro h
    rw [h,zero_mul] at hz
    have hz' : z = 0 := Int.cast_eq_zero.mp hz.symm
    rw [hz',Int.cast_zero] at hv
    apply hn
    apply Nat.mod_eq_zero_of_dvd
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
    rcases hv with hv|hv
    · exact hv.symm
    · exact neg_eq_zero.mp hv.symm
  · simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hv
    exact hv

#print axioms cast_det
#print axioms link
end PaperII.Finite78.LU

