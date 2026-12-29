import HLParallel
namespace PaperII.Finite11.LU
open PaperII.Finite78.LU



def good (A L U : List ℕ) (p : Equiv.Perm (Fin 363)) (m : ℕ) (j : Fin 363) : Bool :=
  let l := L.getD j.val 0
  let u := U.getD j.val 0
  l % B^j.val == 0 && decide (u < B^(j.val+1)) &&
    l &&& m == l && u &&& m == u && parallel (A.getD (p j).val 0) (short L u)

theorem factor {A L U : List ℕ} {p : Equiv.Perm (Fin 363)} {m : ℕ} 
    (hl : L.length = 363) (hm : ∀ i : Fin 363, digit m i.val ≤ C)
    (hg : ∀ j, good A L U p m j = true) :
    (reduced L : Matrix (Fin 363) (Fin 363) _).BlockTriangular OrderDual.toDual ∧
    (reduced U : Matrix (Fin 363) (Fin 363) _).BlockTriangular id ∧
    (reduced A).submatrix id p = reduced L * reduced U := by
  simp only [good, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hg
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    unfold reduced mat
    rw [lower_slot (hg j).1.1.1.1 (show i.val < j.val from hij),Nat.cast_zero]
  · intro i j hij
    unfold reduced mat
    rw [upper_slot (hg j).1.1.1.2 (show j.val < i.val from hij),Nat.cast_zero]
  · funext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    have hb (i k : Fin 363) : digit (L.getD k.val 0) i.val ≤ C :=
      (digit_mask (hg k).1.1.2 _).trans (hm i)
    have hu (k : Fin 363) : digit (U.getD j.val 0) k.val ≤ C :=
      (digit_mask (hg j).1.2 _).trans (hm k)
    have hmax (r : Fin 363) : digit (short L (U.getD j.val 0)) r.val ≤ 2^84 := by
      rw [short_eq,digit_act (le_refl 363) hl hb hu]
      calc
        _ ≤ 363*(C*C) := by
          simpa using Finset.sum_le_card_nsmul Finset.univ
            (fun k : Fin 363 => digit (L.getD k.val 0) r.val * digit (U.getD j.val 0) k.val)
            (C*C) (fun k _ => Nat.mul_le_mul (hb r k) (hu k))
        _ ≤ 2^84 := by decide
    have h := parallel_eq (hg j).2 hmax i
    rw [short_eq,digit_act (le_refl 363) hl hb hu, Nat.cast_sum] at h
    simpa only [Nat.cast_mul] using h

#print axioms factor
open PaperII.Finite9.Signed (acts parity)
open Equiv
theorem of_factor {n : ℕ} {A : List ℕ} {s r : ℕ} (L U : List ℕ)
    (p : Perm (Fin n)) (l : List (Fin n × Fin n))
    (hf : (reduced L : Matrix (Fin n) (Fin n) _).BlockTriangular OrderDual.toDual ∧
      (reduced U : Matrix (Fin n) (Fin n) _).BlockTriangular id ∧
      (reduced A).submatrix id p = reduced L * reduced U)
    (hs : l.all (fun z => z.1 != z.2) = true)
    (ha : ∀ i, acts l i = p i)
    (hd : (l.length % 2 = 0 ∧ (diagProd n L * diagProd n U)%P = (r*6^s)%P) ∨
      (l.length % 2 = 1 ∧ (diagProd n L * diagProd n U + r*6^s)%P = 0)) :
    (reduced A : Matrix (Fin n) (Fin n) _).det = ((r*6^s : ℕ) : ZMod P) := by
  obtain ⟨hlo,hup,hfac⟩ := hf
  have h := congrArg Matrix.det hfac
  rw [Matrix.det_permute',Matrix.det_mul,Matrix.det_of_lowerTriangular _ hlo,
    Matrix.det_of_upperTriangular hup, ← diagProd_cast, ← diagProd_cast, ← Nat.cast_mul,
    parity p l hs ha,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,Int.cast_pow,Int.cast_neg,
    Int.cast_one,neg_one_pow_eq_pow_mod_two] at h
  rcases hd with ⟨he,hv⟩|⟨he,hv⟩
  · rw [he,pow_zero,one_mul] at h
    exact h.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hv)
  · rw [he,pow_one,neg_one_mul] at h
    have hv' : ((diagProd n L * diagProd n U : ℕ) : ZMod P) + ((r*6^s : ℕ) : ZMod P) = 0 := by
      rw [← Nat.cast_add]
      exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (Nat.dvd_of_mod_eq_zero hv)
    exact neg_injective (h.trans (eq_neg_iff_add_eq_zero.mpr hv'))

#print axioms of_factor

theorem signed {A : List ℕ} {s r : ℕ} (L U : List ℕ) (m : ℕ)
    (p : Perm (Fin 363)) (l : List (Fin 363 × Fin 363))
     (hl : L.length = 363)
    (hm : ∀ i : Fin 363, digit m i.val ≤ C)
    (hg : ∀ j, good A L U p m j = true)
    (hs : l.all (fun z => z.1 != z.2) = true)
    (ha : ∀ i, acts l i = p i)
    (hd : (l.length % 2 = 0 ∧ (diagProd 363 L * diagProd 363 U)%P = (r*6^s)%P) ∨
      (l.length % 2 = 1 ∧ (diagProd 363 L * diagProd 363 U + r*6^s)%P = 0)) :
    (reduced A : Matrix (Fin 363) (Fin 363) _).det = ((r*6^s : ℕ) : ZMod P) := by
  exact @of_factor 363 A s r L U p l (factor hl hm hg) hs ha hd

#print axioms signed
end PaperII.Finite11.LU
