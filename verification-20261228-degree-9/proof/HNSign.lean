import HELink
/-! Signed reduction in the displayed order. Each checked transposition
list acts on the columns from right to left. -/
namespace PaperII.Finite9.Signed
open PaperII.Finite78.LU
open Equiv
variable {n : ℕ}

def acts : List (Fin n × Fin n) → Fin n → Fin n
  | [], i => i
  | (a,b)::t,i =>
    let j := acts t i
    if j = a then b else if j = b then a else j

def swaps (l : List (Fin n × Fin n)) : List (Perm (Fin n)) :=
  l.map fun z => swap z.1 z.2

theorem action (l : List (Fin n × Fin n)) (i : Fin n) :
    (swaps l).prod i = acts l i := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rcases z with ⟨a,b⟩
    change ((swap a b :: swaps l).prod) i = _
    rw [List.prod_cons,Perm.mul_apply,ih]
    rfl

theorem parity (p : Perm (Fin n)) (l : List (Fin n × Fin n))
    (h : l.all (fun z => z.1 != z.2) = true)
    (ha : ∀ i, acts l i = p i) :
    Perm.sign p = (-1)^l.length := by
  have he : p = (swaps l).prod := Equiv.ext fun i => (ha i).symm.trans (action l i).symm
  have hs : ∀ g ∈ swaps l, Perm.IsSwap g := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hg
    exact ⟨z.1,z.2,bne_iff_ne.mp (List.all_eq_true.mp h z hz),rfl⟩
  rw [he,Perm.sign_prod_list_swap hs]
  simp only [swaps,List.length_map]

theorem signed {A : List ℕ} {s r : ℕ} (L U : List ℕ) (m : ℕ)
    (p : Perm (Fin n)) (l : List (Fin n × Fin n))
    (hn : n ≤ 164) (hl : L.length = n)
    (hm : ∀ i : Fin n, digit m i.val ≤ C)
    (hg : ∀ j, good A L U p m j = true)
    (hs : l.all (fun z => z.1 != z.2) = true)
    (ha : ∀ i, acts l i = p i)
    (hd : (l.length % 2 = 0 ∧ (diagProd n L * diagProd n U)%P = (r*6^s)%P) ∨
      (l.length % 2 = 1 ∧ (diagProd n L * diagProd n U + r*6^s)%P = 0)) :
    (reduced A : Matrix (Fin n) (Fin n) _).det = ((r*6^s : ℕ) : ZMod P) := by
  obtain ⟨hlo,hup,hfac⟩ := factor hn hl hm hg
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

#print axioms action
#print axioms parity
#print axioms signed
end PaperII.Finite9.Signed
