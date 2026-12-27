import HEFactor

/-! II1457 and II1470. The certificate checks triangular factors in pivot
order. Only the unavoidable permutation sign is suppressed. -/
namespace PaperII.Finite78.LU

def diagProd (n : ℕ) (X : List ℕ) : ℕ :=
  ((List.finRange n).map (fun i => mat X i i)).prod

theorem diagProd_cast {n : ℕ} (X : List ℕ) :
    (diagProd n X : ZMod P) = ∏ i : Fin n, reduced X i i := by
  rw [diagProd, ← Fin.prod_univ_def, Nat.cast_prod]
  rfl

def Verified (n : ℕ) (A : List ℕ) (s r : ℕ) : Prop :=
  0 < r ∧ r < P ∧ (r*6^s)%P ≠ 0 ∧
    ((reduced A : Matrix (Fin n) (Fin n) _).det = ((r*6^s : ℕ) : ZMod P) ∨
     (reduced A : Matrix (Fin n) (Fin n) _).det = -((r*6^s : ℕ) : ZMod P))

private theorem sign_eq {a d t : ZMod P} {u : ℤˣ} (he : (u : ℤ) * a = d)
    (hd : d = t ∨ d = -t) : a = t ∨ a = -t := by
  rcases Int.units_eq_one_or u with h|h
  · simp [h] at he
    exact he ▸ hd
  · simp [h] at he
    rcases hd with hd|hd
    · exact Or.inr ((neg_neg _).symm.trans (congrArg Neg.neg (he.trans hd)))
    · exact Or.inl (neg_inj.mp (he.trans hd))

theorem certify {n : ℕ} {A : List ℕ} {s r : ℕ} (L U : List ℕ) (m : ℕ)
    (p : Equiv.Perm (Fin n)) (hn : n ≤ 164) (hl : L.length = n)
    (hm : ∀ i : Fin n, digit m i.val ≤ C)
    (hg : ∀ j, good A L U p m j = true)
    (hp : 0 < r ∧ r < P ∧ (r*6^s)%P ≠ 0)
    (hd : (diagProd n L * diagProd n U)%P = (r*6^s)%P ∨
          (diagProd n L * diagProd n U + r*6^s)%P = 0) : Verified n A s r := by
  refine ⟨hp.1,hp.2.1,hp.2.2,?_⟩
  obtain ⟨hlo,hup,hfac⟩ := factor hn hl hm hg
  have h := congrArg Matrix.det hfac
  rw [Matrix.det_permute',Matrix.det_mul,Matrix.det_of_lowerTriangular _ hlo,
    Matrix.det_of_upperTriangular hup, ← diagProd_cast, ← diagProd_cast, ← Nat.cast_mul] at h
  apply sign_eq h
  rcases hd with hd|hd
  · exact Or.inl ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hd)
  · right
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add]
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (Nat.dvd_of_mod_eq_zero hd)

#print axioms diagProd_cast
#print axioms sign_eq
#print axioms certify
end PaperII.Finite78.LU

