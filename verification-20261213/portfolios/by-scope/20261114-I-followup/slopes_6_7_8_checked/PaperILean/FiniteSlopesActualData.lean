import PaperILean.FiniteSlopesQuadraticCovariance
import PaperILean.FiniteSlopesDetCertificate
import PaperILean.FiniteSlopesHomogenization

namespace PaperI.FiniteSlopes

open DetCertificate Polynomial

abbrev Index := ℕ × ℕ × ℕ

noncomputable def monomialCoeffs : ℕ → ℤ → Coeffs
  | 0, a => [a]
  | j + 1, a => 0 :: monomialCoeffs j a

theorem decode_monomialCoeffs (j : ℕ) (a : ℤ) :
    decode (monomialCoeffs j a) = Polynomial.monomial j a := by
  induction j with
  | zero => simp [monomialCoeffs, decode]
  | succ j ih => simp [monomialCoeffs, decode, ih, X_mul_monomial]

noncomputable def entryCoeffs (row col : Index) : Coeffs :=
  sum ((Quadratic.matchingPowers row col).map fun p =>
    monomialCoeffs p.1 (Quadratic.entryFactor col p))

theorem decode_entryCoeffs (row col : Index) :
    decode (entryCoeffs row col) = Quadratic.univariateEntry row col := by
  rw [Quadratic.univariateEntry_eq_list_sum]
  simp only [entryCoeffs, decode_sum, List.map_map, Function.comp_def, decode_monomialCoeffs]

noncomputable def rowGroup (normal bound : ℕ) : List Index :=
  (List.range (bound + 1)).flatMap fun i => (List.range (bound+1)).map fun j =>
    (normal,i,j)

noncomputable def columnOrder (D : ℕ) : List Index :=
  (List.range D).flatMap fun k =>
    (List.range (k+2)).flatMap fun a => (List.range (k+2-a)).map fun b => (a,b,k+1-a-b)

noncomputable def graphRows (D : ℕ) : List Index :=
  if D = 6 then
    (List.range (D-1)).flatMap fun i =>
      if i = 0 then (List.range (D-1)).map fun j => (1,i,j)
      else if i = D-2 then [(1,i,0)]
      else (List.range (D-2)).map fun j => (1,i,j)
  else rowGroup 1 (D-3) ++ [(1,D-2,0),(1,0,D-2)]

noncomputable def rowOrder (D : ℕ) : List Index :=
  (rowGroup 0 D).drop 1 ++ rowGroup 2 (D-3) ++ graphRows D ++
    ((List.range (D / 2 - 2)).flatMap fun r => rowGroup (r+3) (D-2*(r+3)))

noncomputable def weight (p : Index) : ℕ := 2*p.1+p.2.1+p.2.2

noncomputable def blockRows (D w : ℕ) : List Index := (rowOrder D).filter fun p => weight p == w

noncomputable def blockCols (D w : ℕ) : List Index := (columnOrder D).filter fun p => weight p == w

noncomputable def literalRow (D w i : ℕ) : Index := (blockRows D w).getD i (0,0,0)

noncomputable def literalCol (D w i : ℕ) : Index := (blockCols D w).getD i (0,0,0)

noncomputable def blockSize (D w : ℕ) : ℕ := (blockRows D w).length

noncomputable def blockRow (D w : ℕ) (i : Fin (blockSize D w)) : Index :=
  literalRow D w i.val

noncomputable def blockCol (D w : ℕ) (i : Fin (blockSize D w)) : Index :=
  literalCol D w i.val

/-- The ordered homogeneous matrix in Supplement S1442–1448. Off-weight entries vanish,
so grouping weights in both bases gives this product independently of the full ordering sign. -/
noncomputable def sourceBlock (D w : ℕ) (A B C : ℝ) : ℝ :=
  (Quadratic.normalMatrix (blockRow D w) (blockCol D w) A B C).det

noncomputable def sourceDet (D : ℕ) (A B C : ℝ) : ℝ :=
  ∏ w ∈ Finset.range (2*D), sourceBlock D (w+1) A B C

theorem entry_vanishes_between_weights (row col : Index) (hw : weight row ≠ weight col)
    (A B C : ℝ) : Quadratic.entry row col A B C = 0 := by
  unfold Quadratic.entry
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := Quadratic.mem_connectedPowers.mp hp
  exact (hw (by unfold weight; omega)).elim

theorem sourceBlock_univariate (D w : ℕ) {n : ℕ} (A : Table n) (factor : Coeffs)
    (hn : blockSize D w = n)
    (he : ∀ i j, same (A i j) (entryCoeffs (literalRow D w i.val)
      (literalCol D w j.val)) = true)
    (hdet : (matrix A).det = decode factor) (x : ℝ) :
    sourceBlock D w x 1 1 = Polynomial.eval₂ (Int.castRingHom ℝ) x (decode factor) := by
  subst n
  rw [← hdet]
  change _ = (Polynomial.eval₂RingHom (Int.castRingHom ℝ) x) (matrix A).det
  rw [RingHom.map_det]
  unfold sourceBlock
  congr 1
  ext i j
  have hev := same_sound (he i j)
  rw [decode_entryCoeffs] at hev
  change _ = Polynomial.eval₂ (Int.castRingHom ℝ) x (decode (A i j))
  rw [hev, Quadratic.univariateEntry_eval]
  rfl

theorem sourceBlock_scaling (D w order : ℕ)
    (hx : (∑ l, (blockCol D w l).1) = (∑ k, (blockRow D w k).1) + order)
    (hy : (∑ k, (blockRow D w k).2.1) = (∑ l, (blockCol D w l).2.1) + order)
    (A B C : ℝ) (hB : B ≠ 0) :
    sourceBlock D w A B C = B ^ order * sourceBlock D w (A*C/B^2) 1 1 :=
  Quadratic.det_at_nonzero_mixed (blockRow D w) (blockCol D w) hx hy A B C hB

theorem sourceBlock_scaling_of_check (D w order : ℕ)
    (hx : ((List.finRange (blockSize D w)).map fun l => (blockCol D w l).1).sum =
      ((List.finRange (blockSize D w)).map fun k => (blockRow D w k).1).sum + order)
    (hy : ((List.finRange (blockSize D w)).map fun k => (blockRow D w k).2.1).sum =
      ((List.finRange (blockSize D w)).map fun l => (blockCol D w l).2.1).sum + order)
    (A B C : ℝ) (hB : B ≠ 0) :
    sourceBlock D w A B C = B ^ order * sourceBlock D w (A*C/B^2) 1 1 :=
  sourceBlock_scaling D w order (by simpa only [Fin.sum_univ_def] using hx)
    (by simpa only [Fin.sum_univ_def] using hy) A B C hB

private theorem sourceDet_continuous {α : Type*} [TopologicalSpace α] (D : ℕ)
    {A B C : α → ℝ} (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) :
    Continuous fun v => sourceDet D (A v) (B v) (C v) := by
  unfold sourceDet
  apply continuous_finset_prod
  intro w hw
  unfold sourceBlock
  apply Continuous.matrix_det
  apply continuous_pi fun i => continuous_pi fun j => ?_
  unfold Quadratic.normalMatrix Quadratic.entry
  fun_prop

/-- Source polynomial identity on the sheared graph, including the singular internal
mixed coefficient. The original external mixed coefficient is conditioned and nonzero. -/
theorem sourceDet_shear_of_covariance (D μ : ℕ) (g : ℝ[X])
    (hdet : ∀ A B C : ℝ, B ≠ 0 →
      sourceDet D A B C = B ^ (2*g.natDegree + μ) * g.eval (A*C/B^2))
    (r B E : ℝ) (hB : B ≠ 0) :
    sourceDet D (r/2) (B+r*E) (B*E+(r/2)*E^2) =
      B ^ (2*g.natDegree + μ) * (slopePolynomial g μ).eval (r*E/B) := by
  let f := fun E : ℝ => sourceDet D (r/2) (B+r*E) (B*E+(r/2)*E^2)
  let f' := fun E : ℝ => B ^ (2*g.natDegree + μ) * (slopePolynomial g μ).eval (r*E/B)
  have onRegular (E' : ℝ) (h : B + r * E' ≠ 0) : f E' = f' E' := by
    dsimp [f, f']
    let s := r * E' / B
    have hm : B + r * E' = B * (s + 1) := by dsimp [s]; field_simp; ring
    have hs : s ≠ -1 := by
      intro hz
      apply h
      rw [hm, hz]
      ring
    have hz : (r / 2) * (B * E' + r / 2 * E'^2) / (B + r * E')^2 = slopeRatio s := by
      have h1 : 1 + s ≠ 0 := by intro hz; apply hs; linarith
      rw [slopeRatio, add_comm 1 s]
      have hnum : (r/2) * (B*E'+r/2*E'^2) = B^2 * (s * (s+2)/4) := by
        dsimp [s]
        field_simp
        ring
      rw [hm, hnum, mul_pow]
      have hs1 : s + 1 ≠ 0 := by simpa [add_comm] using h1
      field_simp [hs1, hB]
      ring
    rw [hdet _ _ _ h, hz, eval_slopePolynomial g μ _ hs, hm, mul_pow]
    ring
  change f E = f' E
  by_cases hr : r = 0
  · exact onRegular E (by simpa [hr] using hB)
  have hc : Continuous f := sourceDet_continuous D continuous_const
    (by fun_prop) (by fun_prop)
  have hc' : Continuous f' := by
    dsimp [f']
    apply continuous_const.mul
    exact (slopePolynomial g μ).continuous.comp (by fun_prop)
  apply congrFun (Continuous.ext_on (dense_compl_singleton (-B/r)) hc hc' ?_) E
  intro E' hE'
  apply onRegular
  intro hz
  apply hE'
  apply Set.mem_singleton_iff.mpr
  apply (eq_div_iff hr).mpr
  linarith

end PaperI.FiniteSlopes
