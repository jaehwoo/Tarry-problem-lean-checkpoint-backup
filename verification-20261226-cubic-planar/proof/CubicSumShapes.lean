import PaperILean.FiniteCoarseDyadicShapes
import Mathlib.Tactic

/-! Paper II, II688–697. The dyadic tail estimates are uniform in the
lower cutoff of the coarse mesh. -/
noncomputable section
open PaperI
namespace PaperII.CubicSum

/-- II690. This is the implication from II688, including the endpoint
K = R^(2/3). The coefficient estimate itself is a separate input. -/
theorem shortest {R C K d : ℝ} (hR : 1 ≤ R) (hc : 1 ≤ C) (hd : 0 < d)
    (hk : K ≤ R ^ ((2:ℝ)/3))
    (h : R ≤ C * (K*d⁻¹ + (d⁻¹)^2 + (d⁻¹)^3)) :
    d ≤ 3*C*R^(-(1:ℝ)/3) := by
  let t := R^((1:ℝ)/3)
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ht : 1 ≤ t := Real.one_le_rpow hR (by norm_num)
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h2 : K ≤ t^2 := by
    unfold t
    rw [← Real.rpow_mul_natCast hr.le]
    convert hk using 2
    norm_num
  have h3 : t^3 = R := by
    unfold t
    rw [← Real.rpow_mul_natCast hr.le]
    norm_num
  rw [neg_div, Real.rpow_neg hr.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ ht').mpr
  change d * t ≤ 3 * C
  by_cases hdt : d * t ≤ 1
  · linarith
  have hi : d⁻¹ ≤ t := (inv_le_iff_one_le_mul₀' hd).mpr (le_of_not_ge hdt)
  have hb : R*d ≤ 3*C*t^2 := calc
    _ ≤ C * (K*d⁻¹ + (d⁻¹)^2 + (d⁻¹)^3) * d := mul_le_mul_of_nonneg_right h hd.le
    _ = C * (K + d⁻¹ + (d⁻¹)^2) := by field_simp; ring
    _ ≤ C * (t^2 + t^2 + t^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2
        (hi.trans (by nlinarith))) (pow_le_pow_left₀ (by positivity) hi 2))
          (zero_le_one.trans hc)
    _ = _ := by ring
  apply le_of_mul_le_mul_right _ (pow_pos ht' 2)
  calc
    d * t * t^2 = t^3*d := by ring
    _ = R*d := by rw [h3]
    _ ≤ _ := hb

def factor (a : ℝ) := (1 - ((1:ℝ)/2)^a)⁻¹

theorem factor_pos {a : ℝ} (ha : 0 < a) : 0 < factor a :=
  inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) ha))

/-- Any finite subset of capped dyadic lengths. Shift exponents by the
least index present, so the cutoff need not itself be a power of two. -/
theorem dyadic_sum (s : Finset ℝ) {D a : ℝ} (hD : 0 ≤ D) (ha : 0 < a)
    (hs : ∀ x ∈ s, x ≤ D ∧ ∃ n, x = dyadicLength n) :
    ∑ x ∈ s, x^a ≤ D^a * factor a := by
  classical
  let q := ((1:ℝ)/2)^a
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  by_cases he : s.Nonempty
  · let n (x : ℝ) : ℕ := if hx : x ∈ s then (hs x hx).2.choose else 0
    have hn (x : ℝ) (hx : x ∈ s) : x = dyadicLength (n x) := by
      rw [show n x = (hs x hx).2.choose by simp [n,hx]]
      exact (hs x hx).2.choose_spec
    obtain ⟨x,hx,hmin⟩ := s.exists_min_image n he
    let f (y : ℝ) := n y - n x
    have hf (y : ℝ) (hy : y ∈ s) : n y = n x + f y :=
      (Nat.add_sub_of_le (hmin y hy)).symm
    have hinj : Set.InjOn f ↑s := by
      intro y hy z hz h
      exact (hn y hy).trans ((congrArg dyadicLength
        ((hf y hy).trans ((congrArg (n x + ·) h).trans (hf z hz).symm))).trans (hn z hz).symm)
    have hpow (m : ℕ) : (dyadicLength m)^a = q^m := by
      unfold q dyadicLength
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/2),
        ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2), mul_comm]
    have hxD : q^(n x) ≤ D^a := by
      rw [← hpow]
      exact Real.rpow_le_rpow (dyadicLength_pos _).le ((hn x hx).symm.trans_le (hs x hx).1) ha.le
    calc
      _ ≤ ∑ y ∈ s, D^a * q^(f y) := by
        apply Finset.sum_le_sum
        intro y hy
        calc
          y^a = q^(n y) := (congrArg (fun z : ℝ => z^a) (hn y hy)).trans (hpow _)
          _ = q^(n x) * q^(f y) := by rw [hf y hy, pow_add]
          _ ≤ _ := mul_le_mul_of_nonneg_right hxD (pow_nonneg hq _)
      _ = D^a * ∑ i ∈ s.image f, q^i := by rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ D^a * factor a := mul_le_mul_of_nonneg_left
        (sum_le_hasSum _ (fun i _ => pow_nonneg hq i) (hasSum_geometric_of_lt_one hq hq'))
        (Real.rpow_nonneg hD _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty]
    exact mul_nonneg (Real.rpow_nonneg hD _) (factor_pos ha).le

#print axioms shortest
#print axioms dyadic_sum

def W (p : ℝ) (d : Fin 3 → ℝ) :=
  d 0 ^ (p-18) * d 1 ^ (p-16) * d 2 ^ (p-14)

def totalFactor (p : ℝ) :=
  factor ((p-18)/p) * factor ((p-16)/p) * factor ((p-14)/p)

theorem totalFactor_pos (p : ℝ) (hp : 18 < p) : 0 < totalFactor p := by
  have h : 0 < p := by linarith
  exact mul_pos (mul_pos (factor_pos (div_pos (by linarith) h))
    (factor_pos (div_pos (by linarith) h))) (factor_pos (div_pos (by linarith) h))

theorem weight_root (p : ℝ) {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i) :
    W p d ^ (1/p) = d 0 ^ ((p-18)/p) * d 1 ^ ((p-16)/p) * d 2 ^ ((p-14)/p) := by
  unfold W
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (hd 0).le _)
    (Real.rpow_nonneg (hd 1).le _)) (Real.rpow_nonneg (hd 2).le _),
    Real.mul_rpow (Real.rpow_nonneg (hd 0).le _) (Real.rpow_nonneg (hd 1).le _),
    ← Real.rpow_mul (hd 0).le, ← Real.rpow_mul (hd 1).le, ← Real.rpow_mul (hd 2).le]
  simp only [div_eq_mul_inv, one_mul]

/-- Drop both ordering inequalities in a finite set of triples. -/
theorem box_sum (s : Finset (Fin 3 → ℝ)) (a b c : ℝ)
    (h : ∀ d ∈ s, ∀ i, 0 < d i) :
    ∑ d ∈ s, d 0 ^ a * d 1 ^ b * d 2 ^ c ≤
      (∑ x ∈ s.image (fun d => d 0), x ^ a) *
      (∑ y ∈ s.image (fun d => d 1), y ^ b) *
      (∑ z ∈ s.image (fun d => d 2), z ^ c) := by
  classical
  let X (i : Fin 3) := s.image (fun d => d i)
  let j (d : Fin 3 → ℝ) := (d 0, d 1, d 2)
  let f : ℝ × ℝ × ℝ → ℝ := fun q => q.1 ^ a * q.2.1 ^ b * q.2.2 ^ c
  have hinj : Set.InjOn j ↑s := by
    intro d _ e _ he
    simp only [j, Prod.mk.injEq] at he
    funext i
    fin_cases i
    · exact he.1
    · exact he.2.1
    · exact he.2.2
  have hsub : s.image j ⊆ X 0 ×ˢ (X 1 ×ˢ X 2) := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hq
    have hx (i : Fin 3) : d i ∈ X i := Finset.mem_image_of_mem _ hd
    exact Finset.mem_product.mpr ⟨hx 0, Finset.mem_product.mpr ⟨hx 1,hx 2⟩⟩
  have hpos {x : ℝ} {i : Fin 3} (hx : x ∈ X i) : 0 < x := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact h d hd i
  calc
    _ = ∑ q ∈ s.image j, f q := by rw [Finset.sum_image hinj]
    _ ≤ ∑ q ∈ X 0 ×ˢ (X 1 ×ˢ X 2), f q := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro q hq _
      obtain ⟨hx,hyz⟩ := Finset.mem_product.mp hq
      obtain ⟨hy,hz⟩ := Finset.mem_product.mp hyz
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hpos hx).le _)
        (Real.rpow_nonneg (hpos hy).le _)) (Real.rpow_nonneg (hpos hz).le _)
    _ = _ := by
      simp only [X, f, Finset.sum_product, ← Finset.sum_mul, ← Finset.mul_sum]

/-- II692–697 on any subfamily, with R and the shortest-side cutoff free. -/
theorem shape_sum (p : ℝ) (hp : 18 < p) {L : ℝ} {hL : 0 < L}
    (s : Finset (Fin 3 → ℝ)) (hs : s ⊆ coarseDyadicShapes L hL)
    {D : ℝ} (hD : 0 ≤ D) (hsmall : ∀ d ∈ s, d 0 ≤ D) :
    ∑ d ∈ s, W p d ^ (1/p) ≤ totalFactor p * D^((p-18)/p) := by
  have hf : 0 < p := by linarith
  have ha : 0 < (p-18)/p := div_pos (by linarith) hf
  have hb : 0 < (p-16)/p := div_pos (by linarith) hf
  have hc : 0 < (p-14)/p := div_pos (by linarith) hf
  have h d (hd : d ∈ s) i :=
    ((mem_coarseDyadicShapes_iff L hL d).mp (hs hd)).2.2 i
  have hdpos d (hd : d ∈ s) i := hL.trans_le (h d hd i).1
  let X (i : Fin 3) := s.image (fun d => d i)
  have hpos {i : Fin 3} {x : ℝ} (hx : x ∈ X i) : 0 < x := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact hdpos d hd i
  have hn (i : Fin 3) (a : ℝ) : 0 ≤ ∑ x ∈ X i, x ^ a :=
    Finset.sum_nonneg (fun _ hx => Real.rpow_nonneg (hpos hx).le _)
  have hx (i : Fin 3) (a : ℝ) (h' : 0 < a) : ∑ x ∈ X i, x ^ a ≤ factor a := by
    rw [← one_mul (factor a), ← Real.one_rpow a]
    apply dyadic_sum _ zero_le_one h'
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨n,he⟩ := (h d hd i).2
    exact ⟨he.trans_le (dyadicLength_le_one n), n, he⟩
  have h0 : ∑ x ∈ X 0, x ^ ((p-18)/p) ≤ D^((p-18)/p) * factor ((p-18)/p) := by
    apply dyadic_sum _ hD ha
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨hsmall d hd,(h d hd 0).2⟩
  calc
    _ = ∑ d ∈ s, d 0 ^ ((p-18)/p) * d 1 ^ ((p-16)/p) * d 2 ^ ((p-14)/p) :=
      Finset.sum_congr rfl (fun d hd => weight_root _ (hdpos d hd))
    _ ≤ _ := box_sum _ _ _ _ hdpos
    _ ≤ D^((p-18)/p) * factor ((p-18)/p) * factor ((p-16)/p) * factor ((p-14)/p) :=
      mul_le_mul (mul_le_mul h0 (hx 1 _ hb) (hn 1 _) ((hn 0 _).trans h0))
        (hx 2 _ hc) (hn 2 _) (mul_nonneg ((hn 0 _).trans h0) (factor_pos hb).le)
    _ = _ := by unfold totalFactor; ring

theorem decay (p C R : ℝ) (hR : 0 < R) (hC : 0 ≤ C) :
    (C * R^(-(1:ℝ)/3)) ^ ((p-18)/p) =
      C^((p-18)/p) * R^(-(p-18)/(3*p)) := by
  rw [Real.mul_rpow hC (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  congr 2
  ring

#print axioms shape_sum
#print axioms decay
end PaperII.CubicSum
