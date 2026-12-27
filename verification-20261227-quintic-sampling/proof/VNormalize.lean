import VTranslation
import VMinor
import VChartCost

/-! II1106–1152. The comparison hypotheses are on actual normalized
coordinates, with independent translations allowed on the L rows.
The determinant threshold and sample count are conclusions. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.VChart

def Table := ∀ c : Cert, |(minorMatrix c (modelStates c)).det| = expected c

def Stable (K : ℕ) : Prop :=
  ∀ P : ℝ, 2 ≤ P → ∀ (c : Cert) (h : Fin c.m → Gp),
    (∀ i j, |h i j - modelStates c i j| ≤ P^(-(K:ℝ))) →
    P^(-(K:ℝ)) ≤ |(minorMatrix c h).det|

theorem stable_of_table (ht : Table) : ∃ K : ℕ, Stable K := by
  obtain ⟨K,h⟩ := model_neighborhood_from_table ht
  exact ⟨K,fun P hp c a ha => (h P hp c a ha).2⟩

def LinearAgreement (c : Cert) (p g : Fin c.m → Gp) : Prop :=
  p = g ∨ (c = .L4 ∨ c = .L5) ∧
    ∀ i, p i 0 = g i 0 ∧ p i 1 = g i 1 ∧ p i 3 = g i 3

def Normal (r : Row) (K : ℕ) (P A H V W : ℝ) (p : Fin r.cert.m → Gp) : Prop :=
  ∃ (s : Fin 3 → ℝ) (h : Fin r.cert.m → Gp),
    (∀ i, TwoSidedPowerBound P A (s i)) ∧
    (∀ i j, |h i j - modelStates r.cert i j| ≤ P^(-(K:ℝ))) ∧
    LinearAgreement r.cert p (fun i =>
      diagonalState ![r.sx H V W,r.sy H W,r.sz H W] (diagonalState s (h i)))

theorem gain_pos (r : Row) {H V W : ℝ} (h : 0 < H) (v : 0 < V) (w : 0 < W) :
    0 < r.gain H V W := by
  cases r <;> simp only [Row.gain] <;> positivity

attribute [local irreducible] minorMatrix literalRows inputEquiv inputIndex

theorem equal_det {c : Cert} {p g : Fin c.m → Gp} (he : LinearAgreement c p g) :
    (minorMatrix c p).det = (minorMatrix c g).det := by
  rcases he with rfl|⟨hc,hl⟩
  · rfl
  exact linear_translation hc _ _ hl

theorem pass_scale (r : Row) {H V W : ℝ} (hH : 0 < H) (hV : 0 < V) (hW : 0 < W)
    (p z : Fin r.cert.m → Gp) (b : ℝ)
    (hp : LinearAgreement r.cert p (fun i =>
       diagonalState ![r.sx H V W,r.sy H W,r.sz H W] (z i)))
    (hl : b ≤ |(minorMatrix r.cert z).det|) :
    r.gain H V W * b ≤ |(minorMatrix r.cert p).det| := by
  obtain ⟨hx,hy,hz,_⟩ := r.scale_pos hH hV hW
  rw [equal_det hp,character r.cert hx.ne' hy.ne' hz.ne' z,r.factor_scale hH hV hW,
    abs_mul,abs_of_pos (gain_pos r hH hV hW)]
  exact mul_le_mul_of_nonneg_left hl (gain_pos r hH hV hW).le

theorem normal_det {K : ℕ} (st : Stable K) (r : Row) {P A H V W : ℝ}
    (hP : 2 ≤ P) (hA : 0 ≤ A) (hH : 0 < H) (hV : 0 < V) (hW : 0 < W)
    {p : Fin r.cert.m → Gp} (hp : Normal r K P A H V W p) :
    r.gain H V W / P^(202*A + K) ≤ |(minorMatrix r.cert p).det| := by
  obtain ⟨s,h,hs,hh,hp⟩ := hp
  have hP0 : 0 < P := by linarith
  have h0 := minorMatrix_diagonal_lower r.cert h P A _ (by linarith) hA
    (Real.rpow_nonneg hP0.le _) s hs (st P hP r.cert h hh)
  have hv : r.gain H V W / P^(202*A + K) =
      r.gain H V W * (P^(-(202*A)) * P^(-(K:ℝ))) := by
    rw [div_eq_mul_inv,← Real.rpow_neg hP0.le,neg_add,Real.rpow_add hP0]
  rw [hv]
  exact pass_scale r hH hV hW p
    (fun t : Fin (sampleCount r.cert) => diagonalState s (h t)) _ hp h0

theorem normal_minor {K e : ℕ} (st : Stable K) (r : Row) {P Q A H V W : ℝ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hA : 0 ≤ A) (he : 202*A + K ≤ (e:ℝ))
    (hH : 0 < H) (hV : 0 < V) (hW : 0 < W) {p : Fin r.cert.m → Gp}
    (hp : Normal r K P A H V W p) :
    Minor 5 (r.gain H V W / Q^e) (asTuple r.cert p) := by
  apply minor_of_det
  refine le_trans ?_ (normal_det st r hP hA hH hV hW hp)
  apply div_le_div_of_nonneg_left (gain_pos r hH hV hW).le
    (Real.rpow_pos_of_pos (by linarith) _)
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ P) he).trans ?_
  rw [Real.rpow_natCast]
  exact pow_le_pow_left₀ (by linarith) hQ _

#print axioms stable_of_table
#print axioms pass_scale
#print axioms normal_det
#print axioms normal_minor
#print axioms equal_det
#print axioms gain_pos
end PaperII.VChart
