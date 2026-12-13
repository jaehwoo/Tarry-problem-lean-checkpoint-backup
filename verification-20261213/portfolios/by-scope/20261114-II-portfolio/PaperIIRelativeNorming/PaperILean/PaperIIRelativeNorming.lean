import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Metric Filter MvPolynomial
open scoped Topology

namespace PaperII.RelativeNorming

abbrev Coordinates (n : ℕ) := Fin n → ℂ
abbrev RealCoordinates (n : ℕ) := Fin n → ℝ

/-- Embed the real base coordinates into the complex polydisc. -/
def realPoint {n : ℕ} (x : RealCoordinates n) : Coordinates n := fun i => x i

private def pair (z w : ℂ) : Option Unit → ℂ := fun i => i.elim w (fun _ => z)

/-- The polynomial variables are the base coordinates followed by the value variable. -/
def graphPoint {n : ℕ} (z : Coordinates n) (w : ℂ) : Option (Fin n) → ℂ :=
  fun i => i.elim w z

/-- The one-variable structural Bernstein inequality at the fixed ratios used in II4270.
Roytwarf–Yomdin, *Bernstein classes*, Corollary 3.3.2 and Proposition 2.1.5.
For a nonconstant branch pass to an irreducible relation, whose coefficient polynomials
in the base variable have degree at most the total degree bound. Constant branches obey
the same inequality with constant one. -/
def PublishedScalarBernstein : Prop :=
  ∀ D : ℕ, ∃ K : ℝ, 1 ≤ K ∧ ∀ (R : ℝ), 0 < R → ∀ (g : ℂ → ℂ)
    (A : MvPolynomial (Option Unit) ℂ), A ≠ 0 → A.totalDegree ≤ D →
    DifferentiableOn ℂ g (ball 0 (8 * R)) →
    (∀ z : ℂ, ‖z‖ < 8 * R → eval (pair z (g z)) A = 0) →
    ∀ M : ℝ, (∀ t : ℝ, ‖t‖ ≤ R / 2 → ‖g t‖ ≤ M) →
      ∀ z : ℂ, ‖z‖ ≤ 3 * R → ‖g z‖ ≤ K * M

private theorem degree_substitution {σ τ : Type} (P : MvPolynomial σ ℂ)
    (g : σ → MvPolynomial τ ℂ) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (aeval g P).totalDegree ≤ P.totalDegree := by
  classical
  nth_rw 1 [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [aeval_def, eval₂_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_finset_prod _ _).trans <|
    (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans <| by
      simpa using Nat.mul_le_mul_left (d i) (hg i)).trans (le_totalDegree hd)

private noncomputable def sliceRelation {n : ℕ} (A : MvPolynomial (Option (Fin n)) ℂ)
    (i : Fin n) (x : Coordinates n) : MvPolynomial (Option Unit) ℂ :=
  aeval (fun j => j.elim (X none) fun j => if j = i then X (some ()) else C (x j)) A

private theorem eval_sliceRelation {n : ℕ} (A : MvPolynomial (Option (Fin n)) ℂ)
    (i : Fin n) (x : Coordinates n) (z w : ℂ) :
    eval (pair z w) (sliceRelation A i x) = eval (graphPoint (Function.update x i z) w) A := by
  classical
  change aeval (pair z w) (sliceRelation A i x) = aeval (graphPoint (Function.update x i z) w) A
  rw [sliceRelation, comp_aeval_apply]
  congr 2
  funext j
  cases j with
  | none => simp [pair, graphPoint]
  | some j => by_cases hj : j = i <;> simp [hj, pair, graphPoint, Function.update_apply]

private theorem degree_sliceRelation {n : ℕ} (A : MvPolynomial (Option (Fin n)) ℂ)
    (i : Fin n) (x : Coordinates n) : (sliceRelation A i x).totalDegree ≤ A.totalDegree := by
  classical
  unfold sliceRelation
  apply degree_substitution A
  intro j
  cases j with
  | none => simp
  | some j => by_cases hj : j = i <;> simp [hj]

private theorem mem_ball_update {n : ℕ} {x : Coordinates n} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ ball 0 r) (i : Fin n) {z : ℂ} (hz : ‖z‖ < r) :
    Function.update x i z ∈ ball 0 r := by
  rw [mem_ball_zero_iff] at hx ⊢
  exact (pi_norm_lt_iff hr).mpr fun j => by
    by_cases hj : j = i
    · subst j; simpa using hz
    · simpa [Function.update_of_ne hj] using (pi_norm_lt_iff hr).mp hx j

private theorem differentiable_update {n : ℕ} (x : Coordinates n) (i : Fin n) :
    Differentiable ℂ (Function.update x i) := by
  rw [differentiable_pi]
  intro j
  by_cases hj : j = i
  · subst j; simp [differentiable_id]
  · simp [Function.update_of_ne hj]

private theorem eventually_sliceRelation_nonzero {n : ℕ}
    (A : MvPolynomial (Option (Fin n)) ℂ) (hA : A ≠ 0) (i : Fin n) (x : Coordinates n) :
    ∃ᶠ a in 𝓝 x, sliceRelation A i a ≠ 0 := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Option (Fin n) → ℂ, eval v A ≠ 0 := by
    by_contra! h
    exact hA (MvPolynomial.funext fun v => by simp [h])
  let q : Coordinates n := fun j => v (some j)
  let w : ℂ := v none
  let line : ℂ → Coordinates n := fun t => x + t • (q - x)
  let input : Option (Fin n) → Polynomial ℂ := fun j => j.elim (Polynomial.C w) fun j =>
    if j = i then Polynomial.C (q i)
    else Polynomial.C (x j) + Polynomial.X * Polynomial.C (q j - x j)
  let p := aeval input A
  have heval (t : ℂ) : p.eval t = eval (pair (q i) w) (sliceRelation A i (line t)) := by
    change (Polynomial.aeval t) (aeval input A) = _
    rw [comp_aeval_apply, eval_sliceRelation]
    change aeval _ A = aeval _ A
    congr 2
    funext j
    cases j with
    | none => simp [input, graphPoint]
    | some j => by_cases hj : j = i <;>
      simp [hj, input, graphPoint, line, Function.update_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  have hp : p ≠ 0 := by
    intro hp
    apply hv
    have ev := heval 1
    rw [hp, Polynomial.eval_zero, eval_sliceRelation] at ev
    have hline : line 1 = q := by simp [line]
    rw [hline, Function.update_eq_self] at ev
    have hq : graphPoint q w = v := by funext j; cases j <;> rfl
    simpa [hq] using ev.symm
  have hfinite := Polynomial.finite_setOf_isRoot hp
  have hfreq : ∃ᶠ t : ℂ in 𝓝 0, p.eval t ≠ 0 := by
    have hnz : ∃ᶠ t : ℂ in 𝓝 0, t ≠ 0 := by
      simpa only [mem_compl_iff, mem_singleton_iff] using
        (mem_closure_iff_frequently.mp (dense_compl_singleton (0 : ℂ) 0))
    have he : ∀ᶠ t : ℂ in 𝓝 0, t ∉ {u | p.IsRoot u ∧ u ≠ 0} :=
      (hfinite.subset fun _ h => h.1).isClosed.isOpen_compl.mem_nhds (by simp)
    exact (hnz.and_eventually he).mono fun t ht hr => ht.2 ⟨hr, ht.1⟩
  have hline : Tendsto line (𝓝 0) (𝓝 x) := by
    have hcont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
    simpa [line] using hcont.continuousAt.tendsto (x := (0 : ℂ))
  apply hline.frequently
  refine hfreq.mono ?_
  intro t ht
  change sliceRelation A i (line t) ≠ 0
  intro hzero
  exact ht (by rw [heval, hzero, map_zero])


private theorem norm_realPoint {n : ℕ} (x : RealCoordinates n) : ‖realPoint x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa [realPoint] using norm_le_pi_norm x i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
      simpa [realPoint] using norm_le_pi_norm (realPoint x) i

private theorem realPoint_sub {n : ℕ} (x y : RealCoordinates n) :
    realPoint (x - y) = realPoint x - realPoint y := by
  funext i
  simp [realPoint]

private theorem continuous_realPoint {n : ℕ} : Continuous (@realPoint n) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

private theorem continuous_updateReal {n : ℕ} (i : Fin n) :
    Continuous (fun b : Coordinates n × ℝ => Function.update b.1 i (b.2 : ℂ)) := by
  classical
  apply continuous_pi
  intro j
  by_cases hji : j = i
  · subst j; simpa using Complex.continuous_ofReal.comp continuous_snd
  · simpa [Function.update_of_ne hji] using (continuous_apply j).comp continuous_fst

private theorem continuous_updateParameter {n : ℕ} (i : Fin n) (z : ℂ) :
    Continuous (fun a : Coordinates n => Function.update a i z) := by
  classical
  apply continuous_pi
  intro j
  by_cases hji : j = i
  · subst j; simp [continuous_const]
  · simpa [Function.update_of_ne hji] using (continuous_apply j : Continuous fun a : Coordinates n => a j)

private theorem slice_bound_eventually {n : ℕ}
    {R : ℝ} (hR : 0 < R)
    (f : Coordinates n → ℂ) (hf : DifferentiableOn ℂ f (ball 0 (8 * R)))
    (i : Fin n) (x : Coordinates n) (hx : x ∈ ball 0 (8 * R))
    (M : ℝ) (hM : ∀ t : ℝ, ‖t‖ ≤ R / 2 → ‖f (Function.update x i t)‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a : Coordinates n in 𝓝 x, ∀ t : ℝ, ‖t‖ ≤ R / 2 →
      ‖f (Function.update a i t)‖ ≤ M + δ := by
  classical
  let T : Set ℝ := closedBall 0 (R / 2)
  let updateReal : Coordinates n × ℝ → Coordinates n := fun b => Function.update b.1 i b.2
  have hcontUpdate : Continuous updateReal := continuous_updateReal i
  have hopen : IsOpen {b : Coordinates n × ℝ |
      updateReal b ∈ ball 0 (8 * R) ∧ ‖f (updateReal b)‖ < M + δ} := by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    have hp : ContinuousAt (fun p => ‖f (updateReal p)‖) b :=
      ((hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hb.1)).comp hcontUpdate.continuousAt).norm
    have hball : ∀ᶠ a in 𝓝 b, updateReal a ∈ ball 0 (8 * R) :=
      hcontUpdate.continuousAt.eventually (isOpen_ball.mem_nhds hb.1)
    exact hball.and (hp.tendsto (Iio_mem_nhds hb.2))
  have hin : ({x} : Set (Coordinates n)) ×ˢ T ⊆
      {b : Coordinates n × ℝ | updateReal b ∈ ball 0 (8 * R) ∧ ‖f (updateReal b)‖ < M + δ} := by
    rintro ⟨a, t⟩ ⟨ha, ht⟩
    have ht' : ‖t‖ ≤ R/2 := mem_closedBall_zero_iff.mp ht
    change a = x at ha
    subst a
    have ht8 : ‖t‖ < 8 * R := ht'.trans_lt (by linarith only [hR])
    have hut : Function.update x i (t : ℂ) ∈ ball 0 (8 * R) :=
      mem_ball_update (mul_pos (by norm_num) hR) hx i (by simpa using ht8)
    exact ⟨hut,
      (hM t ht').trans_lt (lt_add_of_pos_right _ hδ)⟩
  obtain ⟨U, V, hU, _, hsub, hT, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℝ) (R/2)) hopen hin
  filter_upwards [hU.mem_nhds (hsub (mem_singleton x))] with a ha
  intro t ht
  have htT : t ∈ T := mem_closedBall_zero_iff.mpr ht
  have hap : (a, t) ∈ U ×ˢ V := ⟨ha, hT htT⟩
  have hab := huv hap
  exact hab.2.le

private theorem scalar_slice_bound {n D : ℕ}
    {K R : ℝ} (hK : 1 ≤ K) (hR : 0 < R)
    (hBernstein : ∀ (g : ℂ → ℂ) (A : MvPolynomial (Option Unit) ℂ),
      A ≠ 0 → A.totalDegree ≤ D → DifferentiableOn ℂ g (ball 0 (8 * R)) →
      (∀ z : ℂ, ‖z‖ < 8 * R → eval (pair z (g z)) A = 0) →
      ∀ M : ℝ, (∀ t : ℝ, ‖t‖ ≤ R / 2 → ‖g t‖ ≤ M) →
        ∀ z : ℂ, ‖z‖ ≤ 3 * R → ‖g z‖ ≤ K * M)
    (f : Coordinates n → ℂ) (hf : DifferentiableOn ℂ f (ball 0 (8 * R)))
    (A : MvPolynomial (Option (Fin n)) ℂ) (hA : A ≠ 0) (hD : A.totalDegree ≤ D)
    (hrel : ∀ x ∈ ball 0 (8 * R), eval (graphPoint x (f x)) A = 0)
    (i : Fin n) (x : Coordinates n) (hx : x ∈ ball 0 (8 * R))
    (M : ℝ) (hM : ∀ t : ℝ, ‖t‖ ≤ R / 2 → ‖f (Function.update x i t)‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ 3 * R) :
    ‖f (Function.update x i z)‖ ≤ K * M := by
  classical
  have hr : 0 < 8 * R := by positivity
  have hu : ∀ a ∈ ball 0 (8 * R), ∀ t : ℂ, ‖t‖ < 8 * R →
      Function.update a i t ∈ ball 0 (8 * R) :=
    fun a ha t ht => mem_ball_update (x := a) (r := 8 * R) hr ha i (z := t) ht
  have hg : ∀ a ∈ ball 0 (8 * R), DifferentiableOn ℂ
      (fun t => f (Function.update a i t)) (ball 0 (8 * R)) :=
    fun a ha => hf.comp (differentiable_update a i).differentiableOn
      (fun t ht => hu a ha t (mem_ball_zero_iff.mp ht))
  have hb : ∀ a ∈ ball 0 (8 * R), sliceRelation A i a ≠ 0 →
      ∀ V : ℝ, (∀ t : ℝ, ‖t‖ ≤ R / 2 → ‖f (Function.update a i t)‖ ≤ V) →
        ‖f (Function.update a i z)‖ ≤ K * V := by
    intro a ha hane V hV
    apply hBernstein _ _ hane ((degree_sliceRelation A i a).trans hD) (hg a ha) _ V hV z hz
    intro t ht
    rw [eval_sliceRelation]
    exact hrel _ (hu a ha t ht)
  have hfrequent := eventually_sliceRelation_nonzero A hA i x
  have hx' : ∀ᶠ a in 𝓝 x, a ∈ ball 0 (8 * R) := isOpen_ball.mem_nhds hx
  have limit_norm : Tendsto (fun a : Coordinates n => ‖f (Function.update a i z)‖)
      (𝓝 x) (𝓝 ‖f (Function.update x i z)‖) :=
    (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds (hu x hx z (hz.trans_lt (by linarith only [hR]))))).norm.tendsto.comp
      ((continuous_updateParameter i z).continuousAt.tendsto)
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / K
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hδ : 0 < δ := div_pos hε hKp
  have hlo : ‖f (Function.update x i z)‖ ≤ K * (M + δ) := by
    apply le_of_tendsto_of_frequently limit_norm
    exact (hfrequent.and_eventually (hx'.and (slice_bound_eventually hR f hf i x hx M hM hδ))).mono
      fun a ha => hb a ha.2.1 ha.1 (M + δ) ha.2.2
  calc
    ‖f (Function.update x i z)‖ ≤ K * (M + δ) := hlo
    _ = K * M + ε := by
      rw [mul_add]
      congr 1
      dsimp [δ]
      field_simp

private theorem complex_norm_from_real {n D : ℕ} {K R : ℝ}
    (hK : 1 ≤ K) (hR : 0 < R)
    (hBernstein : ∀ (g : ℂ → ℂ) (A : MvPolynomial (Option Unit) ℂ),
      A ≠ 0 → A.totalDegree ≤ D → DifferentiableOn ℂ g (ball 0 (8 * R)) →
      (∀ z : ℂ, ‖z‖ < 8 * R → eval (pair z (g z)) A = 0) →
      ∀ M : ℝ, (∀ t : ℝ, ‖t‖ ≤ R / 2 → ‖g t‖ ≤ M) →
        ∀ z : ℂ, ‖z‖ ≤ 3 * R → ‖g z‖ ≤ K * M)
    (f : Coordinates n → ℂ) (hf : DifferentiableOn ℂ f (ball 0 (8 * R)))
    (A : MvPolynomial (Option (Fin n)) ℂ) (hA : A ≠ 0) (hD : A.totalDegree ≤ D)
    (hrel : ∀ x ∈ ball 0 (8 * R), eval (graphPoint x (f x)) A = 0)
    (M : ℝ) (hM : ∀ x : RealCoordinates n, ‖x‖ ≤ R / 2 → ‖f (realPoint x)‖ ≤ M) :
    ∀ x : Coordinates n, ‖x‖ ≤ 3 * R → ‖f x‖ ≤ K ^ n * M := by
  classical
  have hall (S : Finset (Fin n)) :
      ∀ x : Coordinates n, ‖x‖ ≤ 3 * R →
      (∀ j ∉ S, ∃ t : ℝ, ‖t‖ ≤ R/2 ∧ x j = t) → ‖f x‖ ≤ K ^ S.card * M := by
    induction S using Finset.induction_on with
    | empty =>
      intro x hx hreal
      let y : RealCoordinates n := fun j => (x j).re
      have hy : ∀ j : Fin n, ‖y j‖ ≤ R/2 ∧ x j = (y j : ℂ) := by
        intro j
        obtain ⟨t, ht, hxt⟩ := hreal j (by simp)
        simpa [y, hxt] using ht
      have hxy : realPoint y = x := funext fun j => (hy j).2.symm
      simpa [hxy] using hM y ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => (hy j).1)
    | insert i S hi ih =>
      intro x hx hreal
      have hx8 : x ∈ ball 0 (8 * R) := mem_ball_zero_iff.mpr (hx.trans_lt (by linarith only [hR]))
      have hZ : ‖x i‖ ≤ 3 * R := (norm_le_pi_norm x i).trans hx
      have hb (t : ℝ) (ht : ‖t‖ ≤ R / 2) :
          ‖f (Function.update x i t)‖ ≤ K ^ S.card * M := by
        apply ih
        · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
          by_cases hj : j = i
          · subst j; simpa using (ht.trans (show R/2 ≤ 3*R by linarith only [hR]))
          · simpa [Function.update_of_ne hj] using (norm_le_pi_norm x j).trans hx
        · intro j hj
          by_cases hji : j = i
          · subst j; exact ⟨t, ht, by simp⟩
          · obtain ⟨u, hu, hxu⟩ := hreal j (by simp [hj, hji])
            exact ⟨u, hu, by simpa [Function.update_of_ne hji] using hxu⟩
      have hm := scalar_slice_bound hK hR hBernstein f hf A hA hD hrel i x hx8 _ hb _ hZ
      simpa [Finset.card_insert_of_not_mem hi, pow_succ', mul_assoc, Function.update_eq_self] using hm
  intro x hx
  simpa using hall Finset.univ x hx (by simp)


private theorem norm_fderiv_on_inner_ball {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {r s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (ball 0 (r + s)))
    (hbound : ∀ x ∈ ball 0 (r + s), ‖f x‖ ≤ M)
    {x : E} (hx : x ∈ ball 0 r) :
    ‖fderiv ℂ f x‖ ≤ M / s := by
  rw [mem_ball_zero_iff] at hx
  refine ContinuousLinearMap.opNorm_le_bound' _ (div_nonneg hM hs.le) fun u hnu => ?_
  let v : E := ((‖u‖ : ℂ)⁻¹) • u
  have huv : ‖v‖ = 1 := by
    simp [v, norm_smul, norm_inv, Complex.norm_real, inv_mul_cancel₀ hnu]
  let line : ℂ → E := fun z => x + z • v
  have hline_closed : MapsTo line (closedBall 0 s) (ball 0 (r + s)) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff]
    calc
      ‖line z‖ ≤ ‖x‖ + ‖z • v‖ := norm_add_le _ _
      _ < r + s := by rw [norm_smul, huv, mul_one]; linarith
  have hlineDiff : Differentiable ℂ line := (differentiable_const x).add (differentiable_id.smul_const v)
  have hlineOn : DifferentiableOn ℂ (f ∘ line) (closedBall 0 s) :=
    hf.comp hlineDiff.differentiableOn hline_closed
  have hderivNorm := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
    (hlineOn.diffContOnCl_ball subset_rfl)
    (fun z hz => hbound _ (hline_closed (sphere_subset_closedBall hz)))
  have hx' : x ∈ ball 0 (r + s) := mem_ball_zero_iff.mpr (by linarith)
  have hAt := hf.differentiableAt (isOpen_ball.mem_nhds hx')
  have hLineDeriv : HasDerivAt line v 0 := by
    simpa [line] using (hasDerivAt_id (0 : ℂ)).smul_const v |>.const_add x
  have hCompDeriv : HasDerivAt (f ∘ line) (fderiv ℂ f x v) 0 := by
    have hline0 : line 0 = x := by simp [line]
    have hAt' : HasFDerivAt f (fderiv ℂ f x) (line 0) := by rw [hline0]; exact hAt.hasFDerivAt
    exact hAt'.comp_hasDerivAt 0 hLineDeriv
  rw [hCompDeriv.deriv] at hderivNorm
  have hcu : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hnu
  have hu : (‖u‖ : ℂ) • v = u := by
    simp only [v, smul_smul, mul_inv_cancel₀ hcu, one_smul]
  calc
    ‖(fderiv ℂ f x) u‖ = ‖(fderiv ℂ f x) ((‖u‖ : ℂ) • v)‖ := by rw [hu]
    _ = ‖u‖ * ‖(fderiv ℂ f x) v‖ := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
    _ ≤ M / s * ‖u‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hderivNorm (norm_nonneg _)

private theorem differentiable_iterated_on_ball {n : ℕ} {R : ℝ}
    {f : Coordinates n → ℂ} (hf : AnalyticOnNhd ℂ f (ball 0 (8 * R))) (m : ℕ) :
    DifferentiableOn ℂ (iteratedFDeriv ℂ m f) (ball 0 (8 * R)) := by
  have hcd : ContDiffOn ℂ (m + 1 : ℕ) f (ball 0 (8 * R)) :=
    hf.contDiffOn_of_completeSpace
  have hw := hcd.differentiableOn_iteratedFDerivWithin (by exact_mod_cast lt_add_one m)
      isOpen_ball.uniqueDiffOn
  exact hw.congr (fun x hx => (iteratedFDerivWithin_of_isOpen m isOpen_ball hx).symm)

private theorem cauchy_iterated {n : ℕ} {R M : ℝ}
    {f : Coordinates n → ℂ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (ball 0 (8 * R))) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ ball 0 (3 * R), ‖f x‖ ≤ M)
    (N : ℕ) :
    ∀ m ≤ N, ∀ x ∈ ball 0 (2 * R), ‖iteratedFDeriv ℂ m f x‖ ≤
      ((N + 1 : ℕ) : ℝ) ^ N * M / R ^ m := by
  let s : ℝ := R / ((N + 1 : ℕ) : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hN : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
  have hradius : ∀ m ≤ N, 2 * R ≤ 3 * R - (m : ℝ) * s := by
    intro m hm
    have hnm : (m : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hm.trans (Nat.le_succ N)
    have : (m : ℝ) * s ≤ R := by
      dsimp [s]
      calc
        (m : ℝ) * (R / ((N + 1 : ℕ) : ℝ)) ≤
            ((N + 1 : ℕ) : ℝ) * (R / ((N + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hnm (by positivity)
        _ = R := by field_simp
    linarith
  have hderiv : ∀ m : ℕ, m ≤ N → ∀ x ∈ ball 0 (3 * R - (m : ℝ) * s),
      ‖iteratedFDeriv ℂ m f x‖ ≤ M / s ^ m := by
    intro m
    induction m with
    | zero =>
      intro _ x hx
      simpa [norm_iteratedFDeriv_zero] using hbound x (by simpa using hx)
    | succ m ih =>
      intro hm x hx
      have hm' : m ≤ N := (Nat.le_succ m).trans hm
      have heq : 3 * R - ((m + 1 : ℕ) : ℝ) * s + s = 3 * R - (m : ℝ) * s := by
        push_cast
        ring
      have hd : DifferentiableOn ℂ (iteratedFDeriv ℂ m f)
          (ball 0 (3 * R - (m : ℝ) * s)) :=
        (differentiable_iterated_on_ball hf m).mono <| ball_subset_ball <| by
          have : 0 ≤ (m : ℝ) * s := mul_nonneg (by positivity) hs.le
          linarith
      have hc := norm_fderiv_on_inner_ball (r := 3 * R - ((m+1 : ℕ) : ℝ) * s) (M := M / s^m) hs
        (div_nonneg hM (by positivity))
        (by rwa [heq]) (by rw [heq]; exact ih hm') hx
      rw [norm_fderiv_iteratedFDeriv] at hc
      simpa [pow_succ, div_div] using hc
  intro m hm x hx
  have hb := hderiv m hm x (ball_subset_ball (hradius m hm) hx)
  refine hb.trans ?_
  dsimp [s]
  rw [div_pow, div_div_eq_mul_div, mul_comm M]
  have hp : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  gcongr
  exact hp

/-- The supremum of the norm over the real cube of radius `r`. -/
noncomputable def realCubeNorm {n : ℕ} (f : Coordinates n → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun x : RealCoordinates n => ‖f (realPoint x)‖) '' closedBall 0 r)

private theorem realCubeNorm_attained {n : ℕ} {f : Coordinates n → ℂ} {R r : ℝ}
    (hr : 0 ≤ r) (hrR : r < 8 * R)
    (hf : AnalyticOnNhd ℂ f (ball 0 (8 * R))) :
    ∃ x : RealCoordinates n, ‖x‖ ≤ r ∧ ‖f (realPoint x)‖ = realCubeNorm f r ∧
      ∀ y : RealCoordinates n, ‖y‖ ≤ r → ‖f (realPoint y)‖ ≤ realCubeNorm f r := by
  have hc : ContinuousOn (fun x : RealCoordinates n => ‖f (realPoint x)‖) (closedBall 0 r) := by
    apply (hf.continuousOn.comp continuous_realPoint.continuousOn ?_).norm
    intro x hx
    rw [mem_ball_zero_iff, norm_realPoint]
    exact (mem_closedBall_zero_iff.mp hx).trans_lt hrR
  obtain ⟨x, hx, hmax⟩ :=
    (isCompact_closedBall (0 : RealCoordinates n) r).exists_isMaxOn
      ⟨0, mem_closedBall_self hr⟩ hc
  have hgreatest : IsGreatest ((fun x : RealCoordinates n => ‖f (realPoint x)‖) '' closedBall 0 r)
      ‖f (realPoint x)‖ := ⟨⟨x, hx, rfl⟩, fun _ ⟨y, hy, hyy⟩ => hyy ▸ hmax hy⟩
  have hval : ‖f (realPoint x)‖ = realCubeNorm f r := hgreatest.csSup_eq.symm
  exact ⟨x, mem_closedBall_zero_iff.mp hx, hval, fun y hy =>
    (hmax (mem_closedBall_zero_iff.mpr hy)).trans_eq hval⟩

private theorem grid_cover {n : ℕ} {e : ℝ} (he : 0 < e) :
    ∃ T : Finset ℝ,
      let G := Fintype.piFinset (fun _ : Fin n => T)
      (∀ x ∈ G, ‖x‖ ≤ 1/2) ∧
        ∀ y : RealCoordinates n, ‖y‖ ≤ 1/2 → ∃ x ∈ G, ‖y - x‖ < e := by
  classical
  obtain ⟨T, hT, hFinite, hcover⟩ :=
    (isCompact_closedBall (0 : ℝ) (1/2 : ℝ)).finite_cover_balls he
  have hnear (t : ℝ) (ht : ‖t‖ ≤ 1/2) :
      ∃ s ∈ hFinite.toFinset, ‖t - s‖ < e := by
    have ht' := hcover (mem_closedBall_zero_iff.mpr ht)
    obtain ⟨s, hs⟩ := mem_iUnion.mp ht'
    obtain ⟨hsT, hts⟩ := mem_iUnion.mp hs
    exact ⟨s, hFinite.mem_toFinset.mpr hsT, by simpa [mem_ball, dist_eq_norm] using hts⟩
  refine ⟨hFinite.toFinset, ?_, ?_⟩
  · intro x hx
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_
    have hxi := hFinite.mem_toFinset.mp (Fintype.mem_piFinset.mp hx i)
    exact mem_closedBall_zero_iff.mp (hT hxi)
  · intro y hy
    have hyi (i : Fin n) := hnear (y i) ((norm_le_pi_norm y i).trans hy)
    choose x hx hxy using hyi
    exact ⟨x, Fintype.mem_piFinset.mpr hx, (pi_norm_lt_iff he).mpr hxy⟩

private theorem grid_ball {n : ℕ} {K R ν : ℝ}
    (hK : 1 ≤ K) (hR : 0 < R) (hν : 0 ≤ ν)
    (f : Coordinates n → ℂ) (hf : AnalyticOnNhd ℂ f (ball 0 (8 * R)))
    (hbound : ∀ x ∈ ball 0 (3*R), ‖f x‖ ≤ K * ν)
    (p : RealCoordinates n) (hp : ‖p‖ ≤ R/2)
    (hval : ν / K ≤ ‖f (realPoint p)‖)
    (G : Finset (RealCoordinates n))
    (e : ℝ) (he : e = 1 / (4 * K ^ 2))
    (hcover : ∀ y : RealCoordinates n, ‖y‖ ≤ 1/2 → ∃ x ∈ G, ‖y - x‖ < e) :
    ∃ x ∈ G, ∀ t : RealCoordinates n, ‖t - R • x‖ < e * R →
      e * ν ≤ ‖f (realPoint t)‖ ∧ ‖f (realPoint t)‖ ≤ K * ν := by
  have hKp : 0 < K := zero_lt_one.trans_le hK
  have hep : 0 < e := by rw [he]; positivity
  have hes : e ≤ 1 / 4 := by
    rw [he]
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    nlinarith only [sq_nonneg (K - 1), hK]
  let p' := R⁻¹ • p
  have hp' : ‖p'‖ ≤ 1/2 := by
    rw [show p' = R⁻¹ • p by rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [← div_eq_inv_mul, div_le_iff₀ hR]
    simpa [mul_comm, div_eq_mul_inv] using hp
  obtain ⟨x, hx, hpx⟩ := hcover p' hp'
  have hpx' : ‖p - R • x‖ < e * R := by
    have hs : R • (p' - x) = p - R • x := by simp [p', smul_sub, smul_smul, hR.ne']
    rw [← hs, norm_smul, Real.norm_eq_abs, abs_of_pos hR, mul_comm]
    exact mul_lt_mul_of_pos_right hpx hR
  refine ⟨x, hx, ?_⟩
  intro t ht
  have htx : ‖t - p‖ < 2 * e * R := by
    have hd : t - p = (t - R • x) - (p - R • x) := by abel
    rw [hd]
    exact (norm_sub_le _ _).trans_lt (by linarith only [ht, hpx'])
  have htball : ‖t‖ < 2 * R := by
    have heR : 2 * e * R ≤ R/2 := by nlinarith only [mul_le_mul_of_nonneg_right hes hR.le]
    have hn : ‖t‖ ≤ ‖t - p‖ + ‖p‖ := by
      simpa only [sub_add_cancel] using norm_add_le (t-p) p
    linarith only [htx, heR, hn, hp, hR]
  have htcomplex : realPoint t ∈ ball 0 (2*R) :=
    mem_ball_zero_iff.mpr (by rwa [norm_realPoint])
  have hpcomplex : realPoint p ∈ ball 0 (2*R) :=
    mem_ball_zero_iff.mpr (by rw [norm_realPoint]; linarith only [hp, hR])
  have hd : DifferentiableOn ℂ f (ball 0 (2 * R + R)) :=
    hf.differentiableOn.mono <| ball_subset_ball (by linarith only [hR])
  have hn : ∀ y ∈ ball 0 (2 * R), ‖fderiv ℂ f y‖ ≤ K * ν / R := by
    intro y hy
    apply norm_fderiv_on_inner_ball (r := 2 * R) hR (mul_nonneg hKp.le hν) hd _ hy
    convert hbound using 1
    ring
  have hdist := (convex_ball (0 : Coordinates n) (2 * R)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℂ) (fun y hy => hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball (by linarith only [hR]) hy)))
    hn hpcomplex htcomplex
  rw [← realPoint_sub, norm_realPoint] at hdist
  have hdist' : ‖f (realPoint t) - f (realPoint p)‖ ≤ ν / (2 * K) := by
    refine hdist.trans ?_
    calc
      K * ν / R * ‖t - p‖ ≤ K * ν / R * (2 * e * R) :=
        mul_le_mul_of_nonneg_left htx.le (by positivity)
      _ = ν / (2 * K) := by rw [he]; field_simp; ring
  have hreverse : ‖f (realPoint p)‖ ≤ ‖f (realPoint t)‖ + ‖f (realPoint t) - f (realPoint p)‖ := by
    rw [norm_sub_rev]
    have hsum : f (realPoint t) + (f (realPoint p) - f (realPoint t)) = f (realPoint p) :=
      by rw [add_comm, sub_add_cancel]
    simpa only [hsum] using norm_add_le (f (realPoint t)) (f (realPoint p) - f (realPoint t))
  have heK : e ≤ 1 / (2 * K) := by
    rw [he]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    nlinarith only [sq_nonneg (K - 1), hK]
  constructor
  · have hmul := mul_le_mul_of_nonneg_right heK hν
    rw [div_mul_eq_mul_div, one_mul] at hmul
    have hsym : ν / K = 2 * (ν / (2 * K)) := by field_simp; ring
    linarith only [hdist', hreverse, hval, hmul, hsym]
  · exact hbound _ (ball_subset_ball (by linarith only [hR]) htcomplex)


/-- All clauses of II4246–4265. The grid is fixed in normalized half-unit coordinates
before the radius, phase, and degree-`D` equation are supplied. Mixed derivatives
are represented by the actual iterated Fréchet derivative evaluated on coordinate
unit vectors. The last clause uses a real sup-norm ball, which contains the
Euclidean ball of the same radius. -/
theorem relative_norming_on_complex_box (published : PublishedScalarBernstein) (n D : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ T : Finset ℝ,
      let G := Fintype.piFinset (fun _ : Fin n => T)
      (∀ x ∈ G, ‖x‖ ≤ 1 / 2) ∧
      (∀ N : ℕ, ∃ C_N : ℝ, 0 < C_N ∧
        ∀ (R : ℝ), 0 < R → ∀ (f : Coordinates n → ℂ)
          (A : MvPolynomial (Option (Fin n)) ℂ), A ≠ 0 → A.totalDegree ≤ D →
          AnalyticOnNhd ℂ f (ball 0 (8 * R)) →
          (∀ x ∈ ball 0 (8 * R), eval (graphPoint x (f x)) A = 0) →
          (∀ m ≤ N, ∀ x ∈ ball 0 (2 * R), ∀ rows : Fin m → Fin n,
            ‖iteratedFDeriv ℂ m f x (fun j => Pi.single (rows j) (1 : ℂ))‖ ≤
              C_N * realCubeNorm f R / R ^ m) ∧
          c * realCubeNorm f R ≤ realCubeNorm f (R / 2) ∧
          ((∀ x ∈ ball 0 (8 * R), f x = 0) ∨
            ∃ q ∈ G, ∀ t : RealCoordinates n, ‖t - R • q‖ < c * R →
              c * realCubeNorm f R ≤ ‖f (realPoint t)‖ ∧
              ‖f (realPoint t)‖ ≤ C * realCubeNorm f R)) := by
  classical
  obtain ⟨K₀, hK₀, hscalar⟩ := published D
  let K := K₀ ^ n
  have hK : 1 ≤ K := one_le_pow₀ hK₀
  have hKp : 0 < K := zero_lt_one.trans_le hK
  let c := 1 / (4 * K ^ 2)
  have hcp : 0 < c := by dsimp [c]; positivity
  have hc : c ≤ 1 / K := by
    dsimp [c]
    apply div_le_div_of_nonneg_left zero_le_one hKp
    have hsq := mul_nonneg (sub_nonneg.mpr hK) hKp.le
    nlinarith only [hsq, hK]
  obtain ⟨T, hG, hcover⟩ := grid_cover (n := n) hcp
  let G := Fintype.piFinset (fun _ : Fin n => T)
  refine ⟨c, K, hcp, hKp, T, hG, ?_⟩
  intro N
  let H := ((N + 1 : ℕ) : ℝ) ^ N
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H * K, mul_pos hH hKp, ?_⟩
  intro R hR f A hA hD hf hrel
  obtain ⟨p, hp, hpval, hpmax⟩ :=
    realCubeNorm_attained (f := f) (R := R) (r := R / 2) (by positivity)
      (by linarith only [hR]) hf
  obtain ⟨a, ha, haval, hamax⟩ :=
    realCubeNorm_attained (f := f) (R := R) (r := R) hR.le
      (by linarith only [hR]) hf
  let ν := realCubeNorm f R
  have hν : 0 ≤ ν := by dsimp [ν]; rw [← haval]; positivity
  have hcomplexHalf := complex_norm_from_real hK₀ hR (hscalar R hR) f hf.differentiableOn
    A hA hD hrel _ hpmax
  have hhalf : ν / K ≤ realCubeNorm f (R / 2) := by
    apply (div_le_iff₀ hKp).mpr
    change realCubeNorm f R ≤ realCubeNorm f (R / 2) * K
    rw [mul_comm, ← haval]
    apply hcomplexHalf
    rw [norm_realPoint]
    exact ha.trans (by linarith only [hR])
  have hcomplex : ∀ z ∈ ball 0 (3 * R), ‖f z‖ ≤ K * ν := by
    intro z hz
    have hh := hcomplexHalf z (mem_ball_zero_iff.mp hz).le
    have hhalf_le : realCubeNorm f (R / 2) ≤ ν := by
      rw [← hpval]
      exact hamax p (hp.trans (by linarith only [hR]))
    exact hh.trans (mul_le_mul_of_nonneg_left hhalf_le hKp.le)
  refine ⟨?_, ?_, ?_⟩
  · intro m hm x hx rows
    have hr := cauchy_iterated hR hf (mul_nonneg hKp.le hν) hcomplex N m hm x hx
    have hb : ‖(fun j => Pi.single (rows j) (1 : ℂ) : Fin m → Coordinates n)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by rw [Pi.norm_single, norm_one]
    refine ((iteratedFDeriv ℂ m f x).unit_le_opNorm hb).trans ?_
    dsimp [H]
    simpa [mul_assoc] using hr
  · exact (mul_le_mul_of_nonneg_right hc hν).trans (by simpa only [div_mul_eq_mul_div, one_mul] using hhalf)
  · by_cases hzero : ν = 0
    · left
      have hevent : f =ᶠ[𝓝 0] 0 := by
        filter_upwards [ball_mem_nhds (0 : Coordinates n) (show 0 < 3 * R by positivity)] with z hz
        simpa [hzero, norm_le_zero_iff] using hcomplex z hz
      exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        ((convex_ball (0 : Coordinates n) (8 * R)).isPreconnected)
        (mem_ball_self (by positivity)) hevent
    · right
      exact grid_ball hK hR hν f hf hcomplex p hp (by rwa [hpval]) G c rfl hcover

end PaperII.RelativeNorming
