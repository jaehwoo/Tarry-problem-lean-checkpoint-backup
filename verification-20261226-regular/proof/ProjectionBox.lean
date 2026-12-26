import FinalProjection
import Mathlib.Data.Set.Card

/-! II520. Uniform Lebesgue volume of the actual coordinate boxes in S507.
The two physical components are expressed in fixed coordinates. -/
noncomputable section
namespace PaperII.Regular
open PaperI MeasureTheory Finset

/-- Among the six distinct rows of the 51-row matrix, count the linear jet rows. -/
def linearRows (rows : Fin 6 ↪ Out) : Finset (Fin 6) :=
  univ.filter fun i => (rows i).isLeft = true

theorem linearRows_le_three (rows : Fin 6 ↪ Out) : (linearRows rows).card ≤ 3 := by
  have h : (linearRows rows).map rows ⊆ (univ : Finset I).image (Sum.inl : I → Out) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    have hl := (mem_filter.mp hi).2
    cases he : rows i with
    | inl k => exact mem_image.mpr ⟨k,mem_univ _,rfl⟩
    | inr k => simp [he] at hl
  rw [← card_map (f := rows)]
  exact (card_le_card h).trans (card_image_le.trans (by simp [I]))

def rowScale (H : ℝ) (j : Out) : ℝ := if j.isLeft then H else 1

theorem prod_rowScale (rows : Fin 6 ↪ Out) {H : ℝ} (hH : 1 ≤ H) :
    (∏ i : Fin 6, rowScale H (rows i)) ≤ H^3 := by
  have h : (∏ i : Fin 6, rowScale H (rows i)) = H^(linearRows rows).card := by
    rw [← prod_const, linearRows, prod_filter]
    rfl
  exact h.trans_le (pow_le_pow_right₀ hH (linearRows_le_three rows))

def rowBox (w : Out → ℝ) (rows : Fin 6 ↪ Out) : Set (Fin 6 → ℝ) :=
  Set.Icc (fun i => -w (rows i)) (fun i => w (rows i))

theorem rowBox_volume {B H : ℝ} (hB : 0 ≤ B) (hH : 1 ≤ H) (rows : Fin 6 ↪ Out) :
    volume (rowBox (fun j => B * rowScale H j) rows) ≤ ENNReal.ofReal ((2*B)^6 * H^3) := by
  have hp (i : Fin 6) : 0 ≤ rowScale H (rows i) := by
    unfold rowScale
    split <;> linarith
  have he (i : Fin 6) : B * rowScale H (rows i) - -(B * rowScale H (rows i)) =
      (2*B) * rowScale H (rows i) := by ring
  rw [rowBox, Real.volume_Icc_pi]
  simp_rw [he]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (by positivity : 0 ≤ 2*B) (hp i)),
    Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (prod_rowScale rows hH)
    (by positivity))

/-- The augmented state of II479 has the required coordinate bounds in a
fixed output system, simultaneously for all choices of six rows. -/
theorem aug_coordinate_bound (q : Pose) (g : Jet) {B H : ℝ} (hB : 3 ≤ B)
    (hc : ‖q.1‖ ≤ B) (hl : ‖g.1‖ ≤ B * H) (hh : ‖g.2‖ ≤ B) (j : Out) :
    |aug g (tensor q.1) (tensor fun ij => rotationMatrix q.2 ij.1 ij.2) j| ≤
      B * rowScale H j := by
  rw [← Real.norm_eq_abs]
  rcases j with i|i|i|i|i
  · exact (PiLp.norm_apply_le g.1 i).trans hl
  · change ‖g.2.1 i‖ ≤ B * 1
    rw [mul_one]
    exact (PiLp.norm_apply_le g.2.1 i).trans ((le_max_left _ _).trans hh)
  · change ‖g.2.2 i‖ ≤ B * 1
    rw [mul_one]
    exact (PiLp.norm_apply_le g.2.2 i).trans ((le_max_right _ _).trans hh)
  · change ‖q.1 i‖ ≤ B * 1
    rw [mul_one]
    exact (norm_le_pi_norm _ i).trans hc
  · change ‖rotationMatrix q.2 i.1 i.2‖ ≤ B * 1
    rw [mul_one, Real.norm_eq_abs]
    exact (matrix_entry_abs_le_opNorm _ _ _).trans ((rotationMatrix_norm_le_three _).trans hB)

#print axioms linearRows_le_three
#print axioms prod_rowScale
#print axioms rowBox_volume
#print axioms aug_coordinate_bound

end PaperII.Regular
end

/-! II507–524. The unproved analytic input is stated as an upper bound for
the normalized measure of open regular sets. The conclusion below includes
finiteness even when the separated set is not initially finite. -/
noncomputable section
namespace PaperII.Regular
open PaperI MeasureTheory

/-- The center cannot escape the bounded region on thickening at scale at most one.
A fixed side cap suffices, with no lower bound on the shortest side. -/
theorem window_center_bound (E : Sides) (p q : Pose) {R s : ℝ} (hR : 1 ≤ R)
    (he : ∀ i, E.e i ≤ R) (hp : ‖p.1‖ ≤ R) (hs : 0 < s) (hs' : s ≤ 1)
    (hq : q ∈ window E p s) : ‖q.1‖ ≤ 10*R := by
  let z := rel (frame E p) (frame E q)
  have hz : ‖z‖ ≤ 1 := (in_window_relative E p q hs hq).trans hs'
  have h0 : act z 0 = z.1 := by ext i; simp [act_formula]
  have h := rel_action (frame E p) (frame E q) 0
  rw [frame_action, frame_action, h0, Matrix.mulVec_zero, add_zero] at h
  rw [← h]
  refine (norm_add_le _ _).trans ((add_le_add hp ?_).trans (by linarith : R + 3*(3*R)*1 ≤ 10*R))
  refine (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 3*(3*R)*1)).mpr fun i => ?_
  refine dot_norm (fun j => (rotationMatrix p.2 * Matrix.diagonal E.e) i j) z.1
    (3*R) 1 ?_ (fun j => (trans_le z j).trans hz)
  intro j
  change ‖(rotationMatrix p.2 * Matrix.diagonal E.e) i j‖ ≤ 3 * R
  rw [Matrix.mul_diagonal E.e (rotationMatrix p.2) i j, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (E.pos j)]
  exact mul_le_mul ((matrix_entry_abs_le_opNorm _ i j).trans (rotationMatrix_norm_le_three _))
    (he j) (E.pos j).le (by norm_num)

/-- The geometric upper estimate still needed at II520. The measure is the
actual product measure with density from II483. Its upper bound also proves
finite mass, avoiding the convention that infinity has real part zero. -/
def NormalizedVolume : Prop :=
  ∀ B : ℝ, 3 ≤ B → ∃ D : ℝ, 0 < D ∧
    ∀ (E : Sides) (P : Vec → ℝ) (U : Set Pose) (H σ : ℝ),
      IsOpen U → 1 ≤ H → 0 < σ → σ ≤ 1 →
      (∀ q ∈ U, ‖q.1‖ ≤ B ∧ ∃ g : Jet, Realizes P (frame E q) g ∧
        ‖g.1‖ ≤ B*H ∧ ‖g.2‖ ≤ B ∧ Lower (J E.e (shapeRatios E) g) (σ/2)) →
      mu E U ≤ ENNReal.ofReal (D*H^3/σ^6)

theorem count_scaling {n c b D H σ a : ℝ} (hc : 0 < c) (hb : 0 < b) (hH : 0 < H)
    (hσ : 0 < σ) (ha : 0 < a)
    (h : n * (b*(c*a*σ/H)^6) ≤ D*H^3/σ^6) :
    n ≤ (D/(b*c^6))*H^9/(a^6*σ^12) := by
  refine ((le_div_iff₀ (by positivity : 0 < b*(c*a*σ/H)^6)).mpr h).trans_eq ?_
  field_simp
  ring

theorem finite_count_of_subfamilies {α : Type} (S : Set α) (C : ℝ)
    (h : ∀ T : Finset α, (T : Set α) ⊆ S → (T.card : ℝ) ≤ C) :
    S.Finite ∧ (S.ncard : ℝ) ≤ C := by
  have hf : S.Finite := by
    by_contra hi
    obtain ⟨n,hn⟩ := exists_nat_gt C
    obtain ⟨T,hT,he⟩ := Set.Infinite.exists_subset_card_eq hi n
    have hl := h T hT
    rw [he] at hl
    exact (not_le.mpr hn) hl
  rw [Set.ncard_eq_toFinset_card S hf]
  exact ⟨hf,h hf.toFinset (by simp)⟩

/-- Conditional regular-state count, II507–524, both versions simultaneously.
The constants are chosen before the shape, polynomial, separated set and scales.
R is any fixed bound on centers and sides (the compact shapes in II355 have
side cap one). The alternative involving only the higher jets can vary by point. -/
theorem regular_count_of_volume (vol : NormalizedVolume) (R K : ℝ)
    (hR : 1 ≤ R) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : Sides), (∀ i, E.e i ≤ R) →
      ∀ (P : Vec → ℝ) (S : Set Pose) (H σ a : ℝ),
        1 ≤ H → 0 < σ → σ ≤ 1 → 0 < a → a ≤ 1 →
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → a ≤ ‖rel (frame E p) (frame E q)‖) →
        (∀ p ∈ S, ‖p.1‖ ≤ R ∧ ∃ f : Jet, Realizes P (frame E p) f ∧
          ‖f.1‖ ≤ H ∧ ‖f.2‖ ≤ K ∧
          (Lower (J E.e (shapeRatios E) f) σ ∨ Lower (higherJ (shapeRatios E) f) σ)) →
        S.Finite ∧ (S.ncard : ℝ) ≤ C*H^9/(a^6*σ^12) := by
  classical
  obtain ⟨c,b,A,hc,hc',hb,_,ht⟩ := thickening (ι := Pose) K hK
  let B := max (10*R) (A*K)
  have hr : 10*R ≤ B := le_max_left _ _
  have hk : A*K ≤ B := le_max_right _ _
  obtain ⟨D,hD,hv⟩ := vol B (by linarith)
  refine ⟨D/(b*c^6), by positivity, fun E he P S H σ a hH hσ hσ' ha ha' sep data => ?_⟩
  have hHp : 0 < H := by linarith
  let s := c*a*σ/H
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := by
    apply (div_le_one hHp).mpr
    exact (mul_le_one₀ (mul_le_one₀ hc' ha.le ha') hσ.le hσ').trans hH
  let f : Pose → Jet := fun p => if h : p ∈ S then (data p h).2.choose else 0
  apply finite_count_of_subfamilies
  intro T hT
  have ht' := ht E P id f T H σ a hH hσ hσ' ha ha'
    (fun p hp q hq => sep p (hT hp) q (hT hq)) (by
      intro p hp
      have hm : p ∈ S := hT hp
      dsimp only [f,id]
      rw [dif_pos hm]
      exact (data p hm).2.choose_spec)
  let U := ⋃ p ∈ T, window E p s
  have ho : IsOpen U := isOpen_iUnion fun p => isOpen_iUnion fun _ => window_open E p hs
  have hi : mu E U ≤ ENNReal.ofReal (D*H^3/σ^6) := by
    apply hv E P U H σ ho hH hσ hσ'
    intro q hq
    obtain ⟨g,hg,hl,hh,hd⟩ := ht'.2.2 q hq
    obtain ⟨p,hp,hpq⟩ := Set.mem_iUnion₂.mp hq
    exact ⟨(window_center_bound E p q hR he (data p (hT hp)).1 hs hs' hpq).trans hr,
      g,hg,(le_max_left _ _).trans (hl.trans (mul_le_mul_of_nonneg_right hk hHp.le)),hh.trans hk,hd⟩
  exact count_scaling hc hb hHp hσ ha
    (ht'.1.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hi))

#print axioms window_center_bound
#print axioms count_scaling
#print axioms finite_count_of_subfamilies
#print axioms regular_count_of_volume

end PaperII.Regular
end

/-! II520. Separation of the normalized rational-volume input from its
application to the particular ranges of the augmented state. -/
noncomputable section
namespace PaperII.Regular
open PaperI MeasureTheory

/-- The remaining six-coordinate volume implication, in the fixed rows of II479
and normalized tangent fields of II475. It requires the chart and Haar comparison
and the rational-volume argument of S506–525. No count of separated sets occurs
in this input. The minor is allowed to depend on the point. -/
def ProjectedVolume : Prop :=
  ∃ L : ℝ, 0 < L ∧
    ∀ (E : Sides) (P : Vec → ℝ) (U : Set Pose) (w : Out → ℝ) (V₀ κ : ℝ),
      IsOpen U → (∀ j, 0 < w j) → 0 < V₀ → 0 < κ →
      (∀ rows : Fin 6 ↪ Out, volume (rowBox w rows) ≤ ENNReal.ofReal V₀) →
      (∀ q ∈ U, ∃ g : Jet, Realizes P (frame E q) g ∧
        (∀ j, |aug g (tensor q.1) (tensor fun ij => rotationMatrix q.2 ij.1 ij.2) j| ≤ w j) ∧
        ∃ rows : Fin 6 ↪ Out,
          κ ≤ |((fixedJacobian E.e (shapeRatios E) g q.2).submatrix rows id).det|) →
      mu E U ≤ ENNReal.ofReal (L*V₀/κ)

/-- Application of the projected volume input at the thickened threshold σ/2.
In particular, the two factors 51 and 2 belong to the constant, and no H
power comes from the physical coordinates. -/
theorem normalized_volume_of_projected (hv : ProjectedVolume) : NormalizedVolume := by
  obtain ⟨L,hL,vol⟩ := hv
  intro B hB
  have hb : 0 < B := by linarith
  refine ⟨L*(2*B)^6*102^6, by positivity, fun E P U H σ ho hH hσ _ good => ?_⟩
  have hh : 0 < H := by linarith
  have hw (j : Out) : 0 < B * rowScale H j := by
    apply mul_pos hb
    unfold rowScale
    split <;> positivity
  have he : (L*(2*B)^6*102^6)*H^3/σ^6 =
      L*((2*B)^6*H^3)/(σ/2/51)^6 := by
    field_simp
    ring
  rw [he]
  apply vol E P U (fun j => B * rowScale H j) _ _ ho hw (by positivity) (by positivity)
    (rowBox_volume hb.le hH)
  intro q hq
  obtain ⟨hc,g,hg,hl,hg',hJ⟩ := good q hq
  exact ⟨g,hg,aug_coordinate_bound q g hB hc hl hg',
    fixed_six_projection E.e (shapeRatios E) g q.2 (by positivity) hJ⟩

#print axioms normalized_volume_of_projected

end PaperII.Regular
end
