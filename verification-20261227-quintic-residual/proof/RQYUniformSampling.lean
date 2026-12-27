import RQAPathBound

/-! Evaluation at a parameter commutes with polynomial coefficients over
continuous functions. This works also away from triangular matrices. -/
noncomputable section
open PaperII.RChart
open PaperI PaperII.RAChart
open PaperII.VChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.RYChart.Swap

theorem continuous_affine_entry {X : Type} [TopologicalSpace X]
    (L : X → Fin 3 → Fin 3 → ℝ) (b : X → Fin 3 → ℝ)
    (hL : ∀ i j, Continuous (fun x => L x i j))
    (hb : ∀ i, Continuous (fun x => b x i))
    {k : ℕ} (ν μ : MonomialIndex k) :
    Continuous (fun x => entry k (b x) (L x) ν μ) := by
  let u : Fin 3 → C(X,ℝ) := fun i => ⟨_,hb i⟩
  let v : Fin 3 → Fin 3 → C(X,ℝ) := fun i j => ⟨_,hL i j⟩
  let a : Fin 3 → MvPolynomial (Fin 3) C(X,ℝ) := fun i =>
    MvPolynomial.C (u i) + ∑ j, MvPolynomial.C (v i j) * MvPolynomial.X j
  let p := ∏ i : Fin 3, a i ^ (μ.val i).val
  let f := MvPolynomial.coeff (monomialExponent ν) p
  have hf (x : X) : f x = entry k (b x) (L x) ν μ := by
    let ev := (ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom
    change ev (MvPolynomial.coeff _ p) = _
    rw [← MvPolynomial.coeff_map]
    simp only [p,a,entry,affineCoordinate,map_prod,map_pow,map_add,map_sum,map_mul,
      MvPolynomial.map_C,MvPolynomial.map_X]
    rfl
  exact (show (fun x => f x) = (fun x => entry k (b x) (L x) ν μ) from funext hf) ▸
    (show Continuous (fun x => f x) from f.continuous)

#print axioms continuous_affine_entry
end PaperII.RYChart.Swap
end

/-! II1228–1273. Unrestricted affine samples in the original monomial basis.
Keep all nine linear entries and all three translation entries. -/
noncomputable section
open PaperII.RChart
open PaperI PaperII.RAChart
open PaperII.VChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.RYChart.Swap



def fullMinor (m : Model) (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ) :
    Matrix (Fin 55) (Fin 55) ℝ :=
  fun i j => entry 5 (b (literalRows m i).1) (L (literalRows m i).1)
    (literalRows m i).2 (inputEquiv j)

def FullClose (m : Model) (ε : ℝ) (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ) :=
  (∀ t i j, |L t i j - sourceLinear (modelStates m t) i j| ≤ ε) ∧
  (∀ t i, |b t i - sourceShift (modelStates m t) i| ≤ ε)

theorem full_restrict (m : Model) (h : Fin m.m → Fin 6 → ℝ) :
    fullMinor m (fun t => sourceLinear (h t)) (fun t => sourceShift (h t)) =
      minorMatrix m h := by
  funext i j
  rfl

theorem full_center (hTable : PaperII.RChart.CorrectTable) (m : Model) :
    |(fullMinor m (fun t => sourceLinear (modelStates m t))
      (fun t => sourceShift (modelStates m t))).det| = expected m := by
  rw [full_restrict]
  exact hTable m

#print axioms full_restrict
#print axioms full_center
end PaperII.RYChart.Swap
end

/-! The same selected rows work for every nearby full affine sample.
The radius controls the lower shear and diagonal entries as well. -/
noncomputable section
open PaperII.RChart
open PaperI PaperII.RAChart
open PaperII.VChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.RYChart.Swap

abbrev AffineData (m : Model) :=
  (Fin m.m → Fin 3 → Fin 3 → ℝ) × (Fin m.m → Fin 3 → ℝ)

def affineCenter (m : Model) : AffineData m :=
  (fun t => sourceLinear (modelStates m t),fun t => sourceShift (modelStates m t))

attribute [local irreducible] PaperII.VChart.inputIndex inputEquiv literalRows modelStatesQ

theorem full_entries_continuous (m : Model) :
    Continuous (fun g : AffineData m => fullMinor m g.1 g.2) := by
  have h : Continuous (fun g : AffineData m => fullMinor m g.1 g.2) := by
    exact continuous_pi fun i => continuous_pi fun j =>
      continuous_affine_entry (fun g : AffineData m => g.1 (literalRows m i).1)
        (fun g => g.2 (literalRows m i).1) (by intros;fun_prop)
        (by intros;fun_prop) (literalRows m i).2 (inputEquiv j)
  exact h

theorem FullClose.norm {m : Model} {δ : ℝ} (hδ : 0 ≤ δ)
    {L : Fin m.m → Fin 3 → Fin 3 → ℝ} {b : Fin m.m → Fin 3 → ℝ}
    (h : FullClose m δ L b) : ‖(L,b)-affineCenter m‖ ≤ δ := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro t
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact h.1 t i j
  · apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro t
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact h.2 t i

private theorem abs_margin {n : ℕ} (m : Model)
    (M : (Fin m.m → Fin 3 → Fin 3 → ℝ) → (Fin m.m → Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hc : Continuous (fun g : AffineData m => M g.1 g.2))
    (h₀ : |(M (fun t => sourceLinear (modelStates m t))
      (fun t => sourceShift (modelStates m t))).det| = expected m) :
    ∃ k : ℕ, ∀ P : ℝ, 2 ≤ P → ∀ L b, FullClose m (P^k)⁻¹ L b →
      expected m/2 ≤ |(M L b).det| := by
  let F := fun g : AffineData m => (M g.1 g.2).det
  have hF : Continuous F := (continuous_det_function n).comp hc
  have he : |F (affineCenter m)| = expected m := h₀
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    (hF.continuousAt (x:=affineCenter m)) _ (half_pos (expected_pos m))
  obtain ⟨K,hK⟩ := exists_uniform_inverse_power δ hδ
  refine ⟨K,?_⟩
  intro P hP L b hw
  have hd := hK P hP
  rw [Real.rpow_neg (by linarith),Real.rpow_natCast] at hd
  have hdist : dist (L,b) (affineCenter m) < δ := by
    rw [dist_eq_norm]
    exact (hw.norm (by positivity)).trans_lt hd
  have hv := h hdist
  rw [Real.dist_eq] at hv
  have hr := abs_sub_abs_le_abs_sub (F (affineCenter m)) (F (L,b))
  rw [he,abs_sub_comm] at hr
  change expected m/2 ≤ |F (L,b)|
  linarith only [hv,hr]

attribute [local irreducible] fullMinor
theorem full_margins (hTable : PaperII.RChart.CorrectTable) :
    ∃ k : Model → ℕ, ∀ (m : Model) (P : ℝ), 2 ≤ P →
      ∀ L b, FullClose m (P^(k m))⁻¹ L b →
        expected m/2 ≤ |(fullMinor m L b).det| := by
  exact Classical.axiomOfChoice fun m =>
    abs_margin m (fullMinor m) (full_entries_continuous m) (full_center hTable m)

#print axioms full_entries_continuous
#print axioms FullClose.norm
#print axioms abs_margin
#print axioms full_margins
end PaperII.RYChart.Swap
end

/-! Full affine conjugation preserves the row and column weights used
for the two explicit mixed and cubic model gains. -/
noncomputable section
open PaperII.RChart
open PaperI PaperII.RAChart
open PaperII.VChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.RYChart.Swap

attribute [local irreducible] PaperII.VChart.inputIndex inputEquiv literalRows modelStatesQ


variable (m : Model) (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ)

theorem full_entries (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    fullMinor m (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t)) =
      fun i j => (rowWeight s (literalRows m i).2)⁻¹ *
        (rowWeight s (inputEquiv j) * fullMinor m L b i j) := by
  funext i j
  simp only [fullMinor,entry_conjugate s hs]
  ring

attribute [local irreducible] fullMinor
theorem full_diagonal (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0) :
    (fullMinor m (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t))).det =
      (∏ a : Fin 3, s a ^ ((70:ℤ) - (exponents m a : ℤ))) * (fullMinor m L b).det := by
  exact PaperII.VChart.det_scale_of_entry_equality (fullMinor m L b)
    (fullMinor m (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t)))
    (fun i => (rowWeight s (literalRows m i).2)⁻¹)
    (fun j => rowWeight s (inputEquiv j))
    (∏ a : Fin 3, s a ^ ((70:ℤ) - (exponents m a : ℤ)))
    (full_entries m L b s hs) (minorMatrix_weight_factor m s hs)

theorem weight_character {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (∏ a : Fin 3, (![x,y,z] : Fin 3 → ℝ) a ^ ((70:ℤ) - (exponents m a : ℤ))) =
      m.factor x y z := by
  have hs : ∀ i, (![x,y,z] : Fin 3 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp [hx,hy,hz]
  have hq (i : Fin 3) :
      (![x,y,z] : Fin 3 → ℝ) i ^ ((70:ℤ) - (exponents m i : ℤ)) =
        (![x,y,z] : Fin 3 → ℝ) i ^ (70:ℕ) / (![x,y,z] : Fin 3 → ℝ) i ^ exponents m i :=
    zpow_natCast_sub_natCast₀ (hs i) 70 (exponents m i)
  simp only [hq,Fin.prod_univ_three,div_mul_div_comm]
  rfl

#print axioms full_entries
#print axioms full_diagonal
#print axioms weight_character
end PaperII.RYChart.Swap
end

noncomputable section
open PaperII.RChart
open PaperI PaperII.RAChart
open PaperII.VChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.RYChart.Swap

theorem conjugate_back (s : Fin 3 → ℝ) (hs : ∀ i, s i ≠ 0)
    (L : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → ℝ) :
    conjugateLinear s (conjugateLinear (fun i => (s i)⁻¹) L) = L ∧
      conjugateShift s (conjugateShift (fun i => (s i)⁻¹) b) = b := by
  constructor
  · ext i j
    simp only [conjugateLinear,Matrix.mul_diagonal,Matrix.diagonal_mul,inv_inv]
    field_simp [hs]
  · ext i
    simp only [conjugateShift,Matrix.mulVec_diagonal]
    field_simp [hs]

private theorem undo_diagonal (m : Model)
    (F : (Fin m.m → Fin 3 → Fin 3 → ℝ) → (Fin m.m → Fin 3 → ℝ) → ℝ)
    (hf : ∀ (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ) (s : Fin 3 → ℝ), (∀ i, s i ≠ 0) →
      F (fun t => conjugateLinear s (L t)) (fun t => conjugateShift s (b t)) =
        (∏ a : Fin 3, s a ^ ((70:ℤ) - (exponents m a : ℤ))) * F L b)
    (L : Fin m.m → Fin 3 → Fin 3 → ℝ)
    (b : Fin m.m → Fin 3 → ℝ) {x y z : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    F L b = m.factor x y z *
      F (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
        (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) := by
  let s : Fin 3 → ℝ := ![x,y,z]
  have hs : ∀ i, s i ≠ 0 := by
    intro i
    fin_cases i <;> simp [s,hx,hy,hz]
  have hi : (![x⁻¹,y⁻¹,z⁻¹] : Fin 3 → ℝ) = fun i => (s i)⁻¹ := by
    ext i
    fin_cases i <;> rfl
  have h := hf (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
    (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) ![x,y,z] hs
  rw [weight_character m hx hy hz] at h
  have hl (t : Fin m.m) : conjugateLinear ![x,y,z] (conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t)) = L t :=
    by rw [hi]; exact (conjugate_back s hs (L t) (b t)).1
  have hb (t : Fin m.m) : conjugateShift ![x,y,z] (conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) = b t :=
    by rw [hi]; exact (conjugate_back s hs (L t) (b t)).2
  rw [funext hl,funext hb] at h
  exact h

attribute [local irreducible] fullMinor
theorem full_minor_factor (m : Model) (L : Fin m.m → Fin 3 → Fin 3 → ℝ)
    (b : Fin m.m → Fin 3 → ℝ) {x y z : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (fullMinor m L b).det = m.factor x y z *
      (fullMinor m (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
        (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t))).det := by
  exact undo_diagonal m (fun a c => (fullMinor m a c).det) (full_diagonal m) L b hx hy hz

private theorem lower_gain {m : Model} {a b g Δ : ℝ} (he : a = g*b)
    (hb : expected m/2 ≤ |b|) (hg : Δ*2^90 ≤ |g|) : Δ ≤ |a| := by
  have h := (half_model m).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [he,abs_mul]
  rcases le_total 0 Δ with hd|hd
  · exact (le_mul_of_one_le_right hd h).trans
      (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hg (abs_nonneg _))
  exact hd.trans (mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem full_sampling (hTable : PaperII.RChart.CorrectTable) :
    ∃ k : Model → ℕ, ∀ (m : Model) (P : ℝ), 2 ≤ P →
    ∀ (H U V W B x y z Δ : ℝ), 0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B →
    AxisBounds B (m.first H U W) x → AxisBounds B (m.middle H U W) y →
    AxisBounds B (m.third H V W) z → Δ*2^90*B^370 ≤ m.gain H U V W →
    ∀ (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ),
    FullClose m (P^(k m))⁻¹ (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
      (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) → Δ ≤ |(fullMinor m L b).det| := by
  obtain ⟨k,hk⟩ := full_margins hTable
  refine ⟨k,?_⟩
  intro m P hP H U V W B x y z Δ hH hU hV hW hB hx hy hz hd L b hw
  obtain ⟨hx',hy',hz',hg⟩ := signed_threshold m hH hU hV hW hB hx hy hz hd
  exact lower_gain (full_minor_factor m L b hx' hy' hz') (hk m P hP _ _ hw) hg

#print axioms conjugate_back
#print axioms undo_diagonal
#print axioms full_minor_factor
#print axioms lower_gain
#print axioms full_sampling
end PaperII.RYChart.Swap
end

noncomputable section
open PaperII.RChart
open PaperI PaperII.RAChart
open PaperII.VChart (inputEquiv continuous_det_function exists_uniform_inverse_power)
open PaperI.SamplingScaling
namespace PaperII.RYChart.Swap

attribute [local irreducible] fullMinor

theorem uniform_sampling (hTable : PaperII.RChart.CorrectTable) :
    ∃ k : ℕ, ∀ (m : Model) (P : ℝ), 2 ≤ P →
    ∀ (H U V W B x y z Δ : ℝ), 0 < H → 0 < U → 0 < V → 0 < W → 1 ≤ B →
    AxisBounds B (m.first H U W) x → AxisBounds B (m.middle H U W) y →
    AxisBounds B (m.third H V W) z → Δ*2^90*B^370 ≤ m.gain H U V W →
    ∀ (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ),
    FullClose m (P^k)⁻¹ (fun t => conjugateLinear ![x⁻¹,y⁻¹,z⁻¹] (L t))
      (fun t => conjugateShift ![x⁻¹,y⁻¹,z⁻¹] (b t)) → Δ ≤ |(fullMinor m L b).det| := by
  obtain ⟨k,hk⟩ := full_sampling hTable
  refine ⟨Finset.univ.sup k,?_⟩
  intro m P hP H U V W B x y z Δ hH hU hV hW hB hx hy hz hd L b hw
  have hi : (P^(Finset.univ.sup k))⁻¹ ≤ (P^(k m))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (Finset.le_sup (Finset.mem_univ m)))
  exact hk m P hP H U V W B x y z Δ hH hU hV hW hB hx hy hz hd L b
    ⟨fun i j l => (hw.1 i j l).trans hi,fun i j => (hw.2 i j).trans hi⟩

#print axioms uniform_sampling
end PaperII.RYChart.Swap
end
