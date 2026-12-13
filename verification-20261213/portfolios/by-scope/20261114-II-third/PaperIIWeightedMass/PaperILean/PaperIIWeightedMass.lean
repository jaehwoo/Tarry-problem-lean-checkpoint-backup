import PaperILean.TensorContractionBounds
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! The full fixed adaptive family in Paper II II608–614. The proof of its
first moment uses the original centered lattice bumps separately at each radius. -/

noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators

namespace PaperII.WeightedMass

open PaperI

abbrev CenterIndex := Fin 3 → ℤ
abbrev PhysicalMatrix := Matrix (Fin 3) (Fin 3) ℝ

private def realIndex (n : CenterIndex) : PhysicalSpace := fun i => n i

/-- The actual physical center at precision `θ` and radius `r`. -/
def latticeCenter (spacing θ r : ℝ) (B : PhysicalMatrix) (n : CenterIndex) : PhysicalSpace :=
  (spacing * θ * r) • (B *ᵥ realIndex n)

/-- The fixed original bump, transported by its radius and frame. -/
def latticeCutoff (ψ : PhysicalSpace → ℝ) (spacing θ r : ℝ) (B : PhysicalMatrix)
    (n : CenterIndex) (x : PhysicalSpace) : ℝ :=
  ψ (r⁻¹ • (B⁻¹ *ᵥ (x - latticeCenter spacing θ r B n)))

/-- The absolute amplitude integral defining each fixed deterministic weight. -/
def massWeight (a : PhysicalSpace → ℂ) (ψ : PhysicalSpace → ℝ)
    (A spacing θ r : ℝ) (B : PhysicalMatrix) (n : CenterIndex) : ℝ :=
  A / |B.det| * ∫ x, ‖a x‖ * latticeCutoff ψ spacing θ r B n x ∂physicalMeasure

private def integerWindow (x R : ℝ) : Finset ℤ := Finset.Icc ⌊x - R⌋ ⌈x + R⌉

private theorem mem_integerWindow {x R : ℝ} {n : ℤ} (h : |x - (n : ℝ)| ≤ R) :
    n ∈ integerWindow x R := by
  rw [integerWindow, Finset.mem_Icc]
  have hL := Int.floor_le (x - R)
  have hU := Int.le_ceil (x + R)
  have ha := abs_le.mp h
  constructor
  · exact_mod_cast (show (⌊x - R⌋ : ℝ) ≤ n by linarith)
  · exact_mod_cast (show (n : ℝ) ≤ ⌈x + R⌉ by linarith)

private theorem integerWindow_card_le (x R : ℝ) (hR : 0 ≤ R) :
    ((integerWindow x R).card : ℝ) ≤ 2 * R + 3 := by
  have hL := Int.floor_le (x-R)
  have hU := Int.le_ceil (x+R)
  have hle : ⌊x-R⌋ ≤ ⌈x+R⌉ := by
    exact_mod_cast (hL.trans ((show x-R ≤ x+R by linarith).trans hU))
  have hcard := Int.card_Icc_of_le ⌊x-R⌋ ⌈x+R⌉ (by omega)
  have hreal := congrArg (fun i : ℤ => (i : ℝ)) hcard
  push_cast at hreal
  have hL' := Int.lt_floor_add_one (x - R)
  have hU' := Int.ceil_lt_add_one (x + R)
  unfold integerWindow
  linarith only [hreal, hL', hU']

private theorem coordinate_le_euclidean (v : PhysicalSpace) (i : Fin 3) :
    |v i| ≤ physicalEuclideanNorm v := by
  apply (sq_le_sq₀ (abs_nonneg _) (physicalEuclideanNorm_nonneg _)).mp
  rw [sq_abs, physicalEuclideanNorm, coordinateL2Norm_sq]
  exact Finset.single_le_sum (fun (j : Fin 3) _ => sq_nonneg (v j)) (Finset.mem_univ i)

private theorem cutoff_argument (spacing θ r : ℝ) (hr : r ≠ 0)
    (B : PhysicalMatrix) (hB : B.det ≠ 0) (n : CenterIndex) (x : PhysicalSpace) :
    r⁻¹ • (B⁻¹ *ᵥ (x - latticeCenter spacing θ r B n)) =
      r⁻¹ • (B⁻¹ *ᵥ x) - (spacing * θ) • realIndex n := by
  rw [latticeCenter, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), Matrix.one_mulVec, smul_sub, smul_smul]
  congr 2
  field_simp

private theorem inverse_lattice_box {ψ : PhysicalSpace → ℝ} {spacing θ r support : ℝ}
    (hspacing : 0 < spacing) (hθ : 0 < θ) (hr : 0 < r) (B : PhysicalMatrix)
    (hB : B.det ≠ 0) (hsupport : ∀ u, support < physicalEuclideanNorm u → ψ u = 0)
    (n : CenterIndex) (x : PhysicalSpace)
    (hne : latticeCutoff ψ spacing θ r B n x ≠ 0) :
    n ∈ Fintype.piFinset (fun i : Fin 3 =>
      integerWindow ((r⁻¹ • (B⁻¹ *ᵥ x)) i / (spacing * θ)) (support / (spacing * θ))) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hn := le_of_not_gt (fun h => hne (hsupport _ h))
  rw [cutoff_argument spacing θ r hr.ne' B hB n x] at hn
  have hi := (coordinate_le_euclidean _ i).trans hn
  change |(r⁻¹ • (B⁻¹ *ᵥ x)) i - (spacing * θ) * (n i : ℝ)| ≤ support at hi
  apply mem_integerWindow
  have hs : 0 < spacing * θ := mul_pos hspacing hθ
  have he : (r⁻¹ • (B⁻¹ *ᵥ x)) i / (spacing * θ) - (n i : ℝ) =
      ((r⁻¹ • (B⁻¹ *ᵥ x)) i - (spacing * θ) * (n i : ℝ)) / (spacing * θ) := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hi hs.le

private theorem bump_sum_bound (ψ : PhysicalSpace → ℝ) {spacing θ r support : ℝ}
    (hspacing : 0 < spacing) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hr : 0 < r) (hs : 0 ≤ support)
    (B : PhysicalMatrix) (hB : B.det ≠ 0) (centers : Finset CenterIndex)
    (hψ : ∀ u, ψ u ≤ 1) (hsupport : ∀ u, support < physicalEuclideanNorm u → ψ u = 0)
    (x : PhysicalSpace) :
    ∑ n ∈ centers, latticeCutoff ψ spacing θ r B n x ≤
      (2 * support / spacing + 3)^3 * θ⁻¹ ^ 3 := by
  classical
  let R := support / (spacing * θ)
  let cube := Fintype.piFinset (fun i : Fin 3 => integerWindow
    ((r⁻¹ • (B⁻¹ *ᵥ x)) i / (spacing * θ)) R)
  let nz := centers.filter (fun n => latticeCutoff ψ spacing θ r B n x ≠ 0)
  have hsub : nz ⊆ cube := fun n hn => inverse_lattice_box hspacing hθ hr B hB hsupport n x
    (Finset.mem_filter.mp hn).2
  have hcard : ((cube.card : ℕ) : ℝ) ≤ (2 * R + 3)^3 := by
    unfold cube
    rw [Fintype.card_piFinset, Nat.cast_prod]
    convert Finset.prod_le_prod (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      (Nat.cast_nonneg ((integerWindow ((r⁻¹ • (B⁻¹ *ᵥ x)) i / (spacing * θ)) R).card) : (0 : ℝ) ≤ _))
      (fun i _ => integerWindow_card_le ((r⁻¹ • (B⁻¹ *ᵥ x)) i / (spacing * θ)) R (by dsimp [R]; positivity)) using 1
    simp
  have hR : 2 * R + 3 ≤ (2 * support / spacing + 3) * θ⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hθ).mpr
    have he : 2 * R * θ = 2 * support / spacing := by dsimp [R]; field_simp; ring
    nlinarith only [he, hθ₁]
  calc
    ∑ n ∈ centers, latticeCutoff ψ spacing θ r B n x =
        ∑ n ∈ nz, latticeCutoff ψ spacing θ r B n x := by
      rw [Finset.sum_filter]
      congr 1
      ext n
      split_ifs <;> simp_all
    _ ≤ ∑ _ ∈ nz, (1 : ℝ) := Finset.sum_le_sum fun n _ => hψ _
    _ = (nz.card : ℝ) := by simp
    _ ≤ (cube.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (2 * R + 3)^3 := hcard
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by dsimp [R]; positivity) hR 3

private theorem cutoff_continuous (ψ : PhysicalSpace → ℝ) (hψ : Continuous ψ)
    (spacing θ r : ℝ) (B : PhysicalMatrix) (n : CenterIndex) :
    Continuous (latticeCutoff ψ spacing θ r B n) := by
  have hl : Continuous (fun x : PhysicalSpace => B⁻¹ *ᵥ x) :=
    (Matrix.mulVecLin (B⁻¹ : PhysicalMatrix)).continuous_of_finiteDimensional
  exact hψ.comp (((continuous_const_smul r⁻¹).comp hl).comp
    (continuous_id.sub continuous_const))

private theorem integrable_amplitude_norm (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a) :
    Integrable (fun x => ‖a x‖) physicalMeasure := by
  letI : IsFiniteMeasureOnCompacts physicalMeasure :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure PhysicalSpace))
  exact ha.1.continuous.norm.integrable_of_hasCompactSupport ha.2.norm

private theorem integrable_amplitude_cutoff (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a)
    (ψ : PhysicalSpace → ℝ) (hψc : Continuous ψ)
    (spacing θ r : ℝ) (B : PhysicalMatrix) (n : CenterIndex) :
    Integrable (fun x => ‖a x‖ * latticeCutoff ψ spacing θ r B n x) physicalMeasure := by
  letI : IsFiniteMeasureOnCompacts physicalMeasure :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure PhysicalSpace))
  exact (ha.1.continuous.norm.mul (cutoff_continuous ψ hψc spacing θ r B n)).integrable_of_hasCompactSupport
    ha.2.norm.mul_right

private theorem first_moment_cutoffs
    (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a)
    (ψ : PhysicalSpace → ℝ) (hψc : Continuous ψ) (hψ : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {spacing θ r support : ℝ}
    (hspacing : 0 < spacing) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hr : 0 < r) (hs : 0 ≤ support)
    (hsupport : ∀ u, support < physicalEuclideanNorm u → ψ u = 0)
    (B : PhysicalMatrix) (hB : B.det ≠ 0) (centers : Finset CenterIndex) :
    ∑ n ∈ centers, (∫ x, ‖a x‖ * latticeCutoff ψ spacing θ r B n x ∂physicalMeasure) ≤
      ((2 * support / spacing + 3)^3 * θ⁻¹ ^ 3) * (∫ x, ‖a x‖ ∂physicalMeasure) := by
  let D := (2 * support / spacing + 3)^3 * θ⁻¹ ^ 3
  let f : CenterIndex → PhysicalSpace → ℝ :=
    fun n x => ‖a x‖ * latticeCutoff ψ spacing θ r B n x
  have hi (n : CenterIndex) : Integrable (f n) physicalMeasure :=
    integrable_amplitude_cutoff a ha ψ hψc spacing θ r B n
  change ∑ n ∈ centers, (∫ x, f n x ∂physicalMeasure) ≤ D * (∫ x, ‖a x‖ ∂physicalMeasure)
  rw [← integral_finset_sum centers (fun n _ => hi n), ← integral_const_mul]
  apply integral_mono (integrable_finset_sum centers (fun n _ => hi n))
    ((integrable_amplitude_norm a ha).const_mul D)
  intro x
  dsimp only [f]
  rw [← Finset.mul_sum, mul_comm D]
  exact mul_le_mul_of_nonneg_left (bump_sum_bound ψ hspacing hθ hθ₁ hr hs B hB centers
    (fun u => (hψ u).2) hsupport x) (norm_nonneg _)

/-- The original ordered singular-frame matrix (B=OE). -/
def frameMatrix (e : PhysicalSpace) (O : PhysicalMatrix) : PhysicalMatrix :=
  O * Matrix.diagonal e

private theorem frame_abs_det (e : PhysicalSpace) (he : ∀ i, 0 < e i)
    (O : PhysicalMatrix) (hO : O.det = 1) :
    |(frameMatrix e O).det| = e 0 * e 1 * e 2 := by
  rw [frameMatrix, Matrix.det_mul, hO, one_mul, Matrix.det_diagonal, Fin.prod_univ_three]
  rw [abs_of_pos (mul_pos (mul_pos (he 0) (he 1)) (he 2))]

private theorem sum_center_weights
    (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a)
    (ψ : PhysicalSpace → ℝ) (hψc : Continuous ψ) (hψ : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    {A spacing θ r support p : ℝ} (hA : 0 ≤ A)
    (hspacing : 0 < spacing) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hr : 0 < r) (hs : 0 ≤ support)
    (hsupport : ∀ u, support < physicalEuclideanNorm u → ψ u = 0)
    (B : PhysicalMatrix) (hB : B.det ≠ 0) (centers : Finset CenterIndex) :
    ∑ n ∈ centers, massWeight a ψ A spacing θ r B n * |B.det| ^ (p - 15) ≤
      (A * (2 * support / spacing + 3)^3 * (∫ x, ‖a x‖ ∂physicalMeasure)) *
        θ⁻¹ ^ 3 * |B.det| ^ (p - 16) := by
  have hv : 0 < |B.det| := abs_pos.mpr hB
  let c := (2 * support / spacing + 3)^3
  let i := ∫ x, ‖a x‖ ∂physicalMeasure
  have hfirst := first_moment_cutoffs a ha ψ hψc hψ hspacing hθ hθ₁ hr hs hsupport B hB centers
  have hpowers : |B.det| ^ (p - 15) = |B.det| ^ (p - 16) * |B.det| := by
    rw [show p - 15 = (p - 16) + 1 by ring, Real.rpow_add_one hv.ne']
  have hrewrite (n : CenterIndex) :
      massWeight a ψ A spacing θ r B n * |B.det| ^ (p - 15) =
        (A * |B.det| ^ (p - 16)) *
          (∫ x, ‖a x‖ * latticeCutoff ψ spacing θ r B n x ∂physicalMeasure) := by
    rw [massWeight, hpowers]
    field_simp
    ring
  calc
    _ = (A * |B.det| ^ (p - 16)) * ∑ n ∈ centers,
        (∫ x, ‖a x‖ * latticeCutoff ψ spacing θ r B n x ∂physicalMeasure) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => hrewrite n
    _ ≤ (A * |B.det| ^ (p - 16)) * (c * θ⁻¹ ^ 3 * i) :=
      mul_le_mul_of_nonneg_left hfirst (mul_nonneg hA (Real.rpow_nonneg hv.le _))
    _ = _ := by dsimp only [c,i]; ring

private theorem dyadic_volume_comparison (p : ℝ) (hp : 18 < p)
    (δ e : PhysicalSpace) (hδ : ∀ i, 0 < δ i) (he : ∀ i, 0 < e i)
    (hupper : ∀ i, e i ≤ 2 * δ i) :
    (e 0 * e 1 * e 2) ^ (p - 16) ≤ 8 ^ (p - 16) * (δ 0 * δ 1 * δ 2) ^ (p - 16) := by
  have hb : e 0 * e 1 * e 2 ≤ (2 * δ 0 * (2 * δ 1)) * (2 * δ 2) :=
    mul_le_mul (mul_le_mul (hupper 0) (hupper 1) (he 1).le (mul_nonneg two_pos.le (hδ 0).le)) (hupper 2)
      (he 2).le (mul_nonneg (mul_nonneg two_pos.le (hδ 0).le) (mul_nonneg two_pos.le (hδ 1).le))
  rw [show (2 * δ 0 * (2 * δ 1)) * (2 * δ 2) = 8 * (δ 0 * δ 1 * δ 2) by ring] at hb
  rw [← Real.mul_rpow (show 0 ≤ (8 : ℝ) by norm_num) (mul_pos (mul_pos (hδ 0) (hδ 1)) (hδ 2)).le]
  exact Real.rpow_le_rpow (mul_pos (mul_pos (he 0) (he 1)) (he 2)).le hb (by linarith)

private theorem dyadic_aspect_comparison
    (δ e : PhysicalSpace) (hδ : ∀ i, 0 < δ i) (he : ∀ i, 0 < e i)
    (hlower : ∀ i, δ i / 2 ≤ e i) (hupper : ∀ i, e i ≤ 2 * δ i) :
    (e 2 / e 0)^2 ≤ 16 * (δ 2 / δ 0)^2 := by
  have hdiv : e 2 / e 0 ≤ 2 * δ 2 / (δ 0 / 2) :=
    div_le_div₀ (mul_pos two_pos (hδ 2)).le (hupper 2) (div_pos (hδ 0) two_pos) (hlower 0)
  have h := pow_le_pow_left₀ (div_pos (he 2) (he 0)).le hdiv 2
  convert h using 1
  ring

/-- The exact product of the three coarse powers in II604. -/
def coarseWeight (p : ℝ) (δ : PhysicalSpace) : ℝ :=
  δ 0 ^ (p - 18) * δ 1 ^ (p - 16) * δ 2 ^ (p - 14)

private theorem coarseWeight_eq (p : ℝ) (δ : PhysicalSpace) (hδ : ∀ i, 0 < δ i) :
    (δ 0 * δ 1 * δ 2) ^ (p - 16) * (δ 2 / δ 0)^2 = coarseWeight p δ := by
  rw [coarseWeight, Real.mul_rpow (mul_pos (hδ 0) (hδ 1)).le (hδ 2).le,
    Real.mul_rpow (hδ 0).le (hδ 1).le, div_pow,
    show p - 18 = (p - 16) - 2 by ring, show p - 14 = (p - 16) + 2 by ring,
    Real.rpow_sub (hδ 0) (p - 16) 2, Real.rpow_add (hδ 2) (p - 16) 2,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, Real.rpow_natCast]
  ring

/-- The mass estimate II608–614 before selection, on the actual deterministic
finite adaptive catalogue. The radius bins may be any positive radii and
the formula remains uniform in their sizes. -/
theorem weighted_mass_bound
    (p : ℝ) (hp : 18 < p) (a : PhysicalSpace → ℂ) (ha : SmoothCompactAmplitude a)
    (ψ : PhysicalSpace → ℝ) (hψc : Continuous ψ)
    (hψ : ∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)
    (A spacing support shapeCount orientCount : ℝ) (hA : 0 ≤ A)
    (hspacing : 0 < spacing) (hsupport₀ : 0 ≤ support)
    (hsupport : ∀ u, support < physicalEuclideanNorm u → ψ u = 0)
    (hS : 0 ≤ shapeCount) (hO : 0 ≤ orientCount) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (θ : ℝ) (_ : 0 < θ) (_ : θ ≤ 1) (δ : PhysicalSpace)
        (_ : ∀ i, 0 < δ i) (I : Type) [DecidableEq I]
        (shapes : Finset I) (e : I → PhysicalSpace) (orientations : I → Finset PhysicalMatrix)
        (radii : Finset ℤ) (radius : ℤ → ℝ) (T : ℕ)
        (centers : ℤ → I → PhysicalMatrix → Finset CenterIndex),
      (∀ b ∈ radii, 0 < radius b) → radii.card ≤ T →
      (shapes.card : ℝ) ≤ shapeCount * θ⁻¹ ^ 3 →
      (∀ f ∈ shapes, ∀ i, δ i / 2 ≤ e f i ∧ e f i ≤ 2 * δ i) →
      (∀ f ∈ shapes, ((orientations f).card : ℝ) ≤
         orientCount * θ⁻¹ ^ 3 * (e f 2 / e f 0)^2) →
      (∀ f ∈ shapes, ∀ O ∈ orientations f, O.det = 1) →
      (∑ b ∈ radii, ∑ f ∈ shapes, ∑ O ∈ orientations f, ∑ n ∈ centers b f O,
        massWeight a ψ A spacing θ (radius b) (frameMatrix (e f) O) n *
          |(frameMatrix (e f) O).det| ^ (p - 15)) ≤
        C * (T : ℝ) * θ⁻¹ ^ 9 * coarseWeight p δ := by
  classical
  let mass := A * (2 * support / spacing + 3)^3 * (∫ x, ‖a x‖ ∂physicalMeasure)
  let scale := mass * 8 ^ (p - 16)
  let K := scale * (16 * orientCount) * shapeCount
  have hmass : 0 ≤ mass := by
    dsimp only [mass]
    exact mul_nonneg (mul_nonneg hA (pow_nonneg (by positivity) _))
      (integral_nonneg fun _ => norm_nonneg _)
  have hscale : 0 ≤ scale := mul_nonneg hmass (by positivity)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hscale (by positivity)) hS
  refine ⟨K + 1, by linarith, ?_⟩
  intro θ hθ hθ₁ δ hδ I _ shapes e orientations radii radius T centers hb hT hShapes hDyad hOrients hDet
  let vD := δ 0 * δ 1 * δ 2
  let J := θ⁻¹ ^ 3
  let w := coarseWeight p δ
  let D := scale * J * vD ^ (p - 16)
  let E := 16 * orientCount * J * (δ 2 / δ 0)^2
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hscale hJ)
    (Real.rpow_nonneg (mul_pos (mul_pos (hδ 0) (hδ 1)) (hδ 2)).le _)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hw : 0 ≤ w := by
    unfold w coarseWeight
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hδ 0).le _) (Real.rpow_nonneg (hδ 1).le _))
      (Real.rpow_nonneg (hδ 2).le _)
  have horientBound (f : I) (hf : f ∈ shapes) :
      ((orientations f).card : ℝ) ≤ E := by
    have hef (i : Fin 3) : 0 < e f i := (div_pos (hδ i) two_pos).trans_le (hDyad f hf i).1
    refine (hOrients f hf).trans ?_
    have h := mul_le_mul_of_nonneg_left
      (dyadic_aspect_comparison δ (e f) hδ hef (fun i => (hDyad f hf i).1) (fun i => (hDyad f hf i).2))
      (mul_nonneg hO hJ)
    dsimp only [E,J] at *
    convert h using 1
    ring
  have hcenterBound (b : ℤ) (hb' : b ∈ radii) (f : I) (hf : f ∈ shapes)
      (O : PhysicalMatrix) (hO' : O ∈ orientations f) :
      (∑ n ∈ centers b f O, massWeight a ψ A spacing θ (radius b) (frameMatrix (e f) O) n *
          |(frameMatrix (e f) O).det| ^ (p - 15)) ≤ D := by
    have hef (i : Fin 3) : 0 < e f i := (div_pos (hδ i) two_pos).trans_le (hDyad f hf i).1
    let B := frameMatrix (e f) O
    have hv := frame_abs_det (e f) hef O (hDet f hf O hO')
    have hB : B.det ≠ 0 := abs_pos.mp (hv.symm.trans_gt (mul_pos (mul_pos (hef 0) (hef 1)) (hef 2)))
    refine (sum_center_weights a ha ψ hψc hψ hA hspacing hθ hθ₁ (hb b hb') hsupport₀
      hsupport B hB (centers b f O)).trans ?_
    change mass * J * |B.det| ^ (p - 16) ≤ D
    rw [show |B.det| = e f 0 * e f 1 * e f 2 from hv]
    have hvb := dyadic_volume_comparison p hp δ (e f) hδ hef (fun i => (hDyad f hf i).2)
    dsimp only [D,scale,vD]
    convert mul_le_mul_of_nonneg_left hvb (mul_nonneg hmass hJ) using 1
    ring
  have hframes (b : ℤ) (hb' : b ∈ radii) (f : I) (hf : f ∈ shapes) :
      (∑ O ∈ orientations f, ∑ n ∈ centers b f O,
        massWeight a ψ A spacing θ (radius b) (frameMatrix (e f) O) n *
          |(frameMatrix (e f) O).det| ^ (p - 15)) ≤ E * D := by
    calc
      _ ≤ ∑ _ ∈ orientations f, D := Finset.sum_le_sum fun O hO' => hcenterBound b hb' f hf O hO'
      _ = ((orientations f).card : ℝ) * D := by simp
      _ ≤ E * D := mul_le_mul_of_nonneg_right (horientBound f hf) hD
  have hshapes (b : ℤ) (hb' : b ∈ radii) :
      (∑ f ∈ shapes, ∑ O ∈ orientations f, ∑ n ∈ centers b f O,
        massWeight a ψ A spacing θ (radius b) (frameMatrix (e f) O) n *
          |(frameMatrix (e f) O).det| ^ (p - 15)) ≤ shapeCount * J * (E * D) := by
    calc
      _ ≤ ∑ _ ∈ shapes, E * D := Finset.sum_le_sum fun f hf => hframes b hb' f hf
      _ = (shapes.card : ℝ) * (E * D) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hShapes (mul_nonneg hE hD)
  calc
    _ ≤ ∑ _ ∈ radii, shapeCount * J * (E * D) := Finset.sum_le_sum hshapes
    _ = (radii.card : ℝ) * (shapeCount * J * (E * D)) := by simp
    _ ≤ (T : ℝ) * (shapeCount * J * (E * D)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (mul_nonneg (mul_nonneg hS hJ) (mul_nonneg hE hD))
    _ = K * (T : ℝ) * θ⁻¹ ^ 9 * w := by
      have hw' : vD ^ (p - 16) * (δ 2 / δ 0)^2 = w := coarseWeight_eq p δ hδ
      dsimp only [K,J,E,D]
      rw [← hw']
      ring
    _ ≤ (K + 1) * (T : ℝ) * θ⁻¹ ^ 9 * w := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg T))
          (by positivity)) hw

end PaperII.WeightedMass
