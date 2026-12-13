import PaperILean.GaussAtlasModelNonsingular

/-! Uniform two-chart choice at the exact quadratic comparison models. -/

noncomputable section
namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open StrongAtlasFixedInjectivity (rowExponent)
open IteratedNormalFiltrationBasis (FullIndex)
open NormalFiltrationComplete (Orders factorialFactor tau)
open scoped BigOperators

/-- Fixed finite polynomial evaluation is polynomially Lipschitz on each
bounded box, with a single constant and exponent for all its points. -/
theorem polynomialEvaluation_bounded_Lipschitz {ι : Type} [Fintype ι]
    (P : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ H : ℝ, 1 ≤ H →
      ∀ x y : ι → ℝ, ‖x‖ ≤ H → ‖y‖ ≤ H →
      |eval x P| ≤ C*H^d ∧ |eval x P-eval y P| ≤ C*H^d*‖x-y‖ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨max 1 |a|,le_max_left _ _,0,?_⟩
    intro H hH x y hx hy
    simp only [eval_C,pow_zero,mul_one,sub_self,abs_zero]
    exact ⟨le_max_right _ _,mul_nonneg (zero_le_one.trans (le_max_left _ _)) (norm_nonneg _)⟩
  | add P Q hP hQ =>
    obtain ⟨C,hC,d,hP⟩ := hP
    obtain ⟨D,hD,e,hQ⟩ := hQ
    refine ⟨C+D,by linarith,d+e,?_⟩
    intro H hH x y hx hy
    have hd : H^d ≤ H^(d+e) := pow_le_pow_right₀ hH (Nat.le_add_right _ _)
    have he : H^e ≤ H^(d+e) := pow_le_pow_right₀ hH (Nat.le_add_left _ _)
    have hCG := mul_le_mul_of_nonneg_left hd (zero_le_one.trans hC)
    have hDG := mul_le_mul_of_nonneg_left he (zero_le_one.trans hD)
    obtain ⟨hPx,hPxy⟩ := hP H hH x y hx hy
    obtain ⟨hQx,hQxy⟩ := hQ H hH x y hx hy
    constructor
    · rw [map_add]
      exact (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hPx.trans hCG) (hQx.trans hDG))
    · rw [map_add,map_add,show eval x P + eval x Q - (eval y P + eval y Q) =
          (eval x P-eval y P)+(eval x Q-eval y Q) by ring]
      apply (abs_add_le _ _).trans
      rw [add_mul,add_mul]
      exact add_le_add (hPxy.trans (mul_le_mul_of_nonneg_right hCG (norm_nonneg _)))
        (hQxy.trans (mul_le_mul_of_nonneg_right hDG (norm_nonneg _)))
  | mul_X P i hP =>
    obtain ⟨C,hC,d,hP⟩ := hP
    refine ⟨2*C,by linarith,d+1,?_⟩
    intro H hH x y hx hy
    have hxi : |x i| ≤ H := (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hx
    have hyi : |y i| ≤ H := (Real.norm_eq_abs (y i) ▸ norm_le_pi_norm y i).trans hy
    have hxyi : |x i-y i| ≤ ‖x-y‖ := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (x-y) i
    obtain ⟨hPx,hPxy⟩ := hP H hH x y hx hy
    obtain ⟨hPy,_⟩ := hP H hH y x hy hx
    have hH0 := zero_le_one.trans hH
    have hM : 0 ≤ C*H^d := by positivity
    constructor
    · rw [map_mul,eval_X,abs_mul,pow_succ]
      have hh := mul_le_mul hPx hxi (abs_nonneg _) hM
      nlinarith only [hh,mul_nonneg hM hH0]
    · rw [map_mul,map_mul,eval_X,eval_X,
        show eval x P * x i - eval y P * y i =
          (eval x P-eval y P)*x i + eval y P*(x i-y i) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,pow_succ]
      have h₁ := mul_le_mul hPxy hxi (abs_nonneg _) (mul_nonneg hM (norm_nonneg (x-y)))
      have h₂ := mul_le_mul hPy hxyi (abs_nonneg _) hM
      calc
        _ ≤ (C*H^d*‖x-y‖)*H + C*H^d*‖x-y‖ := add_le_add h₁ h₂
        _ ≤ (C*H^d*‖x-y‖)*H + (C*H^d*‖x-y‖)*H := by
          exact add_le_add_left (le_mul_of_one_le_right (mul_nonneg hM (norm_nonneg _)) hH) _
        _ = _ := by ring

private abbrev ModelParameters := MvPolynomial (Fin 3) ℝ
private abbrev ModelBinary := MvPolynomial (Fin 2) ModelParameters

private def symbolicQuadratic : ModelBinary :=
  C (X (0 : Fin 3)) * X (0 : Fin 2)^2 + C (X (1 : Fin 3)) * X 0 * X 1 + C (X (2 : Fin 3)) * X 1^2

private def symbolicRestriction (k r : ℕ) (c : FullIndex k) : ModelBinary :=
  C ((c.val 0).descFactorial r : ModelParameters) *
    (symbolicQuadratic ^ (c.val 0-r) * X 0 ^ c.val 1 * X 1 ^ c.val 2)

private theorem symbolicRestriction_eval (k r : ℕ) (c : FullIndex k) (x : Fin 3 → ℝ) :
    MvPolynomial.map (eval x) (symbolicRestriction k r c) = modelRestriction k r (x 0) (x 1) (x 2) c := by
  rw [modelRestriction_expansion]
  simp [symbolicRestriction,symbolicQuadratic,quadraticGraph]

private def symbolicMatrix (k : ℕ) (w : Bool) : Matrix (Rows k) (Rows k) ModelParameters :=
  fun a a' => coeff (rowExponent (rowPair w a).1 (rowPair w a).2)
    (symbolicRestriction k a.1.val (coefficientGauge k a'))

theorem baseDet_polynomial (k : ℕ) (w : Bool) : ∃ P : ModelParameters, ∀ x : Fin 3 → ℝ,
    eval x P = atlasDet (coefficientGauge k) (modelBaseMatrix k w (x 0) (x 1) (x 2)) := by
  classical
  refine ⟨(symbolicMatrix k w).det,fun x => ?_⟩
  rw [RingHom.map_det,atlasDet]
  apply congrArg Matrix.det
  ext a a'
  change eval x (coeff (rowExponent (rowPair w a).1 (rowPair w a).2)
    (symbolicRestriction k a.1.val (coefficientGauge k a'))) = _
  rw [← MvPolynomial.coeff_map,symbolicRestriction_eval]
  rfl

end PaperI.GaussAtlas

namespace PaperI.GaussAtlas

open MvPolynomial StrongAtlas StrongAtlasActualConstantColumn
open NormalFiltrationComplete (Orders factorialFactor tau)
open scoped BigOperators

private theorem factorialFactor_one_le (k : ℕ) : 1 ≤ factorialFactor k := by
  unfold factorialFactor
  calc
    1 = ∏ r : Orders k, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun r _ =>
      one_le_pow₀ (by exact_mod_cast Nat.factorial_pos r.val))

private theorem bound_mixed_coefficient {H A B C' : ℝ} (hH : 1 ≤ H)
    (hC : |C'| ≤ H) (hdet : H⁻¹ ≤ |4*A*C'-B^2|)
    (hA : |A| ≤ (8*H^2)⁻¹) : (2*H)⁻¹ ≤ |B| := by
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have ht : |4*A*C'| ≤ (2*H)⁻¹ := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    calc
      _ ≤ 4*((8*H^2)⁻¹)*H := by gcongr
      _ = _ := by field_simp; ring
  have hu : |4*A*C'-B^2| ≤ |4*A*C'|+|B|^2 := by
    simpa only [← abs_pow] using abs_sub (4*A*C') (B^2)
  have h₂ : (2*H)⁻¹ + (2*H)⁻¹ = H⁻¹ := by rw [mul_inv]; ring
  have hbSq : (2*H)⁻¹ ≤ |B|^2 := by linarith only [hdet,ht,hu,h₂]
  by_cases hb : (2*H)⁻¹ ≤ |B|
  · exact hb
  have hlt : |B| < (2*H)⁻¹ := lt_of_not_ge hb
  have hL : (2*H)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hB1 : |B| ≤ 1 := hlt.le.trans hL
  have hsq : |B|^2 ≤ |B| := by simpa only [pow_two] using mul_le_of_le_one_right (abs_nonneg B) hB1
  exact (hb (hbSq.trans hsq)).elim

private theorem pointNorm_le {H A B C' : ℝ} (hH : 0 ≤ H) (hA : |A| ≤ H)
    (hB : |B| ≤ H) (hC : |C'| ≤ H) : ‖(![A,B,C'] : Fin 3 → ℝ)‖ ≤ H := by
  apply (pi_norm_le_iff_of_nonneg hH).mpr
  intro i
  fin_cases i
  · simpa [Real.norm_eq_abs] using hA
  · simpa [Real.norm_eq_abs] using hB
  · simpa [Real.norm_eq_abs] using hC

private theorem pointNorm_arm (A B C' : ℝ) :
    ‖(![A,B,C'] : Fin 3 → ℝ) - ![0,B,C']‖ ≤ |A| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg A)).mpr
  intro i
  fin_cases i <;> simp [Real.norm_eq_abs]

private theorem graphScaling_le (k : ℕ) (n : Orders k) (H κ : ℝ)
    (hH : 1 ≤ H) (hκ : κ ≠ 0) (hκH : |κ| ≤ H) :
    H⁻¹ ^ Fintype.card (Rows k) ≤ ∏ a : Rows k, |if a.1.val = n.val then -κ⁻¹ else 1| := by
  rw [← Finset.card_univ,← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => inv_nonneg.mpr (zero_le_one.trans hH)) (fun a _ => ?_)
  by_cases ha : a.1.val = n.val
  · simpa only [if_pos ha,abs_neg,abs_inv] using inv_anti₀ (abs_pos.mpr hκ) hκH
  · simpa only [if_neg ha,abs_one] using inv_le_one_of_one_le₀ hH

/-- Conditioned elliptic and mixed choices on the same reference axes.
This is a uniform inverse-polynomial lower bound expressed with explicit
positive tolerances rather than a local continuity radius. -/
theorem affineModel_conditioned (k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ s : ℕ,
    ∀ (H A B C' κ ℓ r₀ : ℝ) (e : Tangent) (φ : ℕ → ℝ) (n : Orders k),
      1 ≤ H → |A| ≤ H → |B| ≤ H → |C'| ≤ H → H⁻¹ ≤ |4*A*C'-B^2| →
      κ ≠ 0 → |κ| ≤ H → 1 ≤ n.val →
      let q := min ((8*H^2)⁻¹) ((2*H)⁻¹^tau k / (2*D*H^s))
      ∃ w : Bool, H⁻¹^Fintype.card (Rows k) * min (q^tau k) ((2*H)⁻¹^tau k/2) ≤
        |atlasDet (coefficientGauge k) (modelMovingMatrix k n w A B C' κ ℓ r₀ e φ)| := by
  obtain ⟨P,hP⟩ := baseDet_polynomial k false
  obtain ⟨D,hD,s,hLip⟩ := polynomialEvaluation_bounded_Lipschitz P
  refine ⟨D,hD,s,?_⟩
  intro H A B C' κ ℓ r₀ e φ n hH hA hB hC hΔ hκ hκH hn
  dsimp only
  let q := min ((8*H^2)⁻¹) ((2*H)⁻¹^tau k / (2*D*H^s))
  let factor := H⁻¹^Fintype.card (Rows k)
  let δ := (2*H)⁻¹^tau k
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hq : 0 < q := by dsimp [q]; exact lt_min (by positivity) (by positivity)
  have hscale := graphScaling_le k n H κ hH hκ hκH
  by_cases hlarge : q ≤ |A|
  · have hA0 := abs_pos.mp (hq.trans_le hlarge)
    refine ⟨true,?_⟩
    change factor * min (q^tau k) (δ/2) ≤ _
    rw [affine_model_weighted_det k n hn A B C' κ ℓ r₀ e φ hA0]
    have hFact := factorialFactor_one_le k
    have hprod : 0 ≤ ∏ a : Rows k, |if a.1.val = n.val then -κ⁻¹ else 1| := by positivity
    calc
      _ ≤ factor * q^tau k := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (∏ a : Rows k, |if a.1.val = n.val then -κ⁻¹ else 1|) * |A|^tau k :=
        mul_le_mul hscale (pow_le_pow_left₀ hq.le hlarge _) (by positivity) hprod
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hprod hFact) (pow_nonneg (abs_nonneg A) _)
  · have hsmall : |A| < q := lt_of_not_ge hlarge
    have hBmin := bound_mixed_coefficient hH hC hΔ (hsmall.le.trans (min_le_left _ _))
    have hB0 : B ≠ 0 := abs_pos.mp ((by positivity : 0 < (2*H)⁻¹).trans_le hBmin)
    let J := atlasDet (coefficientGauge k) (modelBaseMatrix k false A B C')
    let J₀ := atlasDet (coefficientGauge k) (modelBaseMatrix k false 0 B C')
    have hJ₀ : δ ≤ |J₀| := by
      rw [show |J₀| = factorialFactor k * |B|^tau k from mixed_base_det_abs k B C' hB0]
      exact (pow_le_pow_left₀ (by positivity : 0 ≤ (2*H)⁻¹) hBmin _).trans
        (le_mul_of_one_le_left (by positivity) (factorialFactor_one_le k))
    have hE := (hLip H hH ![A,B,C'] ![0,B,C'] (pointNorm_le hH0.le hA hB hC)
      (pointNorm_le hH0.le (by simpa only [abs_zero] using hH0.le) hB hC)).2
    simp only [hP,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hE
    have hErr : |J-J₀| ≤ D*H^s*|A| := hE.trans
      (mul_le_mul_of_nonneg_left (pointNorm_arm A B C') (by positivity))
    have hHalf : D*H^s*|A| ≤ δ/2 := by
      have h := hsmall.le.trans (min_le_right ((8*H^2)⁻¹) ((2*H)⁻¹^tau k/(2*D*H^s)))
      have h₁ : |A| ≤ δ/(2*(D*H^s)) := by simpa only [δ,mul_assoc] using h
      have h₂ := (le_div_iff₀ (by positivity : 0 < 2*(D*H^s))).1 h₁
      linarith only [show |A| * (2*(D*H^s)) = 2*(D*H^s*|A|) by ring,h₂]
    have hJ : δ/2 ≤ |J| := by
      have htri := abs_sub_abs_le_abs_sub J₀ J
      rw [abs_sub_comm J₀ J] at htri
      linarith only [hJ₀,htri,hErr,hHalf]
    have hJne : J ≠ 0 := abs_pos.mp ((by positivity : 0 < δ/2).trans_le hJ)
    refine ⟨false,?_⟩
    change factor * min (q^tau k) (δ/2) ≤ _
    rw [linearModel_det_transfer k n hn false A B C' κ ℓ r₀ e φ hJne,abs_mul,Finset.abs_prod]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      (mul_le_mul hscale hJ (by positivity) (by positivity))

end PaperI.GaussAtlas
