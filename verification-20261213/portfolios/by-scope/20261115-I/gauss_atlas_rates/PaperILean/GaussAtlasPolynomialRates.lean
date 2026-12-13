import PaperILean.GaussAtlasUniformNearModel
import PaperILean.GaussAtlasSliceActual

/-! Polynomial losses in the complete Gauss atlas. The conditioning size
`H` is independent of the physical strip scales. -/

noncomputable section
namespace PaperI.GaussAtlas

open NormalFiltrationComplete (tau)

private theorem inverse_min_positive {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    (min x y)⁻¹=max x⁻¹ y⁻¹ := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_left (inv_anti₀ hx h)]
  · rw [min_eq_right h,max_eq_right (inv_anti₀ hy h)]

private theorem rate_mono {C D H : ℝ} {p q : ℕ} (hH : 1≤H)
    (hC : 0≤C) (hCD : C≤D) (hpq : p≤q) : C*H^p≤D*H^q :=
  mul_le_mul hCD (pow_le_pow_right₀ hH hpq) (by positivity) (hC.trans hCD)

private theorem exp_pow_mono {X H C : ℝ} {q : ℕ} (hX : 0≤X)
    (hXU : X≤C*H^q) (t : ℕ) : X^t≤C^t*H^(q*t) := by
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ hX hXU t

/-- The exact reciprocal exposes both of the nested minimum branches. -/
theorem quadraticModelLower_inv_exact (k : ℕ) {D H : ℝ} (s : ℕ) (hD : 1≤D) (hH : 1≤H) :
    (quadraticModelLower k D s H)⁻¹ =
      H^(Fintype.card (Rows k)) *
        max ((max (8*H^2) (2^(tau k+1)*D*H^(s+tau k)))^tau k)
          (2^(tau k+1)*H^tau k) := by
  let q₁ : ℝ := (8*H^2)⁻¹
  let q₂ : ℝ := (2*H)⁻¹^tau k/(2*D*H^s)
  let q := min q₁ q₂
  let a : ℝ := (2*H)⁻¹^tau k/2
  have hq₁ : 0<q₁ := by dsimp [q₁]; positivity
  have hq₂ : 0<q₂ := by dsimp [q₂]; positivity
  have hq : 0<q := lt_min hq₁ hq₂
  have ha : 0<a := by dsimp [a]; positivity
  have hq₂' : q₂⁻¹ = 2^(tau k+1)*D*H^(s+tau k) := by
    dsimp only [q₂]
    rw [inv_div,div_eq_mul_inv,← inv_pow,inv_inv,mul_pow,pow_succ,pow_add]
    ring
  have ha' : a⁻¹ = 2^(tau k+1)*H^tau k := by
    dsimp only [a]
    rw [inv_div,div_eq_mul_inv,← inv_pow,inv_inv,mul_pow,pow_succ]
    ring
  change (H⁻¹^Fintype.card (Rows k)*min (q^tau k) a)⁻¹ = _
  rw [mul_inv_rev,← inv_pow,inv_inv,inverse_min_positive (pow_pos hq _) ha,← inv_pow,
    show q⁻¹=max (8*H^2) (2^(tau k+1)*D*H^(s+tau k)) by
      rw [show q=min q₁ q₂ from rfl,inverse_min_positive hq₁ hq₂,hq₂']
      simp [q₁],ha',mul_comm]

/-- An explicit rate, uniform for every choice of the determinant branch. -/
theorem quadraticModelLower_inv_polynomial (k : ℕ) {D H : ℝ} (s : ℕ) (hD : 1≤D) (hH : 1≤H) :
    let K := max 8 (2^(tau k+1)*D)
    let C := max (K^tau k) (2^(tau k+1))
    let e := Fintype.card (Rows k)+max 2 (s+tau k)*tau k
    (quadraticModelLower k D s H)⁻¹ ≤ C*H^e := by
  intro K C e
  let t := tau k
  let p := max 2 (s+t)
  have hK : 8*H^2 ≤ K*H^p := rate_mono hH (by norm_num) (le_max_left _ _) (le_max_left _ _)
  have hQ : 2^(t+1)*D*H^(s+t)≤K*H^p := rate_mono hH (by positivity) (le_max_right _ _) (le_max_right _ _)
  have hMax : max (8*H^2) (2^(t+1)*D*H^(s+t))≤K*H^p := max_le hK hQ
  have hA : (max (8*H^2) (2^(t+1)*D*H^(s+t)))^t ≤ C*H^(p*t) :=
    (exp_pow_mono (le_trans (by positivity : (0:ℝ)≤8*H^2) (le_max_left _ _)) hMax t).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hp : t≤p*t := by dsimp [p]; exact (Nat.le_mul_of_pos_left t (by omega))
  have hB : 2^(t+1)*H^t≤C*H^(p*t) := rate_mono hH (by positivity) (le_max_right _ _) hp
  rw [quadraticModelLower_inv_exact k s hD hH]
  calc
    _ ≤ H^Fintype.card (Rows k)*(C*H^(p*t)) :=
      mul_le_mul_of_nonneg_left (max_le hA hB) (by positivity)
    _ = C*H^e := by dsimp only [e,p,t]; rw [pow_add]; ring

/-- The exact reciprocal of the comparison tolerance in the normalized
atlas endpoint, valid for either branch of its minimum. -/
theorem gaussComparisonTolerance_inv_exact {δ T B : ℝ} {t : ℕ}
    (hδ : 0<δ) (hT : 0<T) (hB : 0<B) :
    (min 1 (δ/(T*(B+1)^t))/B)⁻¹ = B*max 1 (T*(B+1)^t/δ) := by
  rw [inv_div,div_eq_mul_inv,inverse_min_positive zero_lt_one (by positivity),inv_one,inv_div]

/-- Polynomial growth of the comparison reciprocal when the model
lower bound and the external comparison norm have polynomial rates. -/
theorem gaussComparisonTolerance_inv_polynomial {δ T B H Cδ CB : ℝ} {t eδ eB : ℕ}
    (hδ : 0<δ) (hT : 0<T) (hB : 1≤B) (hH : 1≤H)
    (hδU : δ⁻¹≤Cδ*H^eδ) (hBU : B≤CB*H^eB) :
    (min 1 (δ/(T*(B+1)^t))/B)⁻¹ ≤
      (CB*max 1 (T*(2*CB)^t*Cδ))*H^(eB+eB*t+eδ) := by
  have hB0 : 0<B := zero_lt_one.trans_le hB
  have hB1 : B+1≤(2*CB)*H^eB := by linarith
  have htB : (B+1)^t≤(2*CB)^t*H^(eB*t) := exp_pow_mono (by positivity) hB1 t
  have hCB : 0≤CB := (pos_of_mul_pos_left (hB0.trans_le hBU) (by positivity)).le
  let C := max 1 (T*(2*CB)^t*Cδ)
  have hC : 1≤C := le_max_left _ _
  have hP : 1≤C*H^(eB*t+eδ) := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hH)
  have hi : T*(B+1)^t/δ ≤ C*H^(eB*t+eδ) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (T*((2*CB)^t*H^(eB*t)))*(Cδ*H^eδ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left htB hT.le) hδU (by positivity) (by positivity)
      _ = (T*(2*CB)^t*Cδ)*H^(eB*t+eδ) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rw [gaussComparisonTolerance_inv_exact hδ hT hB0]
  calc
    _ ≤ (CB*H^eB)*(C*H^(eB*t+eδ)) :=
      mul_le_mul hBU (max_le hP hi) (zero_le_one.trans (le_max_left _ _)) (by positivity)
    _ = _ := by dsimp only [C]; simp only [pow_add]; ring

theorem completeComparisonSize_ge_one (k n : ℕ) {H : ℝ} (hH : 1≤H) :
    1≤completeComparisonSize k n H := by
  unfold completeComparisonSize
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (pivotOperatorSize_ge_one k n)) (one_le_pow₀ hH)

theorem completeComparisonNorm_exact (k n : ℕ) (M H : ℝ) (u : ℕ) :
    M*(completeComparisonSize k n H)^u*H = (M*(4*pivotOperatorSize k n)^u)*H^(3*u+1) := by
  unfold completeComparisonSize
  rw [mul_pow,pow_add,pow_mul,pow_one]
  ring

private theorem one_add_rate {X C A H : ℝ} {a b : ℕ} (hC : 0≤C) (hH : 1≤H)
    (hX : 0≤X) (hXU : X≤A*H^a) : 1+C*X^b≤(1+C*A^b)*H^(a*b) := by
  calc
    _ ≤ H^(a*b)+C*(A^b*H^(a*b)) :=
      add_le_add (one_le_pow₀ hH) (mul_le_mul_of_nonneg_left (exp_pow_mono hX hXU b) hC)
    _ = _ := by ring

/-- Bounds the reciprocal of the literal lower bound for the restored
slice. The determinant of the raw constraint block contributes exactly
`(n!)^4` times the fourth power of the normal pivot reciprocal. -/
theorem restoredGaussSliceLower_inv_polynomial (k n : ℕ) {δ H Cδ C₁ C₂ : ℝ} {eδ e₁ e₂ : ℕ}
    (hδ : 0<δ) (hH : 1≤H) (hC₁ : 1≤C₁) (hC₂ : 1≤C₂) (hδU : δ⁻¹≤Cδ*H^eδ) :
    let Z := completeComparisonSize k n H
    let C := Cδ*(1+C₁*2^(e₁+1))*(1+C₂*7^(e₂+1))*
      ((n.factorial : ℝ)^4*(4*pivotOperatorSize k n)^4)
    let e := eδ+(e₁+1)+2*(e₂+1)+12
    ((δ/(1+C₁*(H+1)^(e₁+1))/(1+C₂*(6*H^2+1)^(e₂+1)))/((n.factorial : ℝ)^4*Z^4))⁻¹ ≤ C*H^e := by
  intro Z C e
  let A := 1+C₁*(H+1)^(e₁+1)
  let B := 1+C₂*(6*H^2+1)^(e₂+1)
  let K := (n.factorial : ℝ)^4*Z^4
  let Ca := 1+C₁*2^(e₁+1)
  let Cb := 1+C₂*7^(e₂+1)
  let Ck := (n.factorial : ℝ)^4*(4*pivotOperatorSize k n)^4
  have hCa : A≤Ca*H^(e₁+1) := by
    have h := one_add_rate (b:=e₁+1) (zero_le_one.trans hC₁) hH (show 0≤H+1 by positivity)
      (show H+1≤2*H^1 by rw [pow_one]; linarith)
    simpa only [one_mul,A,Ca] using h
  have hCb : B≤Cb*H^(2*(e₂+1)) := by
    apply one_add_rate (zero_le_one.trans hC₂) hH (by positivity)
    have hh : 1≤H^2 := one_le_pow₀ hH
    linarith only [hh]
  have hK : K=Ck*H^12 := by
    simp only [K,Ck,Z,completeComparisonSize,mul_pow,← pow_mul]
    ring
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hK0 : 0≤K := by dsimp [K]; positivity
  have h1 := mul_le_mul hδU hCa hA (by exact (inv_pos.mpr hδ).le.trans hδU)
  have h2 := mul_le_mul h1 hCb hB ((mul_nonneg (inv_pos.mpr hδ).le hA).trans h1)
  have h3 := mul_le_mul_of_nonneg_right h2 hK0
  change (δ/A/B/K)⁻¹≤_
  calc
    _ = δ⁻¹*A*B*K := by simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
    _ ≤ (Cδ*H^eδ)*(Ca*H^(e₁+1))*(Cb*H^(2*(e₂+1)))*K := h3
    _ = _ := by rw [hK]; simp only [C,Ca,Cb,Ck,e,pow_add]; ring

/-- The analogous loss for the relative operator norm. The denominator is
in the fixed finite dimension and depends only on the comparison size. -/
theorem gaussRelativeOperatorDenominator_polynomial (k : ℕ) {δ B H Cδ CB C : ℝ} {eδ eB e : ℕ}
    (hδ : 0<δ) (hB : 1≤B) (hH : 1≤H) (hC : 0≤C)
    (hδU : δ⁻¹≤Cδ*H^eδ) (hBU : B≤CB*H^eB) :
    2*((Fintype.card (Rows k) : ℝ)+1)^2 * ((1+C*(B+1)^(e+1))/δ) * B ≤
      (2*((Fintype.card (Rows k) : ℝ)+1)^2*(1+C*(2*CB)^(e+1))*Cδ*CB)*H^(eB*(e+1)+eδ+eB) := by
  have hB0 : 0<B := zero_lt_one.trans_le hB
  have hB1 : B+1≤(2*CB)*H^eB := by linarith
  have hD := one_add_rate (b:=e+1) hC hH (by positivity : 0≤B+1) hB1
  have hN : 0≤1+C*(B+1)^(e+1) := by positivity
  have hδ0 : 0≤δ⁻¹ := (inv_pos.mpr hδ).le
  have hComp : 0≤(1+C*(2*CB)^(e+1))*H^(eB*(e+1)) := hN.trans hD
  have hUpper := mul_le_mul hD hδU hδ0 hComp
  have hi := mul_le_mul hUpper hBU hB0.le ((mul_nonneg hN hδ0).trans hUpper)
  calc
    _ = 2*((Fintype.card (Rows k) : ℝ)+1)^2 * ((1+C*(B+1)^(e+1))*δ⁻¹*B) := by
      rw [div_eq_mul_inv]; ring
    _ ≤ 2*((Fintype.card (Rows k) : ℝ)+1)^2 *
        (((1+C*(2*CB)^(e+1))*H^(eB*(e+1)))*(Cδ*H^eδ)*(CB*H^eB)) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by simp only [pow_add]; ring

private theorem completeGaussAtlas_chart_rates (k n s : ℕ) {D M T C₁ C₂ : ℝ} {u t e₁ e₂ : ℕ}
    (hD : 1≤D) (hM : 1≤M) (hT : 1≤T) (hC₁ : 1≤C₁) (hC₂ : 1≤C₂) :
    ∃ C : ℝ, ∃ e : ℕ, 0≤C ∧ ∀ H : ℝ, 1≤H →
      let Z := completeComparisonSize k n H
      let δ := quadraticModelLower k D s H/4
      let B := M*Z^u*H
      let tol := min 1 (δ/(T*(B+1)^t))/B
      let ρ := δ/(1+C₁*(H+1)^(e₁+1))
      let slice := (ρ/(1+C₂*(6*H^2+1)^(e₂+1)))/((n.factorial : ℝ)^4*Z^4)
      δ⁻¹≤C*H^e ∧ tol⁻¹≤C*H^e ∧ slice⁻¹≤C*H^e ∧ (pivotComparisonRadius k n H)⁻¹≤C*H^e := by
  let Cδ : ℝ := max ((max 8 (2^(tau k+1)*D))^tau k) (2^(tau k+1))
  let eδ := Fintype.card (Rows k)+max 2 (s+tau k)*tau k
  let Cp := 4*pivotOperatorSize k n
  let CB := M*Cp^u
  let eB := 3*u+1
  let Ct := CB*max 1 (T*(2*CB)^t*(4*Cδ))
  let et := eB+eB*t+eδ
  let Cs := (4*Cδ)*(1+C₁*2^(e₁+1))*(1+C₂*7^(e₂+1))*((n.factorial : ℝ)^4*Cp^4)
  let es := eδ+(e₁+1)+2*(e₂+1)+12
  let C := max (4*Cδ) (max Ct (max Cs Cp))
  let e := max eδ (max et (max es 2))
  have hPivot : 1≤pivotOperatorSize k n := pivotOperatorSize_ge_one k n
  have hCp : 0≤Cp := by dsimp [Cp]; positivity
  have hCδ : 0≤Cδ := le_trans (by positivity : (0:ℝ)≤2^(tau k+1)) (le_max_right _ _)
  have hCt : 0≤Ct := by dsimp only [Ct,CB]; positivity
  have hCs : 0≤Cs := by dsimp only [Cs]; positivity
  have hPc : Cp≤C := (le_max_right Cs Cp).trans ((le_max_right Ct _).trans (le_max_right _ _))
  have hPe : 2≤e := (le_max_right es 2).trans ((le_max_right et _).trans (le_max_right _ _))
  refine ⟨C,e,hCp.trans hPc,?_⟩
  intro H hH Z δ B tol ρ slice
  have hδ : 0<δ := div_pos (quadraticModelLower_pos k s hD hH) (by norm_num)
  have hδU : δ⁻¹≤(4*Cδ)*H^eδ := by
    dsimp only [δ]
    rw [inv_div,div_eq_mul_inv]
    calc
      _ ≤ 4*(Cδ*H^eδ) := mul_le_mul_of_nonneg_left
        (quadraticModelLower_inv_polynomial k s hD hH) (by norm_num)
      _ = _ := by ring
  have hB : 1≤B := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ (completeComparisonSize_ge_one k n hH))) hH
  have hBU : B≤CB*H^eB := (completeComparisonNorm_exact k n M H u).le
  have hT0 : 0<T := zero_lt_one.trans_le hT
  have htU : tol⁻¹≤Ct*H^et := gaussComparisonTolerance_inv_polynomial hδ hT0 hB hH hδU hBU
  have hsU : slice⁻¹≤Cs*H^es := restoredGaussSliceLower_inv_polynomial k n hδ hH hC₁ hC₂ hδU
  have hpU : (pivotComparisonRadius k n H)⁻¹ = Cp*H^2 := by simp [pivotComparisonRadius,Cp]
  refine ⟨hδU.trans (rate_mono hH (by positivity) (le_max_left _ _) (le_max_left _ _)),?_,?_,?_⟩
  · exact htU.trans (rate_mono hH hCt ((le_max_left Ct _).trans (le_max_right _ _))
      ((le_max_left et _).trans (le_max_right _ _)))
  · exact hsU.trans (rate_mono hH hCs ((le_max_left Cs Cp).trans ((le_max_right Ct _).trans (le_max_right _ _)))
      ((le_max_left es 2).trans ((le_max_right et _).trans (le_max_right _ _))))
  · rw [hpU]
    exact rate_mono hH hCp hPc hPe

/-- A single positive power controls the model, comparison, and restored
physical-slice reciprocals for both charts. The only varying numerical
conditioning parameter is `H ≤ P^b`. The exponent is chosen first. -/
theorem completeGaussAtlas_explicitRates (k n s b : ℕ) {D : ℝ} (hD : 1≤D)
    (M T C₁ C₂ : Bool → ℝ) (u t e₁ e₂ : Bool → ℕ)
    (hConst : ∀ w, 1≤M w ∧ 1≤T w ∧ 1≤C₁ w ∧ 1≤C₂ w) :
    ∃ E : ℕ, 0<E ∧ ∀ P H : ℝ, 2≤P → 1≤H → H≤P^b → ∀ w : Bool,
      let Z := completeComparisonSize k n H
      let δ := quadraticModelLower k D s H/4
      let B := M w*Z^(u w)*H
      let tol := min 1 (δ/(T w*(B+1)^(t w)))/B
      let ρ := δ/(1+C₁ w*(H+1)^(e₁ w+1))
      let slice := (ρ/(1+C₂ w*(6*H^2+1)^(e₂ w+1)))/((n.factorial : ℝ)^4*Z^4)
      δ⁻¹≤P^E ∧ tol⁻¹≤P^E ∧ slice⁻¹≤P^E ∧ (pivotComparisonRadius k n H)⁻¹≤P^E ∧
      (P^E)⁻¹≤δ ∧ (P^E)⁻¹≤tol ∧ (P^E)⁻¹≤ρ ∧ (P^E)⁻¹≤slice ∧ (P^E)⁻¹≤pivotComparisonRadius k n H ∧
      (quadraticModelLower k D s H)⁻¹≤P^E ∧ (P^E)⁻¹≤quadraticModelLower k D s H := by
  classical
  have hChart (w : Bool) := completeGaussAtlas_chart_rates k n s (u:=u w) (t:=t w) (e₁:=e₁ w) (e₂:=e₂ w)
    hD (hConst w).1 (hConst w).2.1 (hConst w).2.2.1 (hConst w).2.2.2
  choose C e hC hRates using hChart
  let C' := max (C false) (C true)
  let e' := max (e false) (e true)
  obtain ⟨c,hc⟩ := exists_nat_ge C'
  let E := c+b*e'+1
  refine ⟨E,by dsimp [E]; omega,?_⟩
  intro P H hP hH hHP w Z δ B tol ρ slice
  have hp : 1≤P := by linarith
  have hC' : C w≤C' := by cases w; exact le_max_left _ _; exact le_max_right _ _
  have he' : e w≤e' := by cases w; exact le_max_left _ _; exact le_max_right _ _
  have hC2 : (c:ℝ)≤(2:ℝ)^c := by exact_mod_cast (Nat.lt_two_pow_self (n:=c)).le
  have hCP : C'≤P^c := hc.trans (hC2.trans (pow_le_pow_left₀ (by norm_num) hP c))
  have hBound : C w*H^(e w)≤P^E := by
    calc
      _ ≤ C'*H^e' := rate_mono hH (hC w) hC' he'
      _ ≤ P^c*(P^b)^e' := by gcongr
      _ = P^(c+b*e') := by rw [← pow_mul,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ hp (by dsimp [E]; omega)
  obtain ⟨hδU,hTolU,hSlU,hRadU⟩ := hRates w H hH
  have hδ : 0<δ := div_pos (quadraticModelLower_pos k s hD hH) (by norm_num)
  have hZ : 1≤Z := completeComparisonSize_ge_one k n hH
  have hB : 1≤B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (hConst w).1 (one_le_pow₀ hZ)) hH
  have hT : 0<T w := zero_lt_one.trans_le (hConst w).2.1
  have hC₁ : 0≤C₁ w := zero_le_one.trans (hConst w).2.2.1
  have hC₂ : 0≤C₂ w := zero_le_one.trans (hConst w).2.2.2
  have hTol : 0<tol := by dsimp only [tol]; exact div_pos (lt_min zero_lt_one (by positivity)) (by positivity)
  have hρ : 0<ρ := by dsimp only [ρ]; positivity
  have hSl : 0<slice := by dsimp only [slice]; positivity
  have hPivot : 1≤pivotOperatorSize k n := pivotOperatorSize_ge_one k n
  have hRad : 0<pivotComparisonRadius k n H := by unfold pivotComparisonRadius; positivity
  have lower {x : ℝ} (hx : 0<x) (hu : x⁻¹≤C w*H^(e w)) : (P^E)⁻¹≤x := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hx) (hu.trans hBound)
  have hCmp : slice≤ρ := by
    have h1 : 1≤1+C₂ w*(6*H^2+1)^(e₂ w+1) := by linarith only [show 0≤C₂ w*(6*H^2+1)^(e₂ w+1) by positivity]
    have hn : (1:ℝ)≤(n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h2 : 1≤(n.factorial:ℝ)^4*Z^4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) (one_le_pow₀ hZ)
    apply (div_le_self (by positivity : 0≤ρ/(1+C₂ w*(6*H^2+1)^(e₂ w+1))) h2).trans
    exact div_le_self hρ.le h1
  have hδModel : δ≤quadraticModelLower k D s H := div_le_self (quadraticModelLower_pos k s hD hH).le (by norm_num)
  exact ⟨hδU.trans hBound,hTolU.trans hBound,hSlU.trans hBound,hRadU.trans hBound,
    lower hδ hδU,lower hTol hTolU,(lower hSl hSlU).trans hCmp,lower hSl hSlU,lower hRad hRadU,
    (inv_anti₀ hδ hδModel).trans (hδU.trans hBound),(lower hδ hδU).trans hδModel⟩

end PaperI.GaussAtlas
