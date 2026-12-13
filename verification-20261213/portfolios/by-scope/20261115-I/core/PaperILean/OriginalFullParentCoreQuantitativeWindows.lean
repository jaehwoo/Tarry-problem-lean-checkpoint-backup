import PaperILean.OriginalFullParentCoreSplitWindows
import PaperILean.OriginalFullParentCoreTolerance

/-! A uniform inverse-power gap for the same I906 windows. Ordered shape
gaps are reported after division by the corresponding raw dyadic scales. -/

noncomputable section
namespace PaperI.FullParentCore

theorem core_physical_factors_power (k : ℕ) (Cp : ℝ) (hCp : 1≤Cp) (A : ℕ) :
    ∃ G : ℕ, ∀ P H R : ℝ, 2≤P → 1≤H → 0≤R → H≤P^A → R≤P^A →
      let L := originalModelBoxPhysicalFactor H R
      let J := originalModelBoxCoefficientFactor k Cp H R * L
      4*H≤P^G ∧ 2*L≤P^G ∧ 2*J≤P^G := by
  have hI := HasPolynomialUpper.id
  have h1 : HasPolynomialUpper (1 : ℝ → ℝ) := HasPolynomialUpper.const zero_le_one
  have h2 : HasPolynomialUpper (fun _ => (2:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have h3 : HasPolynomialUpper (fun _ => (3:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have h4 : HasPolynomialUpper (fun _ => (4:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have h10 : HasPolynomialUpper (fun _ => (10:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have h20 : HasPolynomialUpper (fun _ => (20:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have hSize : HasPolynomialUpper (fun X => originalModelBoxSize X (20*X)) :=
    (h10.mul (hI.pow 2)).mul ((h1.add (h20.mul hI)).pow 3)
  have hFrame : HasPolynomialUpper (fun X => originalModelBoxFrameBound X X) := h1.add (h3.mul hSize)
  have hInv : HasPolynomialUpper (fun X => originalModelBoxInverseBound X X) := hFrame.mul ((h1.add hFrame).pow 2)
  have hL : HasPolynomialUpper (fun X => originalModelBoxPhysicalFactor X X) := h3.mul hInv
  have hCf : HasPolynomialUpper (fun X => originalModelBoxCoefficientFactor k Cp X X) :=
    (HasPolynomialUpper.const (by linarith)).mul ((h3.mul (h1.add hInv)).pow (2*k))
  have hp := ((h4.mul hI).add (h2.mul hL)).add (h2.mul (hCf.mul hL))
  obtain ⟨c,hc,N,hN⟩ := hp
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ)<2)
  refine ⟨K+A*N,?_⟩
  intro P H R hP hH hR hHP hRP
  dsimp only
  let X := P^A
  have hX : 1≤X := one_le_pow₀ (by linarith)
  let L := originalModelBoxPhysicalFactor H R
  let J := originalModelBoxCoefficientFactor k Cp H R * L
  let Ln := originalModelBoxPhysicalFactor X X
  let Jn := originalModelBoxCoefficientFactor k Cp X X * Ln
  have hLm : L≤Ln := by
    dsimp [L,Ln,originalModelBoxPhysicalFactor,originalModelBoxInverseBound,originalModelBoxFrameBound,
      originalModelBoxSize]
    gcongr
  have hJm : J≤Jn := by
    dsimp [J,Jn,L,Ln,originalModelBoxPhysicalFactor,originalModelBoxCoefficientFactor,
      originalModelBoxInverseBound,originalModelBoxFrameBound,originalModelBoxSize]
    gcongr
  have hL₀ : 0≤L := by dsimp [L,originalModelBoxPhysicalFactor,originalModelBoxInverseBound,
    originalModelBoxFrameBound,originalModelBoxSize]; positivity
  have hJ₀ : 0≤J := mul_nonneg
    (zero_le_one.trans (originalModelBoxCoefficientFactor_one k Cp H R hCp hH hR)) hL₀
  have hL₁ : 0≤Ln := hL₀.trans hLm
  have hJ₁ : 0≤Jn := hJ₀.trans hJm
  have hC : c≤P^K := hK.le.trans (pow_le_pow_left₀ (by norm_num) hP _)
  have hN' : 4*X+2*Ln+2*Jn≤c*X^N := by
    simpa only [Ln,Jn,id,Pi.add_apply,Pi.mul_apply,Pi.pow_apply] using (hN X hX).2
  have hout : 4*X+2*Ln+2*Jn≤P^(K+A*N) := hN'.trans
    ((mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) _)).trans_eq (by
      dsimp [X]; rw [pow_add,pow_mul]))
  change 4*H≤P^(K+A*N) ∧ 2*L≤P^(K+A*N) ∧ 2*J≤P^(K+A*N)
  exact ⟨by linarith only [hout,hHP,hL₁,hJ₁],
    by linarith only [hout,hLm,hX,hJ₁],
    by linarith only [hout,hJm,hX,hL₁]⟩

theorem core_quantitative_window_gap (k : ℕ) (Cp : ℝ) (hCp : 1≤Cp) (A B : ℕ) :
    ∃ Cgap : ℕ, ∀ P H R τ a : ℝ, 2≤P → 1≤H → 0≤R → H≤P^A → R≤P^A →
    (P^B)⁻¹≤τ/2 → (P^B)⁻¹≤a →
    let L := originalModelBoxPhysicalFactor H R
    let J := originalModelBoxCoefficientFactor k Cp H R * L
    let ε := (P^Cgap)⁻¹
    0<ε ∧ ε≤τ/2 ∧ ε≤(1/(2*H))/2 ∧ ε≤(a/J)/2 ∧ ε≤1/(2*L) := by
  obtain ⟨G,hG⟩ := core_physical_factors_power k Cp hCp A
  refine ⟨G+B,?_⟩
  intro P H R τ a hP hH hR hHb hRb hτ ha
  dsimp only
  let L := originalModelBoxPhysicalFactor H R
  let J := originalModelBoxCoefficientFactor k Cp H R * L
  let ε := (P^(G+B))⁻¹
  have hi : 0<P := by linarith
  have hPL : 0<P^G := by positivity
  have hL : 0<L := zero_lt_one.trans_le (originalModelBoxPhysicalFactor_one H R hH hR)
  have hJ : 0<J := mul_pos (zero_lt_one.trans_le (originalModelBoxCoefficientFactor_one k Cp H R hCp hH hR)) hL
  obtain ⟨h₁,h₂,h₃⟩ := hG P H R hP hH hR hHb hRb
  have h₄ : P^G≤P^(G+B) := pow_le_pow_right₀ (by linarith) (by omega)
  have h₅ : P^B≤P^(G+B) := pow_le_pow_right₀ (by linarith) (by omega)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hH' : 0<H := by linarith
  refine ⟨hε,(inv_anti₀ (by positivity) h₅).trans hτ,?_,?_,?_⟩
  · have hp : (1/(2*H))/2 = (4*H)⁻¹ := by field_simp; ring
    rw [hp]
    exact inv_anti₀ (by positivity) (h₁.trans h₄)
  · calc
      ε = (P^B)⁻¹/P^G := by unfold ε; rw [pow_add,div_eq_mul_inv,mul_inv]; ring
      _ ≤ a/P^G := div_le_div_of_nonneg_right ha hPL.le
      _ ≤ a/(2*J) := div_le_div_of_nonneg_left ((inv_pos.mpr (pow_pos hi B)).le.trans ha)
        (by positivity) h₃
      _ = (a/J)/2 := by ring
  · rw [one_div]
    exact inv_anti₀ (by positivity) (h₂.trans h₄)

end PaperI.FullParentCore
