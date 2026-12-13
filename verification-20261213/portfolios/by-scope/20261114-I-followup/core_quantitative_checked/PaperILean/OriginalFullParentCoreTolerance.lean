import PaperILean.OriginalFullParentCore
import PaperILean.PolynomialRelationGlobalLower

/-! Explicit inverse-power choice after the fixed model-box and local
operations scales. Every denominator is from the checked I874 theorem. -/

noncomputable section
namespace PaperI.FullParentCore

def HasPolynomialUpper (f : ℝ → ℝ) : Prop :=
  ∃ c > 0, ∃ N : ℕ, ∀ X ≥ 1, 0 ≤ f X ∧ f X ≤ c*X^N

theorem HasPolynomialUpper.const {a : ℝ} (ha : 0≤a) : HasPolynomialUpper (fun _ => a) := by
  refine ⟨1+a,by linarith,0,?_⟩
  intro X hX
  simp only [pow_zero,mul_one]
  exact ⟨ha,by linarith⟩

theorem HasPolynomialUpper.id : HasPolynomialUpper id := ⟨1,by norm_num,1,fun X hX =>
  ⟨by simpa using (zero_le_one.trans hX),by simp⟩⟩

theorem HasPolynomialUpper.add {f g : ℝ → ℝ} (hf : HasPolynomialUpper f) (hg : HasPolynomialUpper g) :
    HasPolynomialUpper (f+g) := by
  obtain ⟨c,hc,m,hm⟩ := hf
  obtain ⟨d,hd,n,hn⟩ := hg
  refine ⟨c+d,by positivity,max m n,?_⟩
  intro X hX
  obtain ⟨hf₀,hfX⟩ := hm X hX
  obtain ⟨hg₀,hgX⟩ := hn X hX
  have hm' := pow_le_pow_right₀ hX (le_max_left m n)
  have hn' := pow_le_pow_right₀ hX (le_max_right m n)
  refine ⟨add_nonneg hf₀ hg₀,?_⟩
  exact (add_le_add (hfX.trans (mul_le_mul_of_nonneg_left hm' hc.le))
    (hgX.trans (mul_le_mul_of_nonneg_left hn' hd.le))).trans_eq (by ring)

theorem HasPolynomialUpper.mul {f g : ℝ → ℝ} (hf : HasPolynomialUpper f) (hg : HasPolynomialUpper g) :
    HasPolynomialUpper (f*g) := by
  obtain ⟨c,hc,m,hm⟩ := hf
  obtain ⟨d,hd,n,hn⟩ := hg
  refine ⟨c*d,by positivity,m+n,?_⟩
  intro X hX
  obtain ⟨hf₀,hfX⟩ := hm X hX
  obtain ⟨hg₀,hgX⟩ := hn X hX
  refine ⟨mul_nonneg hf₀ hg₀,?_⟩
  exact (mul_le_mul hfX hgX hg₀ (mul_nonneg hc.le (pow_nonneg (by linarith) _))).trans_eq (by rw [pow_add]; ring)

theorem HasPolynomialUpper.pow {f : ℝ → ℝ} (hf : HasPolynomialUpper f) (n : ℕ) : HasPolynomialUpper (f^n) := by
  induction n with
  | zero => simpa using HasPolynomialUpper.const zero_le_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem hasPolynomialUpper_modelBoxDenominator (k n : ℕ) (Ca Cp Cc : ℝ)
    (hCa : 0≤Ca) (hCp : 0≤Cp) (hCc : 0≤Cc) :
    let L : ℝ → ℝ := fun X => originalModelBoxNormalBound k n X X
    let B : ℝ → ℝ := (fun _ => Ca)*((fun _ => 2)*id*L)
    let D : ℝ → ℝ := (fun _ => Ca)*(id*(1+id)*B)
    let E : ℝ → ℝ := (fun _ => 2)*B+D
    let U : ℝ → ℝ := (fun X => originalModelBoxCoefficientFactor k Cp X X)+(fun _ => Cc)*E*id
    HasPolynomialUpper (((fun _ => 32)*id^3*L^2)+((fun _ => 64)*id^3*(1+id)*B)+E+U+D) := by
  dsimp only
  have h1 : HasPolynomialUpper (1 : ℝ → ℝ) := HasPolynomialUpper.const zero_le_one
  have h2 : HasPolynomialUpper (fun _ => (2:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have h3 : HasPolynomialUpper (fun _ => (3:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have h10 : HasPolynomialUpper (fun _ => (10:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have h20 : HasPolynomialUpper (fun _ => (20:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have h32 : HasPolynomialUpper (fun _ => (32:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have h64 : HasPolynomialUpper (fun _ => (64:ℝ)) := HasPolynomialUpper.const (by norm_num)
  have hI := HasPolynomialUpper.id
  have hR := (h20.mul hI).add h3
  have hSizeR : HasPolynomialUpper (fun X => originalModelBoxSize X (20*X+3)) := by
    exact (h10.mul (hI.pow 2)).mul ((h1.add hR).pow 3)
  have hL : HasPolynomialUpper (fun X => originalModelBoxNormalBound k n X X) := by
    have hN : HasPolynomialUpper (fun _ => 1+(Fintype.card (MonomialIndex k) : ℝ)) := HasPolynomialUpper.const (by positivity)
    have hC : HasPolynomialUpper (fun _ => ((k:ℝ)+1)^(n+2)) := HasPolynomialUpper.const (by positivity)
    exact (hN.mul hC).mul (hSizeR.pow k)
  have hSize : HasPolynomialUpper (fun X => originalModelBoxSize X (20*X)) :=
    (h10.mul (hI.pow 2)).mul ((h1.add (h20.mul hI)).pow 3)
  have hFrame : HasPolynomialUpper (fun X => originalModelBoxFrameBound X X) := h1.add (h3.mul hSize)
  have hInv : HasPolynomialUpper (fun X => originalModelBoxInverseBound X X) := hFrame.mul ((h1.add hFrame).pow 2)
  have hOp : HasPolynomialUpper (fun X => originalModelBoxCoefficientFactor k Cp X X) :=
    (HasPolynomialUpper.const hCp).mul ((h3.mul (h1.add hInv)).pow (2*k))
  have hB := (HasPolynomialUpper.const hCa).mul ((h2.mul hI).mul hL)
  have hD := (HasPolynomialUpper.const hCa).mul ((hI.mul (h1.add hI)).mul hB)
  have hE := (h2.mul hB).add hD
  have hU := hOp.add (((HasPolynomialUpper.const hCc).mul hE).mul hI)
  exact ((((h32.mul (hI.pow 3)).mul (hL.pow 2)).add (((h64.mul (hI.pow 3)).mul (h1.add hI)).mul hB)).add hE).add hU |>.add hD

theorem original_model_box_rate_tolerance {k n : ℕ} (Ca Cp Cc : ℝ) (hCa : 1≤Ca) (hCp : 1≤Cp) (hCc : 1≤Cc)
    (A B : ℕ) :
    ∃ E : ℕ, ∀ P H M τ : ℝ,
      2≤P → 1≤H → 0≤M → H≤P^A → 1+M≤P^A → (P^B)⁻¹≤τ/2 →
      let δ := (P^E)⁻¹
      0<δ ∧ δ≤originalModelBoxThreshold k n Ca Cp Cc H (1+M) (τ/2) ∧
        modelBoxRateFactor k n Ca H (1+M)*δ≤1 := by
  have hp := hasPolynomialUpper_modelBoxDenominator k n Ca Cp Cc (by linarith) (by linarith) (by linarith)
  dsimp only at hp
  obtain ⟨c,hc,N,hN⟩ := hp
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ)<2)
  refine ⟨K+A*N+B,?_⟩
  intro P H M τ hP hH hM hHP hMP hτ
  dsimp only
  let X := P^A
  let L := originalModelBoxNormalBound k n H (1+M)
  let b := Ca*(2*H*L)
  let d := Ca*(H*(1+H)*b)
  let E := 2*b+d
  let U := originalModelBoxCoefficientFactor k Cp H (1+M)+Cc*E*H
  let L' := originalModelBoxNormalBound k n X X
  let b' := Ca*(2*X*L')
  let d' := Ca*(X*(1+X)*b')
  let E' := 2*b'+d'
  let U' := originalModelBoxCoefficientFactor k Cp X X+Cc*E'*X
  have hX : 1≤X := one_le_pow₀ (by linarith)
  have hL₀ : 1≤L := originalModelBoxPolynomialBound_one_le k (n+2) H _ hH
    (by unfold originalModelBoxOuterRadius; linarith)
  have hL : L≤L' := by
    dsimp [L,L',originalModelBoxNormalBound,originalModelBoxPolynomialBound,originalModelBoxOuterRadius,originalModelBoxSize]
    gcongr
  have hb : b≤b' := by dsimp [b,b']; gcongr
  have hd : d≤d' := by dsimp [d,d']; gcongr
  have hE : E≤E' := by dsimp [E,E']; gcongr
  have hLp : 0<L := by linarith
  have hLp' : 0<L' := hLp.trans_le hL
  have hbP : 0<b := by dsimp [b]; positivity
  have hbP' : 0<b' := hbP.trans_le hb
  have hdP : 0<d := by dsimp [d]; positivity
  have hdP' : 0<d' := hdP.trans_le hd
  have hEP : 0<E := by dsimp [E]; positivity
  have hEP' : 0<E' := hEP.trans_le hE
  have hCoef : 1≤originalModelBoxCoefficientFactor k Cp H (1+M) :=
    originalModelBoxCoefficientFactor_one k Cp H (1+M) hCp hH (by linarith)
  have hCoef' : 1≤originalModelBoxCoefficientFactor k Cp X X :=
    originalModelBoxCoefficientFactor_one k Cp X X hCp hX (by linarith)
  have hUP : 0<U := by dsimp [U]; positivity
  have hUP' : 0<U' := by dsimp [U']; positivity
  have hU : U≤U' := by
    dsimp [U,U',originalModelBoxCoefficientFactor,originalModelBoxInverseBound,originalModelBoxFrameBound,originalModelBoxSize]
    gcongr
  have hC : c≤P^K := hK.le.trans (pow_le_pow_left₀ (by norm_num) hP _)
  let Q := 32*X^3*(L')^2+64*X^3*(1+X)*b'+E'+U'+d'
  have hQ : Q≤P^(K+A*N) := by
    have hCX := (hN X hX).2
    have he : Q≤c*X^N := by simpa only [Q,b',d',E',U',L',id,Pi.add_apply,Pi.mul_apply,Pi.pow_apply] using hCX
    exact he.trans ((mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) _)).trans_eq (by
      dsimp [X]
      rw [pow_add,pow_mul]))
  have hPow : P^(K+A*N)≤P^(K+A*N+B) := pow_le_pow_right₀ (by linarith) (by omega)
  have hpos : 0<P^(K+A*N+B) := by positivity
  have hQa : 0 ≤ 32*X^3*(L')^2 := by positivity
  have hQb : 0 ≤ 64*X^3*(1+X)*b' := by positivity
  have h1 : 32*H^3*L^2≤P^(K+A*N+B) := by
    apply _root_.le_trans _ (hQ.trans hPow)
    apply _root_.le_trans (show 32*H^3*L^2≤32*X^3*(L')^2 by gcongr)
    dsimp only [Q]
    linarith only [hQb,hEP'.le,hUP'.le,hdP'.le]
  have h2 : 64*H^3*(1+H)*b≤P^(K+A*N+B) := by
    apply _root_.le_trans _ (hQ.trans hPow)
    apply _root_.le_trans (show 64*H^3*(1+H)*b≤64*X^3*(1+X)*b' by gcongr)
    dsimp only [Q]
    linarith only [hQa,hEP'.le,hUP'.le,hdP'.le]
  have h3 : E≤P^(K+A*N+B) := hE.trans ((show E'≤Q by
    dsimp only [Q]; linarith only [hQa,hQb,hUP'.le,hdP'.le]).trans (hQ.trans hPow))
  have h4 : U≤P^(K+A*N) := hU.trans ((show U'≤Q by
    dsimp only [Q]
    linarith only [hQa,hQb,hEP'.le,hdP'.le]).trans hQ)
  have h5 : d≤P^(K+A*N+B) := hd.trans ((show d'≤Q by
    dsimp only [Q]
    linarith only [hQa,hQb,hEP'.le,hUP'.le]).trans (hQ.trans hPow))
  refine ⟨inv_pos.mpr hpos,?_,?_⟩
  · unfold originalModelBoxThreshold
    change (P^(K+A*N+B))⁻¹ ≤ min (originalModelBoxNormalRadius H L/(4*H*L))
      (min (originalModelBoxSlopeRadius H/(4*H*(1+H)*b)) (min (1/E) ((τ/2)/U)))
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
    · rw [show originalModelBoxNormalRadius H L/(4*H*L)=(32*H^3*L^2)⁻¹ by
        unfold originalModelBoxNormalRadius; field_simp; ring]
      exact (inv_le_inv₀ hpos (by positivity)).mpr h1
    · rw [show originalModelBoxSlopeRadius H/(4*H*(1+H)*b)=(64*H^3*(1+H)*b)⁻¹ by
        unfold originalModelBoxSlopeRadius; field_simp; ring]
      exact (inv_le_inv₀ hpos (by dsimp [b]; positivity)).mpr h2
    · rw [one_div]
      exact (inv_le_inv₀ hpos (by dsimp [E,b,d]; positivity)).mpr h3
    · apply (le_div_iff₀ hUP).mpr
      have hMul := mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hpos.le)
      apply hMul.trans
      apply _root_.le_trans _ hτ
      have hP' : P^(K+A*N) ≠ 0 := by positivity
      have hP'' : P^B ≠ 0 := by positivity
      rw [pow_add]
      exact le_of_eq (by field_simp)
  · change d*(P^(K+A*N+B))⁻¹≤1
    rwa [←div_eq_mul_inv, div_le_one hpos]

end PaperI.FullParentCore
