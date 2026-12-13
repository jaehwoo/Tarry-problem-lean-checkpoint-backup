import PaperILean.OriginalGaussRQExplicitRadius

/-! Polynomial bookkeeping for the literal quantitative Gauss radius. -/
noncomputable section
namespace PaperI

private def Upper (U : ℝ) (n : ℕ) (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ U^n
private def Lower (U : ℝ) (n : ℕ) (x : ℝ) : Prop := (U^n)⁻¹ ≤ x

private theorem up_mul {U x y : ℝ} {n m : ℕ} (hx : Upper U n x) (hy : Upper U m y) :
    Upper U (n+m) (x*y) :=
  ⟨mul_nonneg hx.1 hy.1,by rw [pow_add]; exact mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)⟩

private theorem up_pow {U x : ℝ} {n : ℕ} (hx : Upper U n x) (m : ℕ) :
    Upper U (n*m) (x^m) :=
  ⟨pow_nonneg hx.1 _,by rw [pow_mul]; exact pow_le_pow_left₀ hx.1 hx.2 _⟩

private theorem up_add {U x y : ℝ} {n : ℕ} (hU : 2 ≤ U)
    (hx : Upper U n x) (hy : Upper U n y) : Upper U (n+1) (x+y) := by
  refine ⟨add_nonneg hx.1 hy.1,?_⟩
  rw [pow_succ]
  exact (add_le_add hx.2 hy.2).trans (by nlinarith only [hU,show 0 ≤ U^n by positivity])

private theorem up_mono {U x : ℝ} {n m : ℕ} (hU : 2 ≤ U)
    (hx : Upper U n x) (hn : n ≤ m) : Upper U m x :=
  ⟨hx.1,hx.2.trans (pow_le_pow_right₀ (by linarith) hn)⟩

private theorem low_mono {U x : ℝ} {n m : ℕ} (hU : 2 ≤ U)
    (hx : Lower U n x) (hn : n ≤ m) : Lower U m x := by
  apply le_trans _ hx
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hn)

private theorem low_min {U x y : ℝ} {n : ℕ} (hx : Lower U n x) (hy : Lower U n y) :
    Lower U n (min x y) := le_min hx hy

private theorem low_div {U x y : ℝ} {n m : ℕ} (hU : 2 ≤ U) (hpos : 0 < y)
    (hx : Lower U n x) (hy : Upper U m y) : Lower U (n+m) (x/y) := by
  unfold Lower at *
  rw [pow_add,mul_inv,div_eq_mul_inv]
  exact mul_le_mul hx (inv_anti₀ hpos hy.2) (by positivity) ((by positivity : 0 ≤ (U^n)⁻¹).trans hx)

private theorem low_inv {U y : ℝ} {n : ℕ} (hy : Upper U n y) (hp : 0 < y) :
    Lower U n y⁻¹ := inv_anti₀ hp hy.2

/-- One explicit uniform bound. If `U` is a fixed power of the conditioning
parameter, so is the inverse radius. No physical singular value enters `U`. -/
theorem gauss_rq_radius_inverse_poly (C L A : ℝ) (s : OriginalGaussWindowBounds) (K δ U : ℝ)
    (hU : 2 ≤ U) (hC : 1 ≤ C) (hL : 1 ≤ L) (hA : 1 ≤ A) (hH : 1 ≤ s.launchNorm) (hK : 1 ≤ K)
    (hCU : C ≤ U) (hLU : L ≤ U) (hAU : A ≤ U) (hHU : s.launchNorm ≤ U) (hKU : K ≤ U)
    (hδ : U⁻¹ ≤ δ) : (U^180)⁻¹ ≤ gaussRQRadius C L A s K δ := by
  let H := s.launchNorm
  have uC : Upper U 1 C := ⟨by positivity,by simpa only [pow_one]⟩
  have uL : Upper U 1 L := ⟨by positivity,by simpa only [pow_one]⟩
  have uA : Upper U 1 A := ⟨by positivity,by simpa only [pow_one]⟩
  have uH : Upper U 1 H := ⟨by positivity,by simpa only [pow_one]⟩
  have uK : Upper U 1 K := ⟨by positivity,by simpa only [pow_one]⟩
  have u1 : Upper U 0 1 := ⟨zero_le_one,by simp⟩
  have u2 : Upper U 1 2 := ⟨by norm_num,by simpa only [pow_one]⟩
  have u4 : Upper U 2 4 := by simpa only [show (2:ℝ)*2=4 by norm_num] using up_mul u2 u2
  have u5 : Upper U 3 5 := ⟨by norm_num,by
    calc
      (5:ℝ) ≤ 2^3 := by norm_num
      _ ≤ U^3 := pow_le_pow_left₀ (by norm_num) hU _⟩
  have u50 : Upper U 6 50 := ⟨by norm_num,by
    calc
      (50:ℝ) ≤ 2^6 := by norm_num
      _ ≤ U^6 := pow_le_pow_left₀ (by norm_num) hU _⟩
  let B := 2*K^3*C*H
  let E := C*H
  let M := L*H
  let V := 50*M^8*(2*K)^10
  let Q := 5*M^4*(2*K)^4
  let W := 1+2*M^2*(2*K)^2+V*(2*K)
  let J₀ := 1+L*H+4*Q*V+2*B*E
  have uB : Upper U 6 B := up_mul (up_mul (up_mul u2 (up_pow uK 3)) uC) uH
  have uE : Upper U 2 E := up_mul uC uH
  have uBE : Upper U 10 (4*B*E) := up_mul (up_mul u4 uB) uE
  have uM : Upper U 2 M := up_mul uL uH
  have u2K : Upper U 2 (2*K) := up_mul u2 uK
  have uV : Upper U 42 V := up_mul (up_mul u50 (up_pow uM 8)) (up_pow u2K 10)
  have uQ : Upper U 19 Q := up_mul (up_mul u5 (up_pow uM 4)) (up_pow u2K 4)
  have uW₀ : Upper U 9 (2*M^2*(2*K)^2) := up_mul (up_mul u2 (up_pow uM 2)) (up_pow u2K 2)
  have uW : Upper U 45 W := by
    have h := up_add hU (up_mono hU u1 (by decide : 0 ≤ 9)) uW₀
    exact up_add hU (up_mono hU h (by decide : 10 ≤ 44)) (up_mul uV u2K)
  have uQv : Upper U 63 (4*Q*V) := up_mul (up_mul u4 uQ) uV
  have uBE' : Upper U 9 (2*B*E) := up_mul (up_mul u2 uB) uE
  have uJ : Upper U 65 J₀ := by
    have h := up_add hU (up_mono hU u1 (by decide : 0 ≤ 2)) uM
    have h' := up_add hU (up_mono hU h (by decide : 3 ≤ 63)) uQv
    exact up_add hU h' (up_mono hU uBE' (by decide : 9 ≤ 64))
  have bPos : 0 < 4*B*E := by dsimp [B,E,H]; positivity
  have wPos : 0 < W := by dsimp [W,V,M,H]; positivity
  have jPos : 0 < J₀ := by dsimp [J₀,Q,V,M,B,E,H]; positivity
  have lρ : Lower U 10 (gaussRQDisc C s K δ) := by
    change (U^10)⁻¹ ≤ 1/(4*B*E)
    rw [one_div]
    exact low_inv uBE bPos
  have lη : Lower U 20 (gaussRQDisc C s K δ / (4*B*E)) := low_div hU bPos lρ uBE
  have lδ : Lower U 1 δ := by simpa only [Lower,pow_one]
  have lδ2 : Lower U 2 (δ/2) := low_div hU (by norm_num) lδ u2
  have l4K : Lower U 3 ((4*K)⁻¹) := low_inv (up_mul u4 uK) (by positivity)
  have l2K : Lower U 2 ((2*K)⁻¹) := low_inv u2K (by positivity)
  have lNorm : Lower U 3 (min (δ/2) ((4*K)⁻¹)) := low_min (low_mono hU lδ2 (by decide)) l4K
  have lTang : Lower U 3 (min (δ/2) ((2*K)⁻¹)) := low_mono hU (low_min lδ2 l2K) (by decide)
  have lStep : Lower U 4 (gaussRQStep A H δ) := by
    unfold gaussRQStep
    rw [one_div]
    exact low_min (low_mono hU (low_inv u4 (by norm_num)) (by decide))
      (low_div hU (by dsimp [H]; positivity) lδ (up_mul (up_mul u2 uA) uH))
  have l1 : Lower U 0 1 := by simp [Lower]
  have lNormJ : Lower U 68 (min (δ/2) ((4*K)⁻¹)/J₀) := low_div hU jPos lNorm uJ
  have lTangJ : Lower U 68 (min (δ/2) ((2*K)⁻¹)/J₀) := low_div hU jPos lTang uJ
  have lStepW : Lower U 49 (gaussRQStep A H δ/W) := low_div hU wPos lStep uW
  have lm1 := low_min (low_mono hU l1 (by decide : 0 ≤ 68)) lNormJ
  have lm2 := low_min lTangJ (low_mono hU lStepW (by decide : 49 ≤ 68))
  have lmain := low_div hU jPos (low_min lm1 lm2) uJ
  change Lower U 180 (min (gaussRQDisc C s K δ / (4*B*E)) _)
  exact low_min (low_mono hU lη (by decide)) (low_mono hU lmain (by decide))

end PaperI
