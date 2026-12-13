import PaperILean.CommonNullCollarSeed
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Center the actual parabolic germ in its endpoint null frame. The
relative first derivative is obtained from the determinant identity, and the
higher derivatives retain the preparatory scale under this centered shear. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open scoped ContDiff

noncomputable section

def centeredCollarA (a b D V : ℝ → ℝ) (s t d₀ : ℝ) : ℝ → ℝ :=
  fun x => (a (s+x)+D (s+x)*t+V (s+x)*t^2/2-d₀*b (s+x))-
    (a s+D s*t+V s*t^2/2-d₀*b s)

def centeredCollarB (b : ℝ → ℝ) (s : ℝ) : ℝ → ℝ := fun x => b (s+x)-b s

def centeredCollarD (D V : ℝ → ℝ) (s t d₀ : ℝ) : ℝ → ℝ := fun x => D (s+x)+V (s+x)*t-d₀

def centeredCollarV (V : ℝ → ℝ) (s : ℝ) : ℝ → ℝ := fun x => V (s+x)

theorem centered_collar_linear_part {a b D V : ℝ → ℝ} {s t d₀ A ν R V' u δ Q : ℝ}
    (ha : HasDerivAt a A s) (hb : HasDerivAt b ν s)
    (hD : HasDerivAt D R s) (hV : HasDerivAt V V' s)
    (hUnit : A-D s*ν=1) (hR : R=u+ν*V s) (hν : |ν|≤1)
    (hErr : |u*t+V'*t^2/2|≤Q*δ) (hDef : |D s+V s*t-d₀|≤Q*δ) :
    let a₀ := centeredCollarA a b D V s t d₀
    let b₀ := centeredCollarB b s
    let D₀ := centeredCollarD D V s t d₀
    a₀ 0=0 ∧ b₀ 0=0 ∧ deriv b₀ 0=ν ∧ |deriv a₀ 0-1|≤2*Q*δ ∧
      |D₀ 0|≤Q*δ ∧ centeredCollarV V s 0=V s := by
  dsimp only
  have ht₀ : s+0=s := add_zero s
  have hs {f : ℝ → ℝ} {x : ℝ} (h : HasDerivAt f x s) :
      HasDerivAt (fun r => f (s+r)) x 0 := by
    have h' : HasDerivAt f x (s+id 0) := by simpa only [id_eq,ht₀] using h
    simpa only [Function.comp_def,id_eq,one_smul] using
      h'.scomp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add s)
  have hA : deriv (centeredCollarA a b D V s t d₀) 0 = A+R*t+V'*t^2/2-d₀*ν := by
    have h := ((((hs ha).add ((hs hD).mul_const t)).add
      (((hs hV).mul_const (t^2)).div_const 2)).sub ((hs hb).const_mul d₀)).sub_const
      (a s+D s*t+V s*t^2/2-d₀*b s)
    exact h.deriv
  refine ⟨by simp [centeredCollarA],by simp [centeredCollarB],
    ((hs hb).sub_const _).deriv,?_,by simpa only [centeredCollarD,add_zero] using hDef,
    by simp [centeredCollarV]⟩
  rw [hA]
  have he : A+R*t+V'*t^2/2-d₀*ν-1 = (u*t+V'*t^2/2)+ν*(D s+V s*t-d₀) := by
    rw [hR]
    linear_combination hUnit
  rw [he]
  have hMul : |ν*(D s+V s*t-d₀)|≤Q*δ := by
    rw [abs_mul]
    exact (mul_le_mul hν hDef (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith only [abs_add (u*t+V'*t^2/2) (ν*(D s+V s*t-d₀)),hErr,hMul]

private theorem iterated_shift {f : ℝ → ℝ} {j : ℕ} (s : ℝ) :
    iteratedDeriv j (fun x => f (s+x)) 0 = iteratedDeriv j f s := by
  have h := congrFun (iteratedDeriv_comp_add_const j f s) (0:ℝ)
  simpa only [zero_add,add_comm s] using h

theorem centered_collar_higher_jet {a b D V : ℝ → ℝ} {s t d₀ : ℝ} {j : ℕ}
    (hj : 0<j) (ha : ContDiffAt ℝ j a s) (hb : ContDiffAt ℝ j b s)
    (hD : ContDiffAt ℝ j D s) (hV : ContDiffAt ℝ j V s) :
    iteratedDeriv j (centeredCollarA a b D V s t d₀) 0 =
      iteratedDeriv j a s + t*iteratedDeriv j D s + (t^2/2)*iteratedDeriv j V s - d₀*iteratedDeriv j b s ∧
    iteratedDeriv j (centeredCollarB b s) 0 = iteratedDeriv j b s ∧
    iteratedDeriv j (centeredCollarD D V s t d₀) 0 = iteratedDeriv j D s+t*iteratedDeriv j V s ∧
    iteratedDeriv j (centeredCollarV V s) 0 = iteratedDeriv j V s := by
  have hC (f : ℝ → ℝ) {c : ℝ} : iteratedDeriv j (fun x => f x-c) 0=iteratedDeriv j f 0 := by
    have h := iteratedDeriv_const_add (f := f) (x := 0) hj (-c)
    simpa only [sub_eq_add_neg,add_comm (-c)] using h
  let A (x : ℝ) := a x+t*D x+(t^2/2)*V x-d₀*b x
  let E (x : ℝ) := D x+t*V x
  have hShiftA : centeredCollarA a b D V s t d₀ = fun x => A (s+x)-A s := by
    funext x
    dsimp only [centeredCollarA,A]
    ring
  have hShiftD : centeredCollarD D V s t d₀ = fun x => E (s+x)-d₀ := by
    funext x
    dsimp only [centeredCollarD,E]
    ring
  have hA' : iteratedDeriv j A s = iteratedDeriv j a s + t*iteratedDeriv j D s +
      (t^2/2)*iteratedDeriv j V s - d₀*iteratedDeriv j b s := by
    let D₁ : ℝ → ℝ := fun x => t * D x
    let V₁ : ℝ → ℝ := fun x => (t^2/2)*V x
    let B₁ : ℝ → ℝ := fun x => d₀*b x
    have hD₁ : ContDiffAt ℝ j D₁ s := contDiffAt_const.mul hD
    have hV₁ : ContDiffAt ℝ j V₁ s := contDiffAt_const.mul hV
    have hB₁ : ContDiffAt ℝ j B₁ s := contDiffAt_const.mul hb
    have hAV : ContDiffAt ℝ j (a+D₁+V₁) s := (ha.add hD₁).add hV₁
    have hAD : ContDiffAt ℝ j (a+D₁) s := ha.add hD₁
    change iteratedDeriv j ((a+D₁+V₁)-B₁) s = _
    have hS : iteratedDeriv j ((a+D₁+V₁)-B₁) s = iteratedDeriv j (a+D₁+V₁) s - iteratedDeriv j B₁ s :=
      iteratedDeriv_sub hAV hB₁
    have hV' : iteratedDeriv j (a+D₁+V₁) s = iteratedDeriv j (a+D₁) s + iteratedDeriv j V₁ s :=
      iteratedDeriv_add hAD hV₁
    have hD' : iteratedDeriv j (a+D₁) s = iteratedDeriv j a s + iteratedDeriv j D₁ s :=
      iteratedDeriv_add ha hD₁
    rw [hS,hV',hD']
    exact congrArg₂ (· - ·) (congrArg₂ (· + ·)
      (congrArg (iteratedDeriv j a s + ·) (iteratedDeriv_const_mul hD t))
      (iteratedDeriv_const_mul hV (t^2/2))) (iteratedDeriv_const_mul hb d₀)
  have hE' : iteratedDeriv j E s = iteratedDeriv j D s + t*iteratedDeriv j V s := by
    let V₁ : ℝ → ℝ := fun x => t*V x
    have hV₁ : ContDiffAt ℝ j V₁ s := contDiffAt_const.mul hV
    change iteratedDeriv j (D+V₁) s = _
    rw [iteratedDeriv_add hD hV₁]
    exact congrArg (iteratedDeriv j D s + ·) (iteratedDeriv_const_mul hV t)
  refine ⟨by rw [hShiftA,hC,iterated_shift,hA'],?_,by rw [hShiftD,hC,iterated_shift,hE'],?_⟩
  · change iteratedDeriv j (fun x => b (s+x)-b s) 0 = _
    rw [hC,iterated_shift]
  · exact iterated_shift s

end

end PaperI.CommonNullAssignment
