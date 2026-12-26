import QChart
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
noncomputable section
namespace PaperII.Chart
open Matrix

def dD (x y z a b c : ℝ) := (a*x+x*a)+(b*y+y*b)+(c*z+z*c)

def dN (x y z a b c : ℝ) : Mat :=
  !![(a*x+x*a)-(b*y+y*b)-(c*z+z*c), 2*(a*y+x*b-c), 2*(a*z+x*c+b);
     2*(a*y+x*b+c), -(a*x+x*a)+(b*y+y*b)-(c*z+z*c), 2*(b*z+y*c-a);
     2*(a*z+x*c-b), 2*(b*z+y*c+a), -(a*x+x*a)-(b*y+y*b)+(c*z+z*c)]

def velocity (x y z a b c : ℝ) : Mat :=
  (D x y z ^ 2)⁻¹ • (D x y z • dN x y z a b c - dD x y z a b c • numerator x y z)

def path (x a t : ℝ) := x + t*a
@[simp] theorem path_zero (x a : ℝ) : path x a 0 = x := by simp [path]
theorem path_deriv (x a : ℝ) : HasDerivAt (path x a) a 0 := by
  simpa only [zero_add,one_mul] using (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).mul_const a)

theorem D_deriv (x y z a b c : ℝ) :
    HasDerivAt (fun t => D (path x a t) (path y b t) (path z c t)) (dD x y z a b c) 0 := by
  have X := path_deriv x a
  have Y := path_deriv y b
  have Z := path_deriv z c
  simpa [D,dD] using (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
    (X.mul X)).add (Y.mul Y)).add (Z.mul Z)

theorem N_deriv (x y z a b c : ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => numerator (path x a t) (path y b t) (path z c t) i j)
      (dN x y z a b c i j) 0 := by
  have X := path_deriv x a
  have Y := path_deriv y b
  have Z := path_deriv z c
  have W := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  fin_cases i <;> fin_cases j
  · simpa [numerator,dN] using (((W.add (X.mul X)).sub (Y.mul Y)).sub (Z.mul Z))
  · simpa [numerator,dN] using ((X.mul Y).sub Z).const_mul (2 : ℝ)
  · simpa [numerator,dN] using ((X.mul Z).add Y).const_mul (2 : ℝ)
  · simpa [numerator,dN] using ((X.mul Y).add Z).const_mul (2 : ℝ)
  · simpa [numerator,dN] using (((W.sub (X.mul X)).add (Y.mul Y)).sub (Z.mul Z))
  · simpa [numerator,dN] using ((Y.mul Z).sub X).const_mul (2 : ℝ)
  · simpa [numerator,dN] using ((X.mul Z).sub Y).const_mul (2 : ℝ)
  · simpa [numerator,dN] using ((Y.mul Z).add X).const_mul (2 : ℝ)
  · simpa [numerator,dN] using (((W.sub (X.mul X)).sub (Y.mul Y)).add (Z.mul Z))

theorem actual_velocity (x y z a b c : ℝ) (i j : Fin 3) :
    HasDerivAt (fun t => rotation (path x a t) (path y b t) (path z c t) i j)
      (velocity x y z a b c i j) 0 := by
  have hh := (N_deriv x y z a b c i j).div (D_deriv x y z a b c)
    (by simpa only [path_zero] using (posD x y z).ne')
  simp only [rotation,velocity,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  simp only [path_zero,div_eq_mul_inv] at hh
  convert hh using 1
  · funext t
    ring
  · ring

#print axioms actual_velocity

def skew (p q r : ℝ) : Mat := !![0,p,q; -p,0,r; -q,-r,0]
def raw (x y z a b c : ℝ) : Mat :=
  skew (-y*a+x*b-c) (-z*a+b+x*c) (-a-z*b+y*c)

theorem body00 (x y z a b c : ℝ) :
    ((numerator x y z)ᵀ * dN x y z a b c) 0 0 =
    ((D x y z * dD x y z a b c) • (1 : Mat) + (2*D x y z) • raw x y z a b c) 0 0 := by
  simp [numerator,dN,raw,skew,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D,dD]
  ring

theorem body01 (x y z a b c : ℝ) :
    ((numerator x y z)ᵀ * dN x y z a b c) 0 1 =
    ((D x y z * dD x y z a b c) • (1 : Mat) + (2*D x y z) • raw x y z a b c) 0 1 := by
  simp [numerator,dN,raw,skew,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D,dD]
  ring

theorem body02 (x y z a b c : ℝ) :
    ((numerator x y z)ᵀ * dN x y z a b c) 0 2 =
    ((D x y z * dD x y z a b c) • (1 : Mat) + (2*D x y z) • raw x y z a b c) 0 2 := by
  simp [numerator,dN,raw,skew,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D,dD]
  ring

theorem body10 (x y z a b c : ℝ) :
    ((numerator x y z)ᵀ * dN x y z a b c) 1 0 =
    ((D x y z * dD x y z a b c) • (1 : Mat) + (2*D x y z) • raw x y z a b c) 1 0 := by
  simp [numerator,dN,raw,skew,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D,dD]
  ring

theorem body11 (x y z a b c : ℝ) :
    ((numerator x y z)ᵀ * dN x y z a b c) 1 1 =
    ((D x y z * dD x y z a b c) • (1 : Mat) + (2*D x y z) • raw x y z a b c) 1 1 := by
  simp [numerator,dN,raw,skew,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D,dD]
  ring

theorem body12 (x y z a b c : ℝ) :
    ((numerator x y z)ᵀ * dN x y z a b c) 1 2 =
    ((D x y z * dD x y z a b c) • (1 : Mat) + (2*D x y z) • raw x y z a b c) 1 2 := by
  simp [numerator,dN,raw,skew,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D,dD]
  ring

theorem body20 (x y z a b c : ℝ) :
    ((numerator x y z)ᵀ * dN x y z a b c) 2 0 =
    ((D x y z * dD x y z a b c) • (1 : Mat) + (2*D x y z) • raw x y z a b c) 2 0 := by
  simp [numerator,dN,raw,skew,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D,dD]
  ring

theorem body21 (x y z a b c : ℝ) :
    ((numerator x y z)ᵀ * dN x y z a b c) 2 1 =
    ((D x y z * dD x y z a b c) • (1 : Mat) + (2*D x y z) • raw x y z a b c) 2 1 := by
  simp [numerator,dN,raw,skew,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D,dD]
  ring

theorem body22 (x y z a b c : ℝ) :
    ((numerator x y z)ᵀ * dN x y z a b c) 2 2 =
    ((D x y z * dD x y z a b c) • (1 : Mat) + (2*D x y z) • raw x y z a b c) 2 2 := by
  simp [numerator,dN,raw,skew,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,D,dD]
  ring

theorem body (x y z a b c : ℝ) :
    (numerator x y z)ᵀ * dN x y z a b c =
    (D x y z * dD x y z a b c) • (1 : Mat) + (2*D x y z) • raw x y z a b c := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact body00 x y z a b c
  · exact body01 x y z a b c
  · exact body02 x y z a b c
  · exact body10 x y z a b c
  · exact body11 x y z a b c
  · exact body12 x y z a b c
  · exact body20 x y z a b c
  · exact body21 x y z a b c
  · exact body22 x y z a b c

theorem body_velocity (x y z a b c : ℝ) :
    (rotation x y z)ᵀ * velocity x y z a b c =
      (2/D x y z) • raw x y z a b c := by
  rw [rotation,velocity,Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,body,gram]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  have hp := posD x y z
  field_simp
  ring

def upper (A : Mat) : Fin 3 → ℝ := ![A 0 1,A 0 2,A 1 2]

theorem angular_velocity (x y z a b c : ℝ) :
    upper ((rotation x y z)ᵀ * velocity x y z a b c) =
      angular x y z *ᵥ ![a,b,c] := by
  rw [body_velocity]
  funext i
  fin_cases i <;> simp [upper,angular,angularNum,raw,skew,
    Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring

#print axioms angular_velocity
