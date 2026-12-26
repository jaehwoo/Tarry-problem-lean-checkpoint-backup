import State
noncomputable section
namespace PaperII.Regular
open Finset

/-- Complete affine coefficient differential, in the tensor convention of II166. -/
def diffL (F : Jet) (w : Shift) : V := tensor fun i =>
  ∑ a : I, (F.2.1 (i,a) * w.1 a + F.1 a * w.2 a i)

def diffQ (F : Jet) (w : Shift) : M := tensor fun ij =>
  ∑ a : I, (F.2.2 (ij.1,ij.2,a) * w.1 a +
    F.2.1 (a,ij.2) * w.2 a ij.1 + F.2.1 (ij.1,a) * w.2 a ij.2)

def diffC (F : Jet) (w : Shift) : T := tensor fun ijk =>
  ∑ a : I, (F.2.2 (a,ijk.2.1,ijk.2.2) * w.2 a ijk.1 +
    F.2.2 (ijk.1,a,ijk.2.2) * w.2 a ijk.2.1 + F.2.2 (ijk.1,ijk.2.1,a) * w.2 a ijk.2.2)

def D (F : Jet) (w : Shift) : Jet := (diffL F w, diffQ F w, diffC F w)

theorem smooth_n (a b : I) : ContDiff ℝ 1 (fun p : Jet × Shift => p.2.2 a b) :=
  (contDiff_apply_apply ℝ ℝ a b).comp contDiff_snd.snd

theorem smooth_dL : ContDiff ℝ 1 (fun p : Jet × Shift => diffL p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [diffL, tensor_get]
  exact ContDiff.sum fun a _ => ((smooth_get (i,a) contDiff_fst.snd.fst).mul (smooth_h a)).add
    ((smooth_get a contDiff_fst.fst).mul (smooth_n a i))

theorem smooth_dQ : ContDiff ℝ 1 (fun p : Jet × Shift => diffQ p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [diffQ, tensor_get]
  refine ContDiff.sum fun a _ => ContDiff.add (ContDiff.add ?_ ?_) ?_
  · exact (smooth_get (i.1,i.2,a) contDiff_fst.snd.snd).mul (smooth_h a)
  · exact (smooth_get (a,i.2) contDiff_fst.snd.fst).mul (smooth_n a i.1)
  · exact (smooth_get (i.1,a) contDiff_fst.snd.fst).mul (smooth_n a i.2)

theorem smooth_dC : ContDiff ℝ 1 (fun p : Jet × Shift => diffC p.1 p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [diffC, tensor_get]
  refine ContDiff.sum fun a _ => ContDiff.add (ContDiff.add ?_ ?_) ?_
  · exact (smooth_get (a,i.2.1,i.2.2) contDiff_fst.snd.snd).mul (smooth_n a i.1)
  · exact (smooth_get (i.1,a,i.2.2) contDiff_fst.snd.snd).mul (smooth_n a i.2.1)
  · exact (smooth_get (i.1,i.2.1,a) contDiff_fst.snd.snd).mul (smooth_n a i.2.2)

theorem smooth_D : ContDiff ℝ 1 (fun p : Jet × Shift => D p.1 p.2) :=
  smooth_dL.prodMk (smooth_dQ.prodMk smooth_dC)

theorem D_smul (k : ℝ) (F : Jet) (w : Shift) :
    D (k • F) w = k • D F w := by
  ext i <;> simp only [D, diffL, diffQ, diffC, tensor_get, Prod.smul_fst,
    Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_assoc k, ← mul_add, ← Finset.mul_sum]

theorem D_sub (F G : Jet) (w : Shift) : D (F-G) w = D F w - D G w := by
  ext i <;> simp only [D, diffL, diffQ, diffC, tensor_get, Prod.fst_sub,
    Prod.snd_sub, PiLp.sub_apply, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> ring
