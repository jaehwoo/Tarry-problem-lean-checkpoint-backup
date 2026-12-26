import QPoly
import QPatch

/-! Paper II, line 520. Polynomial representations for all 51 actual output
rows. A is an arbitrary fixed reference frame. U is any left chart centre. -/
noncomputable section
namespace PaperII.Chart
open PaperII.Regular PaperI Matrix

theorem num_bound (i j : I) :
    Bound 0 2 (fun v => numerator (v 3) (v 4) (v 5) i j) := by
  have x := Bound.var 3
  have y := Bound.var 4
  have z := Bound.var 5
  have h : Bound 0 2 (fun _ => (1 : ℝ)) := Bound.const _
  have xx := x.mul x
  have yy := y.mul y
  have zz := z.mul z
  have x' := x.widen (show 1 ≤ 2 by decide)
  have y' := y.widen (show 1 ≤ 2 by decide)
  have z' := z.widen (show 1 ≤ 2 by decide)
  fin_cases i <;> fin_cases j
  · exact ((h.add xx).sub yy).sub zz
  · exact ((x.mul y).sub z').scale 2
  · exact ((x.mul z).add y').scale 2
  · exact ((x.mul y).add z').scale 2
  · exact ((h.sub xx).add yy).sub zz
  · exact ((y.mul z).sub x').scale 2
  · exact ((x.mul z).sub y').scale 2
  · exact ((y.mul z).add x').scale 2
  · exact ((h.sub xx).sub yy).add zz

theorem patch_rot_bound (U : rotationGroup3) (i j : I) :
    Bound 1 2 (fun v => rotationMatrix (patchPose U v).2 i j) := by
  simp only [patchPose, rotationMatrix_mul, rotationMatrix_rot, Matrix.mul_apply]
  refine Bound.sum fun k => Bound.scale _ ?_
  exact (num_bound k j).clearOne

theorem patch_center_bound (U : rotationGroup3) (i : I) :
    Bound 0 1 (fun v => (patchPose U v).1 i) :=
  Bound.var (Fin.castAdd 3 i)

def patchShift (A : Frame) (E : Sides) (U : rotationGroup3) (v : Arg) :=
  rel A (frame E (patchPose U v))

theorem shift_center_bound (A : Frame) (E : Sides) (U : rotationGroup3) (i : I) :
    Bound 0 1 (fun v => (patchShift A E U v).1 i) := by
  change Bound 0 1 (fun v => A.bw.1 i + (patchPose U v).1 i +
    ∑ k, A.bw.2 i k * (patchPose U v).1 k)
  refine Bound.add ((Bound.const _).add (patch_center_bound U i)) ?_
  exact Bound.sum fun k => (patch_center_bound U k).scale _

theorem matrix_offset_bound (E : Sides) (U : rotationGroup3) (i j : I) :
    Bound 1 2 (fun v => (frame E (patchPose U v)).fw.2 i j) := by
  change Bound 1 2 (fun v => (rotationMatrix (patchPose U v).2 * diagonal E.e - 1) i j)
  simp only [Matrix.sub_apply, Matrix.mul_diagonal]
  exact ((patch_rot_bound U i j).right _).sub ((Bound.const (n := 0) _).pad)

theorem shift_mat_bound (A : Frame) (E : Sides) (U : rotationGroup3) (i j : I) :
    Bound 1 2 (fun v => mat (patchShift A E U v) i j) := by
  change Bound 1 2 (fun v => (if i = j then (1 : ℝ) else 0) +
    (A.bw.2 i j + (frame E (patchPose U v)).fw.2 i j +
      ∑ k, A.bw.2 i k * (frame E (patchPose U v)).fw.2 k j))
  refine Bound.add ((Bound.const (n := 0) _).pad) (Bound.add
    (((Bound.const (n := 0) _).pad).add (matrix_offset_bound E U i j)) ?_)
  exact Bound.sum fun k => (matrix_offset_bound E U k j).scale _

theorem linear_bound (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3) (i : I) :
    Bound 1 4 (fun v => pullL F (patchShift A E U v) i) := by
  simp only [pullL,tensor_get]
  refine Bound.sum fun a => Bound.mul (shift_mat_bound A E U a i) (m := 2) (k := 0) ?_
  refine Bound.add (Bound.add (Bound.const _) ?_) (Bound.div ?_ _)
  · exact Bound.sum fun b =>
      ((shift_center_bound A E U b).scale _).widen (by decide)
  · exact Bound.sum fun b => Bound.sum fun c =>
      ((shift_center_bound A E U b).scale _).mul (shift_center_bound A E U c)

theorem quadratic_bound (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3) (i : I × I) :
    Bound 2 5 (fun v => pullQ F (patchShift A E U v) i) := by
  simp only [pullQ,tensor_get]
  refine Bound.sum fun a => Bound.mul (shift_mat_bound A E U a i.1) (m := 3) (k := 1) ?_
  refine Bound.sum fun b => Bound.mul (shift_mat_bound A E U b i.2) (m := 1) (k := 0) ?_
  refine Bound.add (Bound.const _) ?_
  exact Bound.sum fun c => (shift_center_bound A E U c).scale _

theorem cubic_bound (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3) (i : I × I × I) :
    Bound 3 6 (fun v => pullC F (patchShift A E U v) i) := by
  simp only [pullC,tensor_get]
  refine Bound.sum fun a => Bound.mul (shift_mat_bound A E U a i.1) (m := 4) (k := 2) ?_
  refine Bound.sum fun b => Bound.mul (shift_mat_bound A E U b i.2.1) (m := 2) (k := 1) ?_
  exact Bound.sum fun c => (shift_mat_bound A E U c i.2.2).right _

theorem patch_bound (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3) (i : Out) :
    Bound 3 8 (fun v => patchState F A E U v i) := by
  rcases i with i | i | i | i | i
  · exact (linear_bound F A E U i).pad.pad
  · exact (quadratic_bound F A E U i).pad.widen (by decide)
  · exact (cubic_bound F A E U i).widen (by decide)
  · exact (patch_center_bound U i).pad.pad.pad.widen (by decide)
  · exact (patch_rot_bound U i.1 i.2).pad.pad.widen (by decide)

theorem cleared_fiber (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3)
    (rows : Fin 6 ↪ Out) (y : Arg) :
    ∃ p : Fin 6 → MvPolynomial (Fin 6) ℝ, (∀ i, (p i).totalDegree ≤ 8) ∧
      (∀ v i, MvPolynomial.eval v (p i) = den v ^ 3 * (patchState F A E U v (rows i) - y i)) ∧
      (∀ v, (∀ i, MvPolynomial.eval v (p i) = 0) ↔ ∀ i, patchState F A E U v (rows i) = y i) := by
  have h (i : Fin 6) := (patch_bound F A E U (rows i)).sub
    ((Bound.const (n := 0) (y i)).pad.pad.pad.widen (by decide))
  unfold Bound at h
  choose p hp he using h
  refine ⟨p,hp,fun v i => he i v,fun v => ?_⟩
  simp only [he,mul_eq_zero,ne_of_gt (pow_pos (den_pos v) 3),false_or,sub_eq_zero]

#print axioms patch_bound
#print axioms cleared_fiber
