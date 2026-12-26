import CubicArrays

noncomputable section
namespace PaperII.Regular
open PaperI Finset

variable (P : CoefficientSpace 3) (c : PhysicalSpace) (B : PositiveFrame)

/-- Full multilinear expansion in the normalized frame. -/
theorem cubic_slots (n : ℕ) (v : Fin n → Vec) :
    (iteratedFDeriv ℝ n (PaperI.phase P) c) (fun i => B.val.mulVec (v i)) =
    ∑ a : Fin n → I, (∏ i, v i (a i)) * jetTensorComponent P c B.val n a := by
  let A := affineJetTensor P c B.val n
  have hv : (fun i => ∑ j : I, (v i j) • (Pi.single j (1:ℝ) : Vec)) = v := by
    funext i k
    simp [sum_apply, Pi.single_apply, mul_ite]
  change A v = _
  have h := A.map_sum (α := fun _ => I) (fun i j => v i j • (Pi.single j (1:ℝ) : Vec))
  rw [hv] at h
  refine h.trans (sum_congr rfl fun a _ => ?_)
  rw [A.map_smul_univ (fun i => v i (a i)) (fun i => Pi.single (a i) (1:ℝ)), smul_eq_mul]
  rfl

theorem cubic_Q (x y : Vec) :
    Q (cubicArray P c B) x y =
    (iteratedFDeriv ℝ 2 (PaperI.phase P) c) (fun i => B.val.mulVec (![x,y] i)) := by
  rw [cubic_slots P c B 2 ![x,y], ← Equiv.sum_comp pairSlots, Fintype.sum_prod_type]
  simp only [Q, cubicArray, tensor_get, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two, mul_assoc]
  rfl

theorem cubic_C (x y z : Vec) :
    C (cubicArray P c B) x y z =
    (iteratedFDeriv ℝ 3 (PaperI.phase P) c) (fun i => B.val.mulVec (![x,y,z] i)) := by
  rw [cubic_slots P c B 3 ![x,y,z], ← Equiv.sum_comp tripleSlots]
  simp only [Fintype.sum_prod_type, C, cubicArray, tensor_get, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [Fin.prod_univ_three, mul_assoc]
  rfl

theorem cubicArray_symm : Symmetric (cubicArray P c B) := by
  refine ⟨fun x y => ?_, fun x y z => ?_, fun x y z => ?_⟩
  · rw [cubic_Q, cubic_Q, ← iteratedFDeriv_phase_perm P 2 c _ (Equiv.swap 0 1)]
    congr 1
    funext i
    fin_cases i <;> rfl
  · rw [cubic_C, cubic_C, ← iteratedFDeriv_phase_perm P 3 c _ (Equiv.swap 0 1)]
    congr 1
    funext i
    fin_cases i <;> rfl
  · rw [cubic_C, cubic_C, ← iteratedFDeriv_phase_perm P 3 c _ (Equiv.swap 1 2)]
    congr 1
    funext i
    fin_cases i <;> rfl

theorem cubicArray_realizes :
    Realizes (PaperI.phase P) (frameOf c B) (cubicArray P c B) := by
  refine ⟨cubicArray_symm P c B, fun v => ?_⟩
  have h := phase_affine_complete_jet 3 (by decide) P c B.val v
  rw [phase_affineCoefficientMap] at h
  have hv : act (frameOf c B).fw v = affinePoint c B.val v := params_act _ _ _
  have hz : act (frameOf c B).fw 0 = c := by
    change act (parameters c B.val) 0 = c
    rw [params_act,Matrix.mulVec_zero,add_zero]
  have hl : L (cubicArray P c B) v =
      ∑ i, B.val.transpose.mulVec (phaseCoordinateGradient P c) i * v i :=
    sum_congr rfl fun i _ => mul_comm _ _
  have h₂ : ![v,v] = (fun _ : Fin 2 => v) := by funext i; fin_cases i <;> rfl
  have h₃ : ![v,v,v] = (fun _ : Fin 3 => v) := by funext i; fin_cases i <;> rfl
  rw [hv,hz,h, phase, hl, cubic_Q, cubic_C, h₃, h₂]
  norm_num [sum_range_succ, Nat.factorial]
  ring

#print axioms cubicArray_realizes
