import PaperILean.OriginalGaussJointFramePolynomial
import PaperILean.CylindricalRationalGraphs

/-! The normalization and all three pivot readouts are jointly definable
rational functions of the actual original phase and lifted root. -/
noncomputable section
open scoped BigOperators
namespace PaperI
open Set FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

private abbrev GaussLiftInput (k : ℕ) := OriginalGaussLiftCoordinates k → ℝ

private def gaussReadF {k : ℕ} (x : GaussLiftInput k) : CoefficientSpace k :=
  fun i => x (.inl (.inl i))

private def gaussReadA {k : ℕ} (x : GaussLiftInput k) : OriginalGaussPlane :=
  fun i => x (.inl (.inr i))

private def gaussReadW {k : ℕ} (x : GaussLiftInput k) : OriginalGaussPlane := x ∘ Sum.inr

private def gaussReadPoint {k : ℕ} (x : GaussLiftInput k) : PhysicalSpace :=
  ![gaussReadW x 0,gaussReadW x 1,gaussReadA x 1]

private theorem gaussRead_repack {k : ℕ} (x : GaussLiftInput k) :
    originalGaussLiftCoordinatesPack (gaussReadF x) (gaussReadA x) (gaussReadW x) = x := by
  ext i
  rcases i with (i|i)|i <;> rfl

private theorem gaussScalar_poly {k : ℕ} (Q : MvPolynomial (OriginalGaussLiftCoordinates k) ℝ) :
    CADScalarDefinable (univ : Set (GaussLiftInput k)) (fun x => MvPolynomial.eval x Q) :=
  cad_selectedGraph_polynomial Set.definable_univ (fun _ => Q)

private theorem gaussScalar_coord {k : ℕ} (i : OriginalGaussLiftCoordinates k) :
    CADScalarDefinable (univ : Set (GaussLiftInput k)) (fun x => x i) := by
  simpa only [MvPolynomial.eval_X] using gaussScalar_poly (MvPolynomial.X i)

private theorem gaussScalar_const {k : ℕ} (r : ℝ) :
    CADScalarDefinable (univ : Set (GaussLiftInput k)) (fun _ => r) :=
  cad_selectedGraph_const Set.definable_univ (fun _ => r)

private theorem gaussScalar_sums {k : ℕ} {J : Type*}
    (s : Finset J) (q : J → GaussLiftInput k → ℝ)
    (hq : ∀ j ∈ s, CADScalarDefinable (univ : Set (GaussLiftInput k)) (q j)) :
    CADScalarDefinable (univ : Set (GaussLiftInput k)) (fun x => ∑ j ∈ s, q j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using gaussScalar_const (k := k) 0
  | @insert j t ht ih =>
    simpa only [Finset.sum_insert ht] using
      (hq j (Finset.mem_insert_self _ _)).add (ih (fun i hi => hq i (Finset.mem_insert_of_mem hi)))

private theorem gaussRead_first {k : ℕ} (n : ℕ) (i : Fin 3) :
    CADScalarDefinable (univ : Set (GaussLiftInput k))
      (fun x => fderiv ℝ (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) (Pi.single i 1)) := by
  have he (x : GaussLiftInput k) : MvPolynomial.eval x (originalGaussJointPartialPolynomial k n i) =
      fderiv ℝ (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) (Pi.single i 1) := by
    have h := originalGaussJointPartialPolynomial_eval (gaussReadF x) n i
      (gaussReadA x 0) (gaussReadA x 1) (gaussReadW x)
    have ha : (![gaussReadA x 0,gaussReadA x 1] : OriginalGaussPlane) = gaussReadA x := by
      ext j
      fin_cases j <;> rfl
    rw [ha] at h
    change MvPolynomial.eval (originalGaussLiftCoordinatesPack (gaussReadF x) (gaussReadA x)
      (gaussReadW x)) (originalGaussJointPartialPolynomial k n i) = _ at h
    rw [gaussRead_repack] at h
    exact h.trans (originalNormalPhase_partial _ _ _ _).symm
  simpa only [funext he] using gaussScalar_poly (originalGaussJointPartialPolynomial k n i)

private theorem gaussRead_second {k : ℕ} (n : ℕ) (i j : Fin 3) :
    CADScalarDefinable (univ : Set (GaussLiftInput k))
      (fun x => fderiv ℝ (fderiv ℝ (originalNormalPhase (gaussReadF x) n))
        (gaussReadPoint x) (Pi.single i 1) (Pi.single j 1)) := by
  have he (x : GaussLiftInput k) : MvPolynomial.eval x (originalGaussJointSecondPartial k n i j) =
      fderiv ℝ (fderiv ℝ (originalNormalPhase (gaussReadF x) n)) (gaussReadPoint x)
        (Pi.single i 1) (Pi.single j 1) := by
    have h := originalGaussJointSecondPartial_eval (gaussReadF x) n (gaussReadA x) (gaussReadW x) i j
    rwa [gaussRead_repack] at h
  simpa only [funext he] using gaussScalar_poly (originalGaussJointSecondPartial k n i j)

private theorem gaussFDeriv_fin_coordinates (L : PhysicalSpace →L[ℝ] ℝ) (v : PhysicalSpace) :
    L v = ∑ i : Fin 3, v i * L (Pi.single i 1) := by
  have h : v = ∑ i : Fin 3, v i • (Pi.single i 1 : PhysicalSpace) := by
    ext j
    simp [Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  conv_lhs => rw [h]
  simp [map_sum,map_smul,smul_eq_mul]

private theorem gaussD2_fin_coordinates (L : PhysicalSpace →L[ℝ] PhysicalSpace →L[ℝ] ℝ)
    (u v : PhysicalSpace) :
    L v u = ∑ i : Fin 3, ∑ j : Fin 3, v i * u j * L (Pi.single i 1) (Pi.single j 1) := by
  have h : v = ∑ i : Fin 3, v i • (Pi.single i 1 : PhysicalSpace) := by
    ext j
    simp [Pi.single_apply,Finset.sum_ite_eq',eq_comm]
  conv_lhs => rw [h]
  simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [gaussFDeriv_fin_coordinates,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem gaussRead_kappa {k : ℕ} (n : ℕ) :
    CADScalarDefinable (univ : Set (GaussLiftInput k))
      (fun x => originalNormalPhase (gaussReadF x) (n+1) (gaussReadPoint x)) := by
  simpa only [originalNormal_x_basis,originalNormalPhase_dx] using gaussRead_first (k := k) n 0

private theorem gaussRead_gradient {k : ℕ} (n : ℕ) (u : OriginalGaussPlane) :
    CADScalarDefinable (univ : Set (GaussLiftInput k))
      (fun x => originalGaussNormalGradient (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) u) := by
  let v : PhysicalSpace := ![0,u 0,u 1]
  have hg := gaussScalar_sums (k := k) Finset.univ
    (fun (j : Fin 3) x => v j * fderiv ℝ (originalNormalPhase (gaussReadF x) n)
      (gaussReadPoint x) (Pi.single j 1))
    (fun j _ => (gaussScalar_const (v j)).mul (gaussRead_first n j))
  have hm := (gaussScalar_const 0).sub hg
  have hd := hm.div (gaussRead_kappa (k := k) n)
  have he (x : GaussLiftInput k) :
      (0-∑ j : Fin 3, v j * fderiv ℝ (originalNormalPhase (gaussReadF x) n)
        (gaussReadPoint x) (Pi.single j 1)) /
        originalNormalPhase (gaussReadF x) (n+1) (gaussReadPoint x) =
      originalGaussNormalGradient (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) u := by
    rw [← gaussFDeriv_fin_coordinates,zero_sub,← originalNormalPhase_dx]
    rfl
  have heq : (fun x : GaussLiftInput k => (0-∑ j : Fin 3, v j *
       fderiv ℝ (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) (Pi.single j 1)) /
       originalNormalPhase (gaussReadF x) (n+1) (gaussReadPoint x)) =
       fun x => originalGaussNormalGradient (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) u :=
    funext he
  simpa only [heq] using hd

private theorem gaussRead_hessian {k : ℕ} (n : ℕ) (u v : OriginalGaussPlane) :
    CADScalarDefinable (univ : Set (GaussLiftInput k))
      (fun x => originalGaussNormalHessian (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) u v) := by
  let U (x : GaussLiftInput k) : PhysicalSpace :=
    ![originalGaussNormalGradient (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) u,u 0,u 1]
  let V (x : GaussLiftInput k) : PhysicalSpace :=
    ![originalGaussNormalGradient (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) v,v 0,v 1]
  have hcoef (s : OriginalGaussPlane) (i : Fin 3) :
      CADScalarDefinable (univ : Set (GaussLiftInput k))
        (fun x => (![originalGaussNormalGradient (originalNormalPhase (gaussReadF x) n)
          (gaussReadPoint x) s,s 0,s 1] : PhysicalSpace) i) := by
    fin_cases i
    · exact gaussRead_gradient n s
    · exact gaussScalar_const (s 0)
    · exact gaussScalar_const (s 1)
  let T (x : GaussLiftInput k) := fderiv ℝ (fderiv ℝ (originalNormalPhase (gaussReadF x) n)) (gaussReadPoint x)
  have hG := gaussScalar_sums Finset.univ
    (fun i x => ∑ j : Fin 3, V x i * U x j * T x (Pi.single i 1) (Pi.single j 1))
    (fun i _ => gaussScalar_sums Finset.univ
      (fun j x => V x i * U x j * T x (Pi.single i 1) (Pi.single j 1))
      (fun j _ => ((hcoef v i).mul (hcoef u j)).mul (gaussRead_second n i j)))
  have hd := ((gaussScalar_const 0).sub hG).div (gaussRead_kappa (k := k) n)
  have he (x : GaussLiftInput k) :
      (0-∑ i : Fin 3, ∑ j : Fin 3, V x i*U x j*T x (Pi.single i 1) (Pi.single j 1)) /
        originalNormalPhase (gaussReadF x) (n+1) (gaussReadPoint x) =
        originalGaussNormalHessian (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) u v := by
    rw [← gaussD2_fin_coordinates,zero_sub,← originalNormalPhase_dx]
    rfl
  simpa only [funext he] using hd

private theorem gaussRead_tuple {k d : ℕ} (f : GaussLiftInput k → Fin d → ℝ)
    (h : ∀ i, CADScalarDefinable (univ : Set (GaussLiftInput k)) (fun x => f x i)) :
    (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph univ f) := by
  have hG (i : Fin d) :=
    (h i).preimage_comp (Sum.elim Sum.inl (fun _ => Sum.inr i) :
      OriginalGaussLiftCoordinates k ⊕ Unit → OriginalGaussLiftCoordinates k ⊕ Fin d)
  convert realDefinable_finite_all hG using 1
  ext x
  simp only [selectedFunctionGraph,mem_setOf_eq,mem_univ,true_and,funext_iff]
  constructor
  · intro hx i j
    cases j
    exact hx i
  · intro hx i
    exact hx i ()

theorem originalGauss_joint_lift_frame_definable (k n : ℕ) :
    (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph univ
      (fun x : GaussLiftInput k => originalGaussLiftFrame (n := n) (gaussReadF x) (gaussReadA x) (gaussReadW x))) := by
  apply gaussRead_tuple
  intro i
  have ha := gaussScalar_coord (k := k) (.inl (.inr 0))
  have hf := gaussScalar_coord (k := k) (.inl (.inr 1))
  have hx := gaussScalar_coord (k := k) (.inr 0)
  have hy := gaussScalar_coord (k := k) (.inr 1)
  have hd := ((gaussScalar_const 0).sub (gaussRead_hessian (k := k) n ![1,0] ![0,1])).div
    (gaussRead_hessian (k := k) n ![1,0] ![1,0])
  have hd' := hd
  simp only [zero_sub] at hd hd'
  have hz := gaussRead_gradient (k := k) n ![0,1]
  fin_cases i
  · exact ha
  · exact hz.add (hd.mul ha)
  · exact hx
  · exact hd'
  · exact hy
  · exact hf

/-- The signed normal pivot, signed first curvature and determinant in
their actual common lifted coordinates, for the joint threshold tests. -/
theorem originalGauss_joint_lift_pivots_definable (k n : ℕ) :
    (univ : Set ℝ).Definable Language.ring (selectedFunctionGraph univ
      (fun x : GaussLiftInput k => (![originalNormalPhase (gaussReadF x) (n+1) (gaussReadPoint x),
        originalGaussNormalHessian (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x) ![1,0] ![1,0],
        originalGaussReadoutHessianDet (originalNormalPhase (gaussReadF x) n) (gaussReadPoint x)] : PhysicalSpace))) := by
  apply gaussRead_tuple
  intro i
  fin_cases i
  · exact gaussRead_kappa n
  · exact gaussRead_hessian n ![1,0] ![1,0]
  · exact ((gaussRead_hessian (k := k) n ![1,0] ![1,0]).mul
      (gaussRead_hessian n ![0,1] ![0,1])).sub
      ((gaussRead_hessian n ![1,0] ![0,1]).mul (gaussRead_hessian n ![0,1] ![1,0]))

end PaperI
