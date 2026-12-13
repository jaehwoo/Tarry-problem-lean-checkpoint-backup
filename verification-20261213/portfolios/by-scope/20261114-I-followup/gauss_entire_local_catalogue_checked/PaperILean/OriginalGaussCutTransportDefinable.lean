import PaperILean.OriginalGaussCutTransportRelation
import PaperILean.OriginalGaussRootBallPredicate
import PaperILean.CylindricalSectionAlgebra

/-! A cut transport is encoded using the two literal equations and a fixed
closed root disc in the actual normalized frame. Only real coordinates
are quantified, so the cut-root relation has joint finite sign format. -/
noncomputable section
namespace PaperI
open Set Metric FirstOrder
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev OriginalGaussCutLocalInputs (k : ℕ) :=
  ((MonomialIndex k ⊕ Fin 6) ⊕ ((Fin 2 ⊕ Fin 2) ⊕ Fin 2)) ⊕ (Unit ⊕ Unit)

def originalGaussCutLocalInput {k : ℕ} (J : CoefficientSpace k) (g : Fin 6 → ℝ)
    (a s v : OriginalGaussPlane) (η ρ : ℝ) : OriginalGaussCutLocalInputs k → ℝ :=
  Sum.elim (Sum.elim (Sum.elim J g) (Sum.elim (Sum.elim a s) v))
    (Sum.elim (fun _ => η) (fun _ => ρ))

def originalGaussUntransportRoot (g : Fin 6 → ℝ) (q v : OriginalGaussPlane) : OriginalGaussPlane :=
  let y := v 1 - g 3 * q 1 - g 4
  ![v 0-g 0*y-g 1*q 1-g 2,y]

theorem originalGauss_untransport_apply (g : Fin 6 → ℝ) (q v : OriginalGaussPlane) :
    originalGaussRootTransport g q (originalGaussUntransportRoot g q v) = v := by
  ext i
  fin_cases i
  · change v 0 - g 0 * (v 1-g 3*q 1-g 4) - g 1*q 1-g 2 +
      g 0 * (v 1-g 3*q 1-g 4) + g 1*q 1+g 2 = v 0
    ring
  · change v 1-g 3*q 1-g 4+g 3*q 1+g 4 = v 1
    ring

theorem originalGauss_transport_injective (g : Fin 6 → ℝ) (q : OriginalGaussPlane) :
    Function.Injective (originalGaussRootTransport g q) := by
  intro x y h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  change x 1+g 3*q 1+g 4 = y 1+g 3*q 1+g 4 at h₁
  have hy : x 1 = y 1 := by linarith only [h₁]
  change x 0+g 0*x 1+g 1*q 1+g 2 = y 0+g 0*y 1+g 1*q 1+g 2 at h₀
  rw [hy] at h₀
  ext i
  fin_cases i
  · change x 0=y 0
    linarith only [h₀]
  · exact hy

private def cutLocalCoeff {k : ℕ} (x : OriginalGaussCutLocalInputs k → ℝ) : CoefficientSpace k :=
  fun i => x (.inl (.inl (.inl i)))

private def cutLocalFrame {k : ℕ} (x : OriginalGaussCutLocalInputs k → ℝ) : Fin 6 → ℝ :=
  fun i => x (.inl (.inl (.inr i)))

private def cutLocalSource {k : ℕ} (x : OriginalGaussCutLocalInputs k → ℝ) : OriginalGaussPlane :=
  fun i => x (.inl (.inr (.inl (.inl i))))

private def cutLocalPoint {k : ℕ} (x : OriginalGaussCutLocalInputs k → ℝ) : OriginalGaussPlane :=
  fun i => x (.inl (.inr (.inl (.inr i))))

private def cutLocalRoot {k : ℕ} (x : OriginalGaussCutLocalInputs k → ℝ) : OriginalGaussPlane :=
  fun i => x (.inl (.inr (.inr i)))

private def cutLocalParameter {k : ℕ} (x : OriginalGaussCutLocalInputs k → ℝ) : OriginalGaussPlane :=
  cutLocalPoint x-cutLocalSource x

private def cutLocalPackedRoot {k : ℕ} (x : OriginalGaussCutLocalInputs k → ℝ) :
    (OriginalGaussTransportParameters k ⊕ Fin 2) → ℝ :=
  Sum.elim
    (originalGaussTransportParameters (cutLocalCoeff x) (cutLocalParameter x)
      (x (.inr (.inl ()))) (x (.inr (.inr ()))))
    (originalGaussUntransportRoot (cutLocalFrame x) (cutLocalParameter x) (cutLocalRoot x))

def originalGaussCutLocalTransport (k n : ℕ) : Set (OriginalGaussCutLocalInputs k → ℝ) :=
  {x | cutLocalPackedRoot x ∈ originalGaussTransportedRootRelation k n}

private theorem cutLocalPackedRoot_polynomial (k : ℕ) :
    ∃ Q : (OriginalGaussTransportParameters k ⊕ Fin 2) → MvPolynomial (OriginalGaussCutLocalInputs k) ℝ,
      ∀ x, cutLocalPackedRoot x = fun i => MvPolynomial.eval x (Q i) := by
  let a (i : Fin 2) : MvPolynomial (OriginalGaussCutLocalInputs k) ℝ :=
    MvPolynomial.X (.inl (.inr (.inl (.inl i))))
  let s (i : Fin 2) : MvPolynomial (OriginalGaussCutLocalInputs k) ℝ :=
    MvPolynomial.X (.inl (.inr (.inl (.inr i))))
  let g (i : Fin 6) : MvPolynomial (OriginalGaussCutLocalInputs k) ℝ :=
    MvPolynomial.X (.inl (.inl (.inr i)))
  let v (i : Fin 2) : MvPolynomial (OriginalGaussCutLocalInputs k) ℝ :=
    MvPolynomial.X (.inl (.inr (.inr i)))
  let q (i : Fin 2) := s i-a i
  let y := v 1-g 3*q 1-g 4
  refine ⟨Sum.elim (Sum.elim (Sum.elim (Sum.elim
    (fun i => MvPolynomial.X (.inl (.inl (.inl i)))) q)
    (fun _ => MvPolynomial.X (.inr (.inl ())))) (fun _ => MvPolynomial.X (.inr (.inr ()))))
    ![v 0-g 0*y-g 1*q 1-g 2,y],?_⟩
  intro x
  ext i
  rcases i with (((i|i)|i)|i)|i
  · simp [cutLocalPackedRoot,originalGaussTransportParameters,cutLocalCoeff]
  · simp only [cutLocalPackedRoot,originalGaussTransportParameters,cutLocalParameter, q,a,s,
      Sum.elim_inl,Sum.elim_inr,map_sub,MvPolynomial.eval_X,Pi.sub_apply,cutLocalPoint,cutLocalSource]
  · cases i
    simp [cutLocalPackedRoot,originalGaussTransportParameters]
  · cases i
    simp [cutLocalPackedRoot,originalGaussTransportParameters]
  · fin_cases i <;> simp [cutLocalPackedRoot,originalGaussUntransportRoot,
      cutLocalParameter,cutLocalRoot,cutLocalFrame,cutLocalSource,cutLocalPoint, y,q,g,v,a,s]

theorem originalGaussCutLocalTransport_definable (k n : ℕ) :
    (univ : Set ℝ).Definable Language.ring (originalGaussCutLocalTransport k n) := by
  obtain ⟨Q,hQ⟩ := cutLocalPackedRoot_polynomial k
  have hGraph := cad_selectedGraph_polynomial
    (Set.definable_univ : (univ : Set ℝ).Definable Language.ring
      (univ : Set (OriginalGaussCutLocalInputs k → ℝ))) Q
  have he : (fun (x : OriginalGaussCutLocalInputs k → ℝ) i => MvPolynomial.eval x (Q i)) =
      cutLocalPackedRoot := (funext hQ).symm
  rw [he] at hGraph
  simpa only [originalGaussCutLocalTransport,mem_univ,true_and] using
    cad_selectedGraph_preimage hGraph (originalGaussTransportedRootRelation_definable k n)

theorem originalGaussCutLocalTransport_iff {k n : ℕ} (J : CoefficientSpace k)
    (g : Fin 6 → ℝ) (a s v : OriginalGaussPlane) (η ρ : ℝ) (hη : 0 < η) (hρ : 0 ≤ ρ) :
    originalGaussCutLocalInput J g a s v η ρ ∈ originalGaussCutLocalTransport k n ↔
      s-a ∈ ball 0 η ∧
      ∃ w ∈ closedBall (0 : OriginalGaussPlane) ρ,
        originalGaussParameterEquations J n (s-a,w)=0 ∧
        originalGaussRootTransport g (s-a) w=v := by
  let w := originalGaussUntransportRoot g (s-a) v
  change w ∈ projectionFiber (originalGaussTransportedRootRelation k n)
    (originalGaussTransportParameters J (s-a) η ρ) ↔ _
  rw [originalGaussTransportedRootRelation_fiber J (s-a) w η ρ hη hρ]
  constructor
  · rintro ⟨hz,hw,hq⟩
    exact ⟨hq,w,hw,hz,originalGauss_untransport_apply g (s-a) v⟩
  · rintro ⟨hq,w',hw',hz,hv⟩
    have he : w'=w := originalGauss_transport_injective g (s-a)
      (hv.trans (originalGauss_untransport_apply g (s-a) v).symm)
    rw [he] at hw' hz
    exact ⟨hz,hw',hq⟩

/-- At a particular original selected lift, the first-order graph equals
transport by its unique actual branch throughout the quantitative disc. -/
theorem originalGaussCutLocalTransport_eq_continued_root {k n : ℕ}
    (J : CoefficientSpace k) (g : Fin 6 → ℝ) (a s v : OriginalGaussPlane)
    (η ρ : ℝ) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (b : OriginalGaussPlane → OriginalGaussPlane) (hs : s-a ∈ ball 0 η)
    (hb : b (s-a) ∈ closedBall 0 ρ)
    (hzero : originalGaussParameterEquations J n (s-a,b (s-a))=0)
    (huniq : ∀ w ∈ closedBall (0 : OriginalGaussPlane) ρ,
      originalGaussParameterEquations J n (s-a,w)=0 → w=b (s-a)) :
    originalGaussCutLocalInput J g a s v η ρ ∈ originalGaussCutLocalTransport k n ↔
      v=originalGaussRootTransport g (s-a) (b (s-a)) := by
  rw [originalGaussCutLocalTransport_iff J g a s v η ρ hη hρ]
  constructor
  · rintro ⟨_,w,hw,hz,hv⟩
    rw [huniq w hw hz] at hv
    exact hv.symm
  · rintro rfl
    exact ⟨hs,b (s-a),hb,hzero,rfl⟩

theorem published_originalGauss_cutLocalTransport_sign_format
    (hQE : PublishedRealSemialgebraicity) (k n : ℕ) :
    HasPolynomialSignDescription (originalGaussCutLocalTransport k n) :=
  hQE.finite_sign_description _ (originalGaussCutLocalTransport_definable k n)

end PaperI
