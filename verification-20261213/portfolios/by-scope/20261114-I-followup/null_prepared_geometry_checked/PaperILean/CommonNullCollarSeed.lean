import PaperILean.CommonNullCellGeometry
import PaperILean.CommonNullFixedFrame

/-! The signed graph is reparametrized on its full actual flux interval.
Using the original parameter in its graph leaves the format independent of
the flux primitive. -/

namespace PaperI.CommonNullAssignment

open Set Filter MeasureTheory FirstOrder
open scoped Topology ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ParabolicCollar
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

noncomputable section

def transverseResidual (Γ : ℝ → ℝ) (d : Plane → ℝ) : ℝ → ℝ :=
  fun z => deriv Γ z - d (Γ z,z)

structure TransverseSeed (Γ : ℝ → ℝ) (d : Plane → ℝ) (a b : ℝ) (pos : Bool) where
  clock : UnitFluxData (transverseResidual Γ d) a b pos
  point : ℝ → Plane
  graph : ∀ z ∈ Ioo a b, point (clock.val z) = (Γ z,z)
  original_height : ∀ s ∈ Ioo 0 (flux (transverseResidual Γ d) a b),
    point s = (Γ (clock.val.symm s),clock.val.symm s)
  derivative : ∀ s ∈ Ioo 0 (flux (transverseResidual Γ d) a b),
    let z := clock.val.symm s
    let α := transverseResidual Γ d z
    HasDerivAt (fun r => (point r).1) (deriv Γ z / α) s ∧
      HasDerivAt (fun r => (point r).2) α⁻¹ s ∧
      deriv Γ z / α - d (point s)*α⁻¹ = 1 ∧ |α⁻¹| ≤ 1

theorem exists_actual_transverse_seed {Γ : ℝ → ℝ} {d : Plane → ℝ} {a b : ℝ} {pos : Bool}
    (hab : a < b) (hΓ : ∀ z ∈ Ioo a b, DifferentiableAt ℝ Γ z)
    (hI : IntervalIntegrable (transverseResidual Γ d) volume a b)
    (hc : ContinuousOn (transverseResidual Γ d) (Ioo a b))
    (hs : ∀ z ∈ Ioo a b, residualSign (transverseResidual Γ d z) pos)
    (hu : ∀ z ∈ Ioo a b, 1 ≤ |transverseResidual Γ d z|) :
    Nonempty (TransverseSeed Γ d a b pos) := by
  obtain ⟨e⟩ := signed_flux_parameter hab hI hc hs
  let point (s : ℝ) : Plane := (Γ (e.val.symm s),e.val.symm s)
  refine ⟨⟨e,point,?_,fun _ _ => rfl,?_⟩⟩
  · intro z hz
    have hm : z ∈ e.val.source := by rw [e.property.1]; exact hz
    simp only [point,e.val.left_inv hm]
  · intro s hs'
    dsimp only
    let z := e.val.symm s
    let α := transverseResidual Γ d z
    have hz : z∈Ioo a b := by
      have ht : s ∈ e.val.target := by rw [e.property.2.1]; exact hs'
      simpa only [z,e.property.1] using e.val.map_target ht
    have hn : α≠0 := unit_flux_nonzero (hs z hz)
    have hD : HasDerivAt e.val.symm α⁻¹ s := unit_flux_inverse_deriv hI hc hs e hs'
    have hf := (hΓ z hz).hasDerivAt.scomp s hD
    refine ⟨?_,hD,?_,?_⟩
    · simpa only [point,div_eq_mul_inv,smul_eq_mul,mul_comm] using hf
    · change deriv Γ z / α - d (Γ z,z)*α⁻¹ = 1
      rw [div_eq_mul_inv, ← sub_mul]
      change α * α⁻¹ = 1
      exact mul_inv_cancel₀ hn
    · rw [abs_inv]
      exact inv_le_one_of_one_le₀ (hu z hz)

private abbrev RD {α : Type*} (S : Set (α → ℝ)) := (univ : Set ℝ).Definable Language.ring S

structure TransverseCollarGeometry (γ γ₀ : ℝ → Plane) (d v : Plane → ℝ) (E : Set Plane)
    (retained : Plane → Prop) (a b a₀ b₀ w : ℝ) (sOut DOut N : ℕ) where
  differential : Coordinates → Coordinates →L[ℝ] Coordinates
  inside : ∀ x ∈ fluxRectangle a b w, collarPoint γ d v x∈E ∧ retained (collarPoint γ d v x)
  derivative : ∀ x ∈ fluxRectangle a b w, HasFDerivAt (collarMap γ d v) (differential x) x
  det_lower : ∀ x ∈ fluxRectangle a b w, (1/2 : ℝ)≤(differential x).det
  det_upper : ∀ x ∈ fluxRectangle a b w, (differential x).det≤3/2
  multiplicity : ∀ y, Finite {x | x∈fluxRectangle a b w ∧ collarMap γ d v x=y} ∧
    Nat.card {x | x∈fluxRectangle a b w ∧ collarMap γ d v x=y}≤N
  original_format : ∃ B : Finset (MvPolynomial (Fin 2 ⊕ Fin 2) ℝ), B.card≤sOut ∧
    (∀ p∈B,p.totalDegree≤DOut) ∧ PolynomialSignDetermined B (originalCollarGraph a₀ b₀ w γ₀ d v)

/-- I980 on a genuinely reparametrized signed cell. All local boxes are
the actual inherited boxes at the original algebraic seed points. -/
theorem transverse_collar_of_signed_graph
    (hQQE : PublishedQuantitativeRealQE) (hCell : PublishedFiniteConnectedCover)
    (hHardt : PublishedSemialgebraicHardtTriviality) (hQE : PublishedRealSemialgebraicity)
    (s D K : ℕ) :
    ∃ sOut DOut N : ℕ, ∀ {P m δ c M : ℝ}, 2≤P → 1≤m → 0≤δ → 0<c → c≤1 → (P^K)⁻¹≤c → 4*m<M →
    ∀ C Cf : ℕ, (P^C*δ)*m^3≤1/16 → ∀ {A E : Set Plane} {Γ : ℝ → ℝ}
    {d v : Plane → ℝ} {retained : Plane → Prop} {frame : Plane → Fin 6 → ℝ} {a b : ℝ} {pos : Bool},
    (∀ p∈E,retained p) → (∀ q∈A, ShortProjectionCaps.CertifiedBox P δ M C Cf E d v frame q) →
    graphArc a b Γ ⊆ A →
    (G : TransverseSeed Γ d a b pos) → 0 ≤ flux (transverseResidual Γ d) a b →
    (B : Finset (MvPolynomial (Unit ⊕ Fin 4) ℝ)) → B.card≤s →
    (∀ p∈B,p.totalDegree≤D) → PolynomialSignDetermined B (originalSeedGraph a b (fun z => (Γ z,z)) d v) →
    Nonempty (TransverseCollarGeometry G.point (fun z => (Γ z,z)) d v E retained 0
      (flux (transverseResidual Γ d) a b) a b (c*m) sOut DOut N) := by
  obtain ⟨sOut,DOut,N,h⟩ := parabolic_collars_local_boxes hQQE hCell hHardt hQE s D K
  refine ⟨sOut,DOut,N,?_⟩
  intro P m δ c M hP hm hδ hc hc₁ hcL hM C Cf hsmall A E Γ d v retained frame a b pos hret hbox hA G hell B hBc hBD hB
  let α := transverseResidual Γ d
  let e := G.clock.val
  let rate (t : ℝ) := deriv Γ (e.symm t) / α (e.symm t)
  let ν (t : ℝ) := (α (e.symm t))⁻¹
  have hcon : ContinuousOn e (Ioo a b) := by
    simpa only [e,G.clock.property.1] using e.continuousOn
  have hBij : BijOn e (Ioo a b) (Ioo 0 (flux α a b)) := by
    simpa only [e,G.clock.property.1,G.clock.property.2.1] using e.toPartialEquiv.bijOn
  have hCore (t : ℝ) (ht : t∈Ioo 0 (flux α a b)) : G.point t∈A := by
    apply hA
    rw [G.original_height t ht]
    have hu : t∈e.target := by rw [show e.target = Ioo 0 (flux α a b) from G.clock.property.2.1]; exact ht
    exact ⟨by simpa only [e,G.clock.property.1] using e.map_target hu,rfl⟩
  let box t := if ht : t ∈ Ioo 0 (flux α a b) then (hbox _ (hCore t ht)).carrier else ∅
  let hb t (ht : t∈Ioo 0 (flux α a b)) := hbox _ (hCore t ht)
  have hBox t (ht : t∈Ioo 0 (flux α a b)) : box t=(hb t ht).carrier := by
    dsimp only [box,hb]
    rw [dif_pos ht]
  obtain ⟨hGeom,hFib,hIm,hAreaLow,hAreaUp,hFormat⟩ := h hP hm hδ hc hc₁ hcL hM C hsmall
    E d v retained hret 0 (flux α a b) a b hell G.point (fun z => (Γ z,z)) rate ν e hcon hBij G.graph box
    (fun t ht => by
      rw [hBox t ht]
      obtain ⟨ha,hz,hu,hn⟩ := G.derivative t ht
      exact ⟨(hb t ht).isOpen_carrier,(hb t ht).carrier_subset,(hb t ht).mem_carrier,
        (hb t ht).buffer,(hb t ht).small_rates,ha,hz,hu,hn⟩) B hBc hBD hB
  let L (x : Coordinates) :=
    let p := G.point (x 0)
    let u := fderiv ℝ d p (1,0)
    let V' := fderiv ℝ v p (1,0)+ν (x 0)*fderiv ℝ v p (d p,1)
    matrixMap (collarJac (rate (x 0)) (ν (x 0)) (d p) (v p) (u+ν (x 0)*v p) V' (x 1))
  have hDet (x : Coordinates) (hx : x∈fluxRectangle 0 (flux α a b) (c*m)) :
      (1/2 : ℝ) ≤ (L x).det ∧ (L x).det ≤ 3/2 := by
    have hX := (hGeom x hx).2.2.2.1
    change (L x).det = _ at hX
    rw [hX]
    let p := G.point (x 0)
    let V' := fderiv ℝ v p (1,0)+ν (x 0)*fderiv ℝ v p (d p,1)
    have rates := (hb (x 0) hx.1).small_rates p (hb (x 0) hx.1).mem_carrier
    have hν := (G.derivative (x 0) hx.1).2.2.2
    have hV' : |V'| ≤ 2*(P^C*δ) := by
      have h₀ : 0 ≤ P^C*δ := by positivity
      have h := abs_add (fderiv ℝ v p (1,0)) (ν (x 0)*fderiv ℝ v p (d p,1))
      have h₁ := rates.2.2.2.2.1
      have h₂ := rates.2.2.2.2.2.1
      have hm' : |ν (x 0)*fderiv ℝ v p (d p,1)| ≤ 1*(P^C*δ) := by
        rw [abs_mul]
        exact mul_le_mul hν h₂ (abs_nonneg _) zero_le_one
      have h' : |V'| ≤ |fderiv ℝ v p (1,0)|+|ν (x 0)*fderiv ℝ v p (d p,1)| := h
      linarith only [h',h₁,hm']
    have ht : |x 1|≤m := by
      apply (abs_le.mpr ⟨hx.2.1.le,hx.2.2.le⟩).trans
      nlinarith only [mul_le_mul_of_nonneg_right hc₁ (show 0 ≤ m by linarith)]
    exact collar_det_bounds hm (by positivity) hsmall rates.2.2.2.1 hV' ht
  exact ⟨⟨L,fun x hx => ⟨(hGeom x hx).1,(hGeom x hx).2.1⟩,
    fun x hx => (hGeom x hx).2.2.1,fun x hx => (hDet x hx).1,fun x hx => (hDet x hx).2,hFib,hFormat⟩⟩

end

end PaperI.CommonNullAssignment
