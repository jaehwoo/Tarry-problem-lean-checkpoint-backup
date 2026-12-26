import MeshCapBox
import OrbitCapJacobian
import OrbitBounded


/-! S645 and S671. Smoothness on the entire lifted period. The matrix
entries may be large when the aspect ratio is small. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open Matrix

theorem angular_smooth (τ : ℝ) (i j : Fin 2) :
    ContDiff ℝ 1 (fun s : ℝ => planarNormalizedOrbitMatrix τ s i j) := by
  have ht : ContDiff ℝ 1 (fun _ : ℝ => τ) := contDiff_const
  have hu : ContDiff ℝ 1 (fun s : ℝ => s) := contDiff_id
  have hs : ContDiff ℝ 1 (fun s : ℝ => Real.sin (τ*s)) := (ht.mul hu).sin
  have hc : ContDiff ℝ 1 (fun s : ℝ => Real.cos (τ*s)) := (ht.mul hu).cos
  have hi : ContDiff ℝ 1 (fun _ : ℝ => τ⁻¹) := contDiff_const
  fin_cases i <;> fin_cases j <;> simp only [planarNormalizedOrbitMatrix,
    Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  · exact hc
  · exact (hi.mul hs).neg
  · exact ht.mul hs
  · exact hc

theorem global_smooth (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ) :
    ContDiff ℝ 1 (fun p : Space => jet ξ τ D p.1 p.2) := by
  let y : Raw := jet ξ τ D 0 0
  let w : Space → Shift := fun p => rightShift τ p.1 p.2
  have h : ContDiff ℝ 1 w := by
    have hs : ContDiff ℝ 1 (fun q : Space => q.2) := contDiff_snd
    have h' : ContDiff ℝ 1 (fun p : Space => fun i j : Fin 2 =>
        planarNormalizedOrbitMatrix τ p.2 i j - (1:BinaryQuad) i j) := by
      refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
      exact ((angular_smooth τ i j).comp hs).sub
        (contDiff_const (c := (1:BinaryQuad) i j))
    exact contDiff_fst.prodMk h'
  have e : (fun p : Space => jet ξ τ D p.1 p.2) =
      (fun q : Raw × Shift => move q.1 q.2) ∘ (fun p : Space => (y,w p)) := by
    funext p
    have ho := orbit_right ξ τ ht D 0 p.1 0 p.2
    rw [planarNormalizedOrbitMatrix_zero,one_mulVec,zero_add,zero_add] at ho
    exact ho
  rw [e]
  have hc : ContDiff ℝ 1 (fun _ : Space => y) := contDiff_const
  exact move_smooth.comp (hc.prodMk h)

theorem cap_smooth (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ) (b : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => layerJet ξ τ D b p.1 p.2) := by
  have hs : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2) := contDiff_snd
  have ha : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.1) := contDiff_fst
  have hb : ContDiff ℝ 1 (fun _ : ℝ × ℝ => b) := contDiff_const
  have h : ContDiff ℝ 1 (fun q : ℝ × ℝ => state τ q.2 ![q.1,b]) := by
    refine contDiff_pi.mpr fun i => ?_
    simp only [state,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact (((angular_smooth τ i 0).comp hs).mul ha).add
      (((angular_smooth τ i 1).comp hs).mul hb)
  have hp : ContDiff ℝ 1 (layerState τ b) := h.prodMk hs
  simpa only [Function.comp_def, layerState, layerJet] using (global_smooth ξ D ht).comp hp

def capParam : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

def fullParam : (Fin 3 → ℝ) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap {
    toFun := binaryParameterOfCoordinates
    map_add' := by
      intro u v
      apply Prod.ext
      · funext i
        fin_cases i <;> rfl
      · rfl
    map_smul' := by
      intro c u
      apply Prod.ext
      · funext i
        fin_cases i <;> rfl
      · rfl }

def capMap (ξ : Fin 9 → ℝ) (D : BinaryQuad) (τ b : ℝ) : (Fin 2 → ℝ) → Raw :=
  (fun p : ℝ × ℝ => layerJet ξ τ D b p.1 p.2) ∘ capParam
def fullMap (ξ : Fin 9 → ℝ) (D : BinaryQuad) (τ : ℝ) : (Fin 3 → ℝ) → Raw :=
  (fun p : Space => jet ξ τ D p.1 p.2) ∘ fullParam

theorem capMap_smooth (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ) (b : ℝ) :
    ContDiff ℝ 1 (capMap ξ D τ b) :=
  (cap_smooth ξ D ht b).comp capParam.contDiff

theorem fullMap_smooth (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ) :
    ContDiff ℝ 1 (fullMap ξ D τ) :=
  (global_smooth ξ D ht).comp fullParam.contDiff

end PaperI.PlanarPacket.Projected


/-! From the actual product-coordinate derivatives to Lebesgue
measure and square-coordinate determinants in dimensions two and three. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open Matrix MeasureTheory

theorem cap_volume (s : Set (ℝ × ℝ)) :
    volume (capParam ⁻¹' s) = volume s :=
  (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv s

theorem full_volume (s : Set Space) :
    volume (fullParam ⁻¹' s) = μ s := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2+1) => ℝ) (2 : Fin 3)
  have eq : (fullParam : (Fin 3 → ℝ) → Space) = Prod.swap ∘ e := by
    funext q
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  rw [eq,Set.preimage_comp]
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (2+1) => ℝ) 2
  rw [he.measure_preimage_equiv]
  exact Measure.measurePreserving_swap.measure_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding s

private theorem determinant {d : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : (Fin d → ℝ) →L[ℝ] X) (J : X → Raw) (q : Fin d → ℝ)
    (h : DifferentiableAt ℝ J (p q)) (r : Rows d) :
    detAt (project r ∘ J ∘ p) q =
      (Matrix.of fun i j => binaryFlatten (fderiv ℝ J (p q) (p (Pi.single j 1))) (r i)).det := by
  have hp := (project r).hasFDerivAt.comp q (h.hasFDerivAt.comp q p.hasFDerivAt)
  rw [detAt, hp.fderiv, ← LinearMap.det_toMatrix']
  congr 1

theorem cap_minor (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ)
    (b : ℝ) (q : Fin 2 → ℝ) (r : Rows 2) :
    detAt (project r ∘ capMap ξ D τ b) q =
      ((restrictedJacobian ξ τ D (q 0) b (q 1)).submatrix r id).det := by
  let J := fun p : ℝ × ℝ => layerJet ξ τ D b p.1 p.2
  have h : DifferentiableAt ℝ J (capParam q) := (cap_smooth ξ D ht b).differentiable le_rfl _
  change detAt (project r ∘ J ∘ capParam) q = _
  refine (determinant capParam J q h r).trans ?_
  apply congrArg Matrix.det
  ext i j
  have e : capParam (Pi.single j 1) = if j = 0 then (1,0) else (0,1) := by
    change ((Pi.single j 1 : Fin 2 → ℝ) 0,(Pi.single j 1 : Fin 2 → ℝ) 1) = _
    fin_cases j <;> simp
  simp only [Matrix.of_apply,e]
  simp only [J, layerJet, jet, restrictedJacobian, Matrix.submatrix_apply, id_eq, restrictedJet, layerState]
  rfl

theorem full_minor (ξ : Fin 9 → ℝ) (D : BinaryQuad) {τ : ℝ} (ht : 0 < τ)
    (q : Fin 3 → ℝ) (r : Rows 3) :
    detAt (project r ∘ fullMap ξ D τ) q =
      ((planarOrbitCoordinateJacobian ξ τ D (fullParam q).1 (fullParam q).2).submatrix r id).det := by
  let J := fun p : Space => jet ξ τ D p.1 p.2
  have h : DifferentiableAt ℝ J (fullParam q) := (global_smooth ξ D ht).differentiable le_rfl _
  change detAt (project r ∘ J ∘ fullParam) q = _
  refine (determinant fullParam J q h r).trans ?_
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply, J, jet, planarOrbitCoordinateJacobian, binaryDerivativeMatrix, Matrix.submatrix_apply, id_eq]
  rfl

end PaperI.PlanarPacket.Projected


/-! S645–657 and S663–673. The continuous estimates on the sets used by
the packing argument, conditional on one-period counts of nonsingular
preimages. No measurability of the stopped window is needed. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open MeasureTheory Set

def strip {d : ℕ} (i : Fin d) (τ a : ℝ) : Set (Fin d → ℝ) :=
  {q | q i ∈ Icc a (a + planarOrbitPeriod τ)}

theorem strip_measurable {d : ℕ} (i : Fin d) (τ a : ℝ) : MeasurableSet (strip i τ a) :=
  (measurable_pi_apply i) measurableSet_Icc

theorem full_period_volume
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    (C c₀ : ℝ) (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∃ τ₀ c A : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < c ∧ 0 < A ∧
      ∀ (ξ : Fin 9 → ℝ) (D : BinaryQuad) (τ K a : ℝ) (W : Set Raw) (N : ℕ),
      0 < τ → τ ≤ τ₀ → 2 ≤ K →
      (∀ y ∈ W, Window C K y ∧ FullStop c₀ y) →
      (∀ r : Rows 3, FiberBound (project r ∘ fullMap ξ D τ) (strip 2 τ a) N) →
      μ {p | jet ξ τ D p.1 p.2 ∈ W ∧ p.2 ∈ Icc a (a + planarOrbitPeriod τ)} ≤
        ENNReal.ofReal (price 3 N C K (c^3*K^(-(3*A)))) := by
  obtain ⟨τ₀,c,A,h₀,h₁,hc,hA,h⟩ := stopped_orbit_minors qe pc C c₀ hC hc₀
  refine ⟨τ₀,c,A,h₀,h₁,hc,hA,?_⟩
  intro ξ D τ K a W N ht ht' hk hw hn
  have hk' : 0 < K := by linarith
  rw [← full_volume]
  refine window_bound _ (fullMap_smooth ξ D ht) (strip_measurable 2 τ a) hn hC
    (by linarith) (by positivity) (fun _ hx => hx.2) (fun _ hx => (hw _ hx.1).1) ?_
  intro q hq
  obtain ⟨hwq,hsq⟩ := hw _ hq.1
  obtain ⟨r,_,hr⟩ := (h τ K ξ D (fullParam q).1 (fullParam q).2 ht ht' hk hwq).1 hsq
  exact ⟨r,by rw [full_minor ξ D ht]; exact hr⟩

theorem cap_period_area
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    (C c₀ : ℝ) (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∃ τ₀ c A : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < c ∧ 0 < A ∧
      ∀ (ξ : Fin 9 → ℝ) (D : BinaryQuad) (δ τ K b a M : ℝ) (W : Set Raw) (N : ℕ),
      0 < τ → τ ≤ τ₀ → 2 ≤ K → 1/4 < δ / τ → δ ≤ τ → M ≤ C/4 →
      (∀ y ∈ W, Window C K y ∧ ShortStop c₀ y) →
      (∀ r : Rows 2, FiberBound (project r ∘ capMap ξ D τ b) (strip 1 τ a) N) →
      volume {p : ℝ × ℝ | (|τ*p.1| ≤ M ∧ layerJet ξ τ D b p.1 p.2 ∈ W) ∧
        p.2 ∈ Icc a (a + planarOrbitPeriod τ)} ≤
        ENNReal.ofReal (price 2 N C K (c^2*K^(-(2*A)))) := by
  obtain ⟨τ₀,c,A,h₀,h₁,hc,hA,h⟩ := restricted_stopped_minor qe pc C c₀ hC hc₀
  refine ⟨τ₀,c,A,h₀,h₁,hc,hA,?_⟩
  intro ξ D δ τ K b a M W N ht ht' hk hcap hd hm hw hn
  have hk' : 0 < K := by linarith
  rw [← cap_volume]
  refine window_bound _ (capMap_smooth ξ D ht b) (strip_measurable 1 τ a) hn hC
    (by linarith) (by positivity) (fun _ hx => hx.2) (fun _ hx => (hw _ hx.1.2).1) ?_
  intro q hq
  obtain ⟨hwq,hsq⟩ := hw _ hq.1.2
  have hδ : 0 < δ := by linarith [(lt_div_iff₀ ht).mp hcap]
  have hr : |δ * q 0| ≤ C/4 := by
    apply le_trans _ (le_trans (show |τ * q 0| ≤ M from hq.1.1) hm)
    rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  obtain ⟨r,hf⟩ := h τ K ξ D δ (q 0) b (q 1) ht ht' hk hcap hr hwq hsq
  exact ⟨r,by rw [cap_minor ξ D ht]; exact hf⟩

end PaperI.PlanarPacket.Projected
#print axioms PaperI.PlanarPacket.Projected.full_period_volume
#print axioms PaperI.PlanarPacket.Projected.cap_period_area

noncomputable section
namespace PaperI.PlanarPacket.Projected

/-- The displayed price is polynomial in the linear cutoff, uniformly in
the angular aspect, physical frame, layer and frequency. -/
theorem price_power (d N : ℕ) (C c A K : ℝ) (hK : 0 < K) :
    price d N C K (c^d * K^(-((d:ℝ)*A))) =
      (Nat.card (Rows d) * (N * (2*C)^d / c^d)) * K^((d:ℝ)*A+2) := by
  unfold price
  rw [Real.rpow_neg hK.le,Real.rpow_add hK,Real.rpow_two]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
end PaperI.PlanarPacket.Projected
#print axioms PaperI.PlanarPacket.Projected.price_power


/-! S595–674. Reduction to nonsingular projected fibres on one lifted
period. At the cap the fibres are counted separately on every long layer. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open MeasureTheory Set

theorem coupled_from_fibers
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    {C B c H σ d : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hc : 0 < c) (hH : 0 < H)
    (hM : 4*B+1 ≤ H/4) (hσ : 0 < σ) (hd : 0 < d) :
    ∃ τ₀ L u v U V : ℝ, 0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < L ∧ 0 < u ∧ 0 < v ∧ 0 < U ∧ 0 < V ∧
    ∀ {ι : Type} [Fintype ι] (ξ : Fin 9 → ℝ) (D : BinaryQuad)
      (δ τ K ζ : ℝ) (W : Set Raw) (s : ι → ℝ) (m : ι → Fin 2 → ℤ) (N : ℕ),
      0 < τ → τ ≤ 1 → δ ≤ τ → 2 ≤ K → 0 < ζ → ζ ≤ 1 →
      (∀ i, s i ∈ Icc 0 (planarOrbitPeriod τ)) →
      (∀ i j, s i ≠ s j → σ ≤ |s i - s j|) →
      (∀ i j, s i = s j → m i = m j → i = j) →
      (∀ i, |δ * (ζ * m i 0)| ≤ B ∧ |(δ / τ) * (ζ * m i 1)| ≤ B) →
      let J := fun i => jet ξ τ D (state τ (s i) (mesh ζ (m i))) (s i)
      (∀ i, ‖J i‖ ≤ C*K ∧ ‖(J i).2‖ ≤ C ∧ ∀ y : Raw, ‖y-J i‖ ≤ d → y ∈ W) →
      (τ₀ ≤ τ → ∀ i j, s i = s j → midpointStop c δ τ (J i) (J j)) →
      (τ < τ₀ → δ / τ ≤ 1/4 → ∀ y ∈ W, Window H K y ∧ FullStop c y) →
      (τ < τ₀ → 1/4 < δ / τ → ∀ y ∈ W, Window H K y ∧ ShortStop c y) →
      (τ < τ₀ → δ / τ ≤ 1/4 → ∀ a : ℝ, ∀ r : Rows 3,
        FiberBound (project r ∘ fullMap ξ D τ) (strip 2 τ a) N) →
      (τ < τ₀ → 1/4 < δ / τ → ∀ b : ℝ, |b| ≤ 4*B → ∀ a : ℝ, ∀ r : Rows 2,
        FiberBound (project r ∘ capMap ξ D τ b) (strip 1 τ a) N) →
      (Fintype.card ι : ℝ) ≤ L * max 1 (max (price 3 N H K (u^3*K^(-(3*U))))
        (price 2 N H K (v^2*K^(-(2*V))))) * K^3 / ζ^3 := by
  obtain ⟨t,u,U,ht,ht',hu,hU,hvol⟩ := full_period_volume qe pc H c hH hc
  obtain ⟨w,v,V,hw,_,hv,hV,harea⟩ := cap_period_area qe pc H c hH hc
  obtain ⟨L,hL,hcount⟩ := coupled_from_measure hC hB hc (lt_min ht hw) hσ hd
  refine ⟨min t w,L,u,v,U,V,lt_min ht hw,(min_le_left _ _).trans ht',
    hL,hu,hv,hU,hV,?_⟩
  intro ι _ ξ D δ τ K ζ W s m N hτ hτ' hδ hK hζ hζ' hs hsep hinj hphys J hj hmid
    hfull hshort hf hg
  refine hcount ξ D δ τ K ζ _ W s m hτ hτ' (by linarith) hζ hζ' (le_max_left _ _)
    hs hsep hinj hphys hj hmid ?_ ?_
  · intro h he a
    exact (hvol ξ D τ K a W N hτ (h.le.trans (min_le_left _ _)) hK (hfull h he)
      (hf h he a)).trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _)))
  · intro h he b hb a
    exact (harea ξ D δ τ K b a _ W N hτ (h.le.trans (min_le_right _ _)) hK he hδ hM
      (hshort h he) (hg h he b hb a)).trans
      (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))

end PaperI.PlanarPacket.Projected
#print axioms PaperI.PlanarPacket.Projected.coupled_from_fibers
