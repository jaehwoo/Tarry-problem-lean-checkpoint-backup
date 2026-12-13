import PaperILean.NullSliceGraphJetBounds
import PaperILean.NullSliceParentGraph
import PaperILean.StrongAtlasRestrictionEntries

/-! Quantitative normalization of the full derivative polynomial used in
the implicit graph estimate. Coefficients independent of x drop out of the
root equation, including the derivative polynomial's critical-value constant. -/

noncomputable section
namespace PaperI.NullSlice

open Filter Set MvPolynomial
open scoped Topology
open StrongAtlas StrongAtlasActualConstantColumn StrongAtlasFixedInjectivity
open StrongAtlasFixedQuotientInterfaces (zeroIndex)
open StrongAtlasFixedQuotientAlgebra (zeroInsert)
open IteratedNormalFiltrationBasis (FullIndex)
open QuadraticGridRestriction (sourceMonomial)

def fullIndexOrder {D : ℕ} (e : FullIndex D) : ℕ := e.val 0 + e.val 1 + e.val 2

/-- Change the physical scale by l, divide the derivative phase by κ l²,
and ignore the purely tangential polynomial for this graph-only purpose. -/
def scaledNormalGraphPhase {D : ℕ} (G : FullCoefficients D) (l κ : ℝ) :
    FullCoefficients D := fun e =>
  if e.val 0 = 0 then 0 else κ⁻¹ * l ^ (fullIndexOrder e-2) * G e

private theorem eval_normalMonomial {D : ℕ} (n : ℕ) (e : FullIndex D) (x : PhysicalSpace) :
    eval x (NormalFiltrationAction.normalDerivative n (sourceMonomial e.val)) =
      ((e.val 0).descFactorial n : ℝ) * (x 0 ^ (e.val 0-n) * x 1 ^ e.val 1 * x 2 ^ e.val 2) := by
  rw [normalDerivative_sourceMonomial]
  simp

theorem scaledNormalGraphPhase_readout {D : ℕ} (G : FullCoefficients D) (l κ : ℝ)
    (hLow : ∀ e : FullIndex D, e.val 0 ≠ 0 → fullIndexOrder e < 2 → G e = 0)
    (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 2) (x : PhysicalSpace) :
    l^(2-n)*normalValue D (scaledNormalGraphPhase G l κ) n x =
      κ⁻¹*normalValue D G n (l • x) := by
  simp only [normalValue_expansion,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [eval_normalMonomial,Pi.smul_apply,smul_eq_mul]
  by_cases h0 : e.val 0 < n
  · have hz : (e.val 0).descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h0
    simp [hz]
  have hne : e.val 0 ≠ 0 := by omega
  by_cases hlo : fullIndexOrder e < 2
  · simp [scaledNormalGraphPhase,hne,hLow e hne hlo]
  have hpow : 2-n+(fullIndexOrder e-2) = e.val 0-n+e.val 1+e.val 2 := by
    unfold fullIndexOrder at *
    omega
  simp only [scaledNormalGraphPhase,if_neg hne,mul_pow]
  calc
    _ = κ⁻¹ * l^(2-n+(fullIndexOrder e-2)) * G e *
      (((e.val 0).descFactorial n : ℕ) : ℝ) * (x 0 ^ (e.val 0-n) * x 1 ^ e.val 1 * x 2 ^ e.val 2) := by
        rw [pow_add]
        ring
    _ = _ := by
      rw [hpow,pow_add,pow_add]
      ring

theorem scaledNormalGraphPhase_coefficient_bound {D : ℕ} (G : FullCoefficients D) (l κ M : ℝ)
    (hM : 1≤M) (hl : 0≤l) (hl' : l≤1) (hScale : M^2*l ≤ 1)
    (hκ : |κ⁻¹| ≤ M) (hG : ∀ e, |G e| ≤ M)
    (hLow : ∀ e : FullIndex D, e.val 0 ≠ 0 → fullIndexOrder e < 2 → G e = 0)
    (hTwo : ∀ e : FullIndex D, e.val 0 ≠ 0 → fullIndexOrder e = 2 → |κ⁻¹ * G e| ≤ 1) :
    ∀ e, |scaledNormalGraphPhase G l κ e| ≤ 1 := by
  intro e
  by_cases hz : e.val 0 = 0
  · simp [scaledNormalGraphPhase,hz]
  by_cases hlo : fullIndexOrder e < 2
  · simp [scaledNormalGraphPhase,hz,hLow e hz hlo]
  by_cases htwo : fullIndexOrder e = 2
  · simpa [scaledNormalGraphPhase,hz,htwo] using hTwo e hz htwo
  have hpow : l ^ (fullIndexOrder e-2) ≤ l := by
    calc
      _ ≤ l^1 := pow_le_pow_of_le_one hl hl' (by omega)
      _ = l := pow_one _
  have hM0 : 0≤M := zero_le_one.trans hM
  rw [scaledNormalGraphPhase,if_neg hz,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hl _)]
  calc
    _ ≤ (M*l)*M := mul_le_mul (mul_le_mul hκ hpow (pow_nonneg hl _) hM0) (hG e)
      (abs_nonneg _) (mul_nonneg hM0 hl)
    _ = M^2*l := by ring
    _ ≤ 1 := hScale

theorem scaledNormalGraphPhase_cube {D : ℕ}
    (G : FullCoefficients D) (l κ M : ℝ)
    (hM : 1≤M) (hl : 0<l) (hl' : l≤1) (hScale : M^2*l≤1)
    (hκ0 : κ ≠ 0) (hκ : |κ⁻¹| ≤ M) (hG : ∀ e, |G e| ≤ M)
    (hLow : ∀ e : FullIndex D, e.val 0 ≠ 0 → fullIndexOrder e < 2 → G e = 0)
    (hTwo : ∀ e : FullIndex D, e.val 0 ≠ 0 → fullIndexOrder e = 2 → |κ⁻¹ * G e| ≤ 1)
    (hRoot : normalValue D G 1 0 = 0) (hPivot : normalValue D G 2 0 = κ) :
    dropConstant D (scaledNormalGraphPhase G l κ) ∈ unitPivotCoefficientCube D := by
  let J := scaledNormalGraphPhase G l κ
  let a := dropConstant D J
  have h1 : normalValue D J 1 0 = 0 := by
    have h := scaledNormalGraphPhase_readout G l κ hLow 1 (by decide) (by decide) 0
    simp only [Nat.reduceSubDiff,pow_one,smul_zero,hRoot,mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hl.ne'
  have h2 : normalValue D J 2 0 = 1 := by
    have h := scaledNormalGraphPhase_readout G l κ hLow 2 (by decide) (by decide) 0
    simpa [hPivot,hκ0] using h
  have hAxis (n : ℕ) (hn : n≠0) : normalAtParameter D (a,0) n 0 = normalValue D J n 0 := by
    change normalValue D (zeroInsert (zeroIndex D) a) n ![0,(0:Tangent) 0,(0:Tangent) 1] = _
    rw [physical_origin_vector,normalValue_zeroInsert_drop D J n hn]
  refine ⟨?_,(hAxis 1 (by decide)).trans h1,(hAxis 2 (by decide)).trans h2⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
  intro e
  rw [Real.norm_eq_abs]
  exact scaledNormalGraphPhase_coefficient_bound G l κ M hM hl.le hl' hScale hκ hG hLow hTwo e.val

/-- The centered normalization keeps the graph estimates polynomial in
the coefficient and reciprocal normal-pivot bounds. The estimates are
in the original coordinates, with no reference to either ribbon length. -/
theorem centeredDegreeGraph_rowBound (D i j : ℕ) (hij : i+j ≤ 2*D+2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : FullCoefficients D) (κ M : ℝ),
      1 ≤ M → κ ≠ 0 → |κ⁻¹| ≤ M → (∀ e, |G e| ≤ M) →
      (∀ e : FullIndex D, e.val 0 ≠ 0 → fullIndexOrder e < 2 → G e = 0) →
      (∀ e : FullIndex D, e.val 0 ≠ 0 → fullIndexOrder e = 2 → |κ⁻¹ * G e| ≤ 1) →
      normalValue D G 1 0 = 0 → normalValue D G 2 0 = κ →
      ∀ c : Tangent → ℝ, c 0=0 → ContinuousAt c 0 → ContDiffAt ℝ (i+j : ℕ) c 0 →
      (∀ᶠ v in 𝓝 (0:Tangent), normalValue D G 1 ![c v,v 0,v 1] = 0) →
      |spatialTaylorCoeff i j c| ≤ C * M^(2*(i+j)) := by
  obtain ⟨C,hC,hCb⟩ := originalGraph_rowBound_of_unitPivot_rescale D i j hij
  refine ⟨C,hC,?_⟩
  intro G κ M hM hκ0 hκ hG hLow hTwo hR0 hP c hc0 hc hcd hR
  let l := (M^2)⁻¹
  let J := scaledNormalGraphPhase G l κ
  let a := dropConstant D J
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hl : 0 < l := inv_pos.mpr (pow_pos hM0 2)
  have hlup : l ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hM)
  have hScale : M^2*l ≤ 1 := by
    change M^2*(M^2)⁻¹ ≤ 1
    rw [mul_inv_cancel₀ (pow_ne_zero _ hM0.ne')]
  have hCube : a ∈ unitPivotCoefficientCube D :=
    scaledNormalGraphPhase_cube G l κ M hM hl hlup hScale hκ0 hκ hG hLow hTwo hR0 hP
  let c' := fun v : Tangent => l⁻¹*c (l • v)
  have hlin : ContinuousAt (fun v : Tangent => l • v) 0 := continuousAt_const.smul continuousAt_id
  have hT : Tendsto (fun v : Tangent => l • v) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,smul_zero] using hlin
  have hc' : ContinuousAt c' 0 :=
    continuousAt_const.mul ((show ContinuousAt c (l • (0:Tangent)) by simpa using hc).comp hlin)
  have hc'0 : c' 0=0 := by simp [c',hc0]
  have hEqRoot : ∀ᶠ v in 𝓝 (0:Tangent), normalAtParameter D (a,v) 1 (c' v)=0 := by
    filter_upwards [hT.eventually hR] with v hv
    have h := scaledNormalGraphPhase_readout G l κ hLow 1 (by decide) (by decide) ![c' v,v 0,v 1]
    have he : l • (![c' v,v 0,v 1] : PhysicalSpace) = ![c (l • v),(l • v) 0,(l • v) 1] := by
      funext k
      fin_cases k
      · change l*(l⁻¹*c (l • v)) = _
        rw [← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
        rfl
      · rfl
      · rfl
    rw [he,hv,mul_zero] at h
    have hL : l*normalValue D J 1 ![c' v,v 0,v 1]=0 := by simpa only [Nat.reduceSubDiff,pow_one,J] using h
    change normalValue D (zeroInsert (zeroIndex D) a) 1 ![c' v,v 0,v 1] = 0
    rw [normalValue_zeroInsert_drop D J 1 (by decide)]
    exact (mul_eq_zero.mp hL).resolve_left hl.ne'
  have hPiv : normalAtParameter D (a,0) 2 0 ≠ 0 := by rw [hCube.2.2]; exact one_ne_zero
  obtain ⟨_,_,_,_,_,hEq⟩ := centeredGraphRoot_open_data a c' hc'0 hc' hEqRoot hPiv
  have hbound := hCb l hl hlup c hcd a hCube hEq
  change |spatialTaylorCoeff i j c| ≤ C * ((M^2)⁻¹)⁻¹^(i+j) at hbound
  simpa only [inv_inv,pow_mul] using hbound

end PaperI.NullSlice
