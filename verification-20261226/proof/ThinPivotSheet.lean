import ThinPivotSheetJets

/- ThinPivotSheetScale -/
/-! Bound the unscaled normal derivative and two pulled-back Hessian
entries on the complete coefficient window, then divide by the actual
nonzero normal derivative. -/
noncomputable section
namespace PaperI.Incidence
open FullParentCore GaussNull

theorem sheet_jet_power (k : ℕ) :
    ∃ z : ℕ, ∀ {P : ℝ} {a n : ℕ} {J : CoefficientSpace k}, 2 ≤ P → n+2 ≤ k →
    coefficientEuclideanNorm J ≤ P^a →
    |originalNormalPhase J (n+1) 0| ≤ P^(z+a) ∧
    |normalSecondForm J n 0 ![0,1,0] ![0,1,0]| ≤ P^(z+a) ∧
    |normalSecondForm J n 0 ![0,0,1] ![0,1,0]| ≤ P^(z+a) := by
  obtain ⟨C,_,h⟩ := coefficient_normal_jet_bounds k
  obtain ⟨z,hz⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ)<2)
  refine ⟨z,?_⟩
  intro P a n J hp hn hc
  have hP : 0 < P := by linarith
  have hC : C ≤ P^z := hz.le.trans (pow_le_pow_left₀ (by norm_num) hp _)
  obtain ⟨h1,h2⟩ := h 1 le_rfl J 0 (by rw [physicalEuclideanNorm_zero]; norm_num) n hn
  have hu : C*1^k*coefficientEuclideanNorm J ≤ P^(z+a) := by
    rw [one_pow,mul_one,pow_add]
    exact mul_le_mul hC hc (coefficientEuclideanNorm_nonneg _) (by positivity)
  have hx : ‖(![1,0,0]:PhysicalSpace)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> simp
  have hy : ‖(![0,1,0]:PhysicalSpace)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> simp
  have ht : ‖(![0,0,1]:PhysicalSpace)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> simp
  rw [← originalNormalPhase_dx,normalSecondForm_eq_fderiv,normalSecondForm_eq_fderiv]
  exact ⟨linear_abs_le_of_norm_le _ _ (h1.trans hu) _ hx,
    bilinear_abs_le_of_norm_le _ _ (h2.trans hu) _ _ hy hy,
    bilinear_abs_le_of_norm_le _ _ (h2.trans hu) _ _ hy ht⟩

theorem sheet_power_bounds {P κ r s W : ℝ} {z a L : ℕ} (hp : 2 ≤ P)
    (hL : z+a+a+1 ≤ L)
    (hW : (P^a)⁻¹ ≤ W) (hκ : W ≤ |κ|) (hκ' : |κ| ≤ P^(z+a))
    (hm : W*|κ| ≤ |-(s*κ)|)
    (hy : |-(r*κ)| ≤ P^(z+a)) (hz : |-(s*κ)| ≤ P^(z+a)) :
    (P^L)⁻¹ ≤ |κ| ∧ |κ| ≤ P^L ∧ |r|+|s| ≤ P^L ∧ (P^L)⁻¹ ≤ |s| := by
  have h1 : 1 ≤ P := by linarith
  have h0 : 0 < P := by linarith
  have hpos : 0 < |κ| := lt_of_lt_of_le (by positivity) (hW.trans hκ)
  have hi : (P^L)⁻¹ ≤ W :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega : a ≤ L))).trans hW
  rw [abs_neg,abs_mul] at hm hy hz
  have hb {x : ℝ} (hx : |x| * |κ| ≤ P^(z+a)) : |x| ≤ P^(z+a+a) := by
    have he := (mul_le_mul_of_nonneg_left (hW.trans hκ) (abs_nonneg x)).trans hx
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)] at he
    rw [pow_add P (z+a)]
    exact he
  refine ⟨hi.trans hκ,hκ'.trans (pow_le_pow_right₀ h1 (by omega)),?_,
    hi.trans (le_of_mul_le_mul_right hm hpos)⟩
  refine (add_le_add (hb hy) (hb hz)).trans (le_trans ?_ (pow_le_pow_right₀ h1 hL))
  rw [← two_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right hp (by positivity)

#print axioms sheet_jet_power
#print axioms sheet_power_bounds
end PaperI.Incidence
end

/- ThinPivotSheetRead -/
/-! Exact graph readouts in the full endpoint coordinates. The mixed
entry is read in the order Z,Y used by the original physical stop. -/
noncomputable section
namespace PaperI.Incidence
open FullParentCore PaperII.QuarticConnection Filter
open scoped ContDiff Topology
variable {k n : ℕ} {c d : Plane → ℝ} {p : Plane} {F : CoefficientSpace k}

theorem sheet_readout (hn : 1 ≤ n) (hc : ContDiffAt ℝ 2 c p)
    (hr : ∀ᶠ v in 𝓝 p, originalNormalPhase F n ![c v,v.1,v.2] = 0)
    (d : Plane → ℝ) :
    let g := tangentFrame c d p
    let J := originalUpperCoefficientPullback F g
    let κ := originalNormalPhase J (n+1) 0
    normalSecondForm J n 0 ![0,1,0] ![0,1,0] = -(graphYY c p*κ) ∧
    normalSecondForm J n 0 ![0,0,1] ![0,1,0] = -(mixedCurvature c d p*κ) := by
  intro g
  have hy : frameLinearMap (originalUpperLinearMatrix g) ![0,1,0] = frameY g := by
    rw [frameLinearMap_apply]
    ext i
    fin_cases i <;> simp [originalUpperLinearMatrix,frameY,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  have hz : frameLinearMap (originalUpperLinearMatrix g) ![0,0,1] = frameZ g := by
    rw [frameLinearMap_apply]
    ext i
    fin_cases i <;> simp [originalUpperLinearMatrix,frameZ,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  have h := originalNullFrame_mixed_graph F n c p g hc hr rfl rfl rfl
  rw [neg_mul] at h
  dsimp only
  rw [normalSecondForm_pullback _ _ hn,normalSecondForm_pullback _ _ hn,
    sheet_normal,sheet_origin,hy,hz]
  exact ⟨sheet_yy hc hr d,h⟩

theorem sheet_coeff {q : PhysicalSpace} {Q : PositiveFrame} {W : CoreOuterThresholds}
    {H : ℝ} {g : Fin 6 → ℝ} (h : CoreOuterFrame F n q Q W H g) :
    coefficientEuclideanNorm (originalUpperCoefficientPullback F g) ≤ W.stop := by
  let S : AugmentedState k := (originalUpperCoefficientPullback F g,
    originalModelBoxPhysicalCenter q Q g,(originalModelBoxPhysicalFrame Q g).val)
  have hs : AugmentedTranslationStopped W.stop S := h.2.2.2.2.2.2.2.2.2.1
  exact (pivot_phase_le S).trans hs.1

theorem sheet_root {q : PhysicalSpace} {Q : PositiveFrame} {W : CoreOuterThresholds}
    {H : ℝ} {g : Fin 6 → ℝ} (h : CoreOuterFrame F n q Q W H g)
    (hg : frameCenter g = ![c p,p.1,p.2]) :
    originalNormalPhase F n ![c p,p.1,p.2] = 0 ∧
    W.pivot ≤ |originalNormalPhase F (n+1) ![c p,p.1,p.2]| := by
  have hκ := h.2.2.1
  rw [sheet_normal,hg] at hκ
  exact ⟨hg ▸ h.1.1,hκ⟩

#print axioms sheet_readout
#print axioms sheet_coeff
#print axioms sheet_root
end PaperI.Incidence
end

/- ThinPivotSheet -/
/-! On any one continuous selected root over an open domain, the
unmodified pointwise outer tests imply the full endpoint sheet data.
No projection, selection or global graph decomposition is asserted. -/
noncomputable section
namespace PaperI.Incidence
open FullParentCore PaperII.QuarticConnection Filter Set CollarH3
open scoped ContDiff Topology
variable {k n : ℕ} {E : Set Plane} {c d : Plane → ℝ} {F : CoefficientSpace k}
    {q : PhysicalSpace} {Q : PositiveFrame} {W : CoreOuterThresholds} {H : ℝ}

theorem sheet_selected (ho : IsOpen E) (hc : ContinuousOn c E)
    (hw : 0 < W.pivot)
    (hf : ∀ p ∈ E, ∃ g, CoreOuterFrame F n q Q W H g ∧
      frameCenter g = ![c p,p.1,p.2] ∧ g 3 = d p) :
    ContDiffOn ℝ ∞ c E ∧
    (∀ p ∈ E, originalNormalPhase F n ![c p,p.1,p.2] = 0) ∧
    (∀ p ∈ E, graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0) ∧
    (∀ p ∈ E, CoreOuterFrame F n q Q W H (tangentFrame c d p)) := by
  have h0 (p) (hp : p ∈ E) : originalNormalPhase F n ![c p,p.1,p.2] = 0 := by
    obtain ⟨g,hg,he,_⟩ := hf p hp
    exact (sheet_root hg he).1
  have hx (p) (hp : p ∈ E) :
      ContDiffAt ℝ ∞ c p ∧ graphZZ c p+2*d p*graphYZ c p+(d p)^2*graphYY c p=0 ∧
      CoreOuterFrame F n q Q W H (tangentFrame c d p) := by
    obtain ⟨g,hg,he,hd⟩ := hf p hp
    have hk := abs_pos.mp (hw.trans_le (sheet_root hg he).2)
    have hroot : ∀ᶠ v in 𝓝 p, originalNormalPhase F n ![c v,v.1,v.2] = 0 :=
      (show ∀ᶠ v in 𝓝 p, v ∈ E from ho.mem_nhds hp).mono h0
    have hu := sheet_smooth (hc.continuousAt (ho.mem_nhds hp)) hroot hk
    obtain ⟨hh,hn⟩ := sheet_rows (hu.of_le (by decide)) hroot hk hg.1 he hd
    exact ⟨hu,hn,hh ▸ hg⟩
  exact ⟨fun p hp => (hx p hp).1.contDiffWithinAt,h0,fun p hp => (hx p hp).2.1,
    fun p hp => (hx p hp).2.2⟩

theorem pivot_null_sheet_uniform (k a : ℕ) :
    ∃ L₀ : ℕ, ∀ {P : ℝ} {m L : ℕ} {F : CoefficientSpace k} {q : PhysicalSpace}
      {Q : PositiveFrame} {W : CoreOuterThresholds} {H : ℝ}
      {E : Set Plane} {c d : Plane → ℝ},
      2 ≤ m → m+1 ≤ k → 2 ≤ P → L₀ ≤ L →
      (P^a)⁻¹ ≤ W.pivot → W.stop ≤ P^a → IsOpen E → ContinuousOn c E →
      (∀ p ∈ E, ∃ g, CoreOuterFrame F (m-1) q Q W H g ∧
        frameCenter g = ![c p,p.1,p.2] ∧ g 3 = d p) →
      NullSheetData m F E c d P L L := by
  obtain ⟨z,hz⟩ := sheet_jet_power k
  refine ⟨z+a+a+1,?_⟩
  intro P m L F q Q W H E c d hm hk hp hL hw hs ho hc hf
  have hP : 0 < P := by linarith
  obtain ⟨hc',hr,hn,hg⟩ := sheet_selected ho hc (lt_of_lt_of_le (by positivity) hw) hf
  have hb (p) (h : p ∈ E) :
      (P^L)⁻¹ ≤ |originalNormalPhase F m ![c p,p.1,p.2]| ∧
      |originalNormalPhase F m ![c p,p.1,p.2]| ≤ P^L ∧
      |graphYY c p|+|mixedCurvature c d p| ≤ P^L ∧
      (P^L)⁻¹ ≤ |mixedCurvature c d p| := by
    have hroot : ∀ᶠ v in 𝓝 p, originalNormalPhase F (m-1) ![c v,v.1,v.2]=0 :=
      (show ∀ᶠ v in 𝓝 p, v ∈ E from ho.mem_nhds h).mono hr
    have hu := hg p h
    obtain ⟨hk',hy,ht⟩ := hz hp (by omega : m-1+2 ≤ k) ((sheet_coeff hu).trans hs)
    have he := hu.2.2.2.1
    obtain ⟨hY,hZ⟩ := sheet_readout (by omega : 1 ≤ m-1)
      ((hc'.contDiffAt (ho.mem_nhds h)).of_le (by decide)) hroot d
    rw [hY] at hy
    rw [hZ] at ht he
    have hb' := sheet_power_bounds hp hL hw hu.2.2.1 hk' he hy ht
    rw [sheet_normal,Nat.sub_add_cancel (by omega : 1 ≤ m)] at hb'
    exact hb'
  refine ⟨ho,hc',hr,hn,fun p h => (hb p h).1,fun p h => (hb p h).2.1,?_,
    fun p h => (hb p h).2.2.1,fun p h => (hb p h).2.2.2⟩
  intro p h
  exact (sheet_coeff (hg p h)).trans (hs.trans (pow_le_pow_right₀ (by linarith) (by omega)))

#print axioms sheet_selected
#print axioms pivot_null_sheet_uniform
end PaperI.Incidence
end
