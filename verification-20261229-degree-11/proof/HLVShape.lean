import HLVHeight
import PaidPhysical
import DRadius
import DJoin
import DShapeSum

/-! II1592–1632. The source family supplies uniform preparation on its
original low-linear selection. Neither of the two constants depends on the
annular radius, the coarse shape, or the linear cutoff. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.MainAssemblyDecember MeasureTheory
namespace PaperII.LVChart

theorem source_prepared_at {p Ap Bp Cnet : ℝ}
    (D : MainAssemblyDecember.Family 11 p Ap Bp Cnet) (K : Set PhysicalSpace) (hK : IsCompact K) :
    ∃ C W : ℝ, 2 ≤ C ∧ 0 < W ∧ ∀ R : ℝ, ∀ hR : 2 ≤ R,
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      ∀ d : CoarseShapeIndex L hL, ∀ T : ℝ, 1 ≤ T →
        L ≤ d.val 0 ∧ d.val 0 ≤ 1 ∧ 0 < d.val 1 ∧
        2 ≤ C*T ∧ 0 ≤ W*(sourceLogScale 2 R)^3 ∧ 0 < θ ∧ θ ≤ 1 ∧
        PreparedAt d (N d) γ hγ X hX (coefficientAnnulus 11 R)
          (fun F j => CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam F T j)
          (C*T) (W*(sourceLogScale 2 R)^3) := by
  obtain ⟨C,W,hC,hW,h⟩ := source_prepared_uniform_data D K hK
  refine ⟨C,W,hC,hW,?_⟩
  intro R hR L hL θ lam hlam ρ γ hγ N X hX d T hT
  obtain ⟨hd,hd1,q,g,A,hf,hpack,hstop⟩ := h R hR d
  have hd₂ := ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 1).1
  have hP := hC.trans (le_mul_of_one_le_right (by linarith) hT)
  have hΛ := mul_pos hW (pow_pos (sourceLogScale_pos 2 R le_rfl hR) 3)
  have hθ : D.θ K hK ≤ 1 := by linarith [D.mesh K hK]
  exact ⟨hd,hd1,hd₂,hP,hΛ.le,D.hθ K hK,hθ,q,g,A,hf,hpack,hstop T hT⟩

#print axioms source_prepared_at
end PaperII.LVChart
end

/-! II1592–1632. The low-cutoff inequality of the given physical
family leaves a strict power margin after the logarithmic cost. -/
noncomputable section
open PaperI PaperI.MainAssemblyDecember Filter
namespace PaperII.LVChart

theorem family_decay {p Ap Bp Cnet : ℝ}
    (D : MainAssemblyDecember.Family 11 p Ap Bp Cnet) (hp : 1004 < p) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ C : ℝ, 0 < C ∧
      (∀ R : ℝ, 2 ≤ R →
        R^(D.δ*Ap/p-(1-D.δ)*(p-(chi 11:ℝ)-3)/(2*(11:ℝ)*p))*(sourceLogScale 2 R)^(Bp/p)
        ≤ C*R^(-σ)) ∧ Summable (fun n : ℕ => ((2:ℝ)^(n+1))^(-σ)) := by
  let u := p-(chi 11:ℝ)-3
  let σ := (1-D.δ)*u/(8*11*p)
  have hp0 : 0 < p := by linarith
  have hu : 0 < u := by
    norm_num [u, show chi 11 = 1001 by decide]
    linarith
  have hδ : 0 < 1-D.δ := by linarith [D.hδ']
  have hσ : 0 < σ := by unfold σ; positivity
  have hlow : D.δ*Ap/p < (1-D.δ)*u/(4*11*p) := by
    simpa only [Nat.cast_ofNat] using D.low
  have he : D.δ*Ap/p-(1-D.δ)*u/(2*11*p)+σ ≤ -σ := by
    have h4 : (1-D.δ)*u/(4*11*p) = 2*σ := by unfold σ; ring
    have h2 : (1-D.δ)*u/(2*11*p) = 4*σ := by unfold σ; ring
    rw [h4] at hlow
    rw [h2]
    linarith
  obtain ⟨C,hC,hlog⟩ := sourceLogScale_rpow_le 2 (Bp/p) σ le_rfl hσ
  refine ⟨σ,hσ,C,hC,?_,DChart.dyadic_decay hσ⟩
  intro R hR
  have hR0 : 0 < R := by linarith
  calc
    _ ≤ R^(D.δ*Ap/p-(1-D.δ)*u/(2*11*p))*(C*R^σ) :=
      mul_le_mul_of_nonneg_left (hlog R hR) (Real.rpow_nonneg hR0.le _)
    _ = C*R^(D.δ*Ap/p-(1-D.δ)*u/(2*11*p)+σ) := by
      rw [Real.rpow_add hR0]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) he) hC.le

#print axioms family_decay
end PaperII.LVChart
end

/-! II1592–1632. On a bounded support class the physical weights need only be
bounded by a fixed constant. Apply the unit-weight estimate after rescaling
and restore the original weights. This uses no smallness assumption on c₀. -/
noncomputable section
open PaperI PaperI.MainAssemblyDecember PaperII.LowDegrees MeasureTheory
open scoped Classical
namespace PaperII.LVChart

theorem shape_mass {p C Cnet A θ ρ₀ : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hnet : 0 ≤ Cnet) (hA : 0 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hρ₀ : 0 ≤ ρ₀) (K : Set PhysicalSpace) (hK : IsCompact K) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (a : PhysicalSpace → ℂ), SmoothCompactAmplitude a →
      tsupport a ⊆ K → (∀ x, ‖a x‖ ≤ A) →
      ∀ (L : ℝ) (hL : 0 < L) (N : CoarseOrientationFamily L θ hL)
        (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ ρ₀ →
      ∀ (X : Set PhysicalSpace) (hX : Bornology.IsBounded X) (d : CoarseShapeIndex L hL),
      FineShapeOrientationData Cnet L 1 θ d.val hL (N d) →
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos hθ) hρ
      let b := coarseIndexMassWeight C a 25 26 (by norm_num) (by norm_num) L θ hL γ ρ
      coarseIncidenceMass L θ hL N γ hγ X hX 11 p b d ≤
        W * (d.val 0)^(p-(chi 11:ℝ)-3) * (d.val 1)^(p-(chi 11:ℝ)-1) * (d.val 2)^(p-(chi 11:ℝ)+1) := by
  let Z := 1 + C*A*26^3*volume.real physicalUnitBall*ρ₀^3
  have hZ : 0 < Z := by unfold Z; positivity
  have hCZ := div_nonneg hC hZ.le
  let B := weightedMassClassConstant Cnet (C/Z) A K 1 26 11 p / θ^9
  have hB : 0 ≤ B := div_nonneg
    (weightedMassClassConstant_nonneg _ _ _ K hnet hCZ hA 1 26 one_pos (by norm_num) 11 p)
    (pow_nonneg hθ.le _)
  refine ⟨Z^p * B, by positivity, ?_⟩
  intro a ha haK haA L hL N ρ hρ hρ' X hX d hN γ hγ b
  let b' := coarseIndexMassWeight (C/Z) a 25 26 (by norm_num) (by norm_num) L θ hL γ ρ
  have hb' : ∀ j, 0 ≤ b' j := coarseIndexMassWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ hCZ
  have hscale (j) : b j = Z * b' j := by
    dsimp only [b,b',coarseIndexMassWeight,affineMassWeight]
    rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ hZ.ne']
  have hbound (j) : b' j ≤ 1 := by
    apply le_of_mul_le_mul_left _ hZ
    rw [← hscale, mul_one]
    have he : b j ≤ C*A*26^3*volume.real physicalUnitBall*ρ^3 :=
      affineMassWeight_le_volume C hC a A haA
        (fixedPhysicalBump 25 26 (by norm_num) (by norm_num))
        (fun u => ⟨fixedPhysicalBump_nonneg _ _ _ _ u, fixedPhysicalBump_le_one _ _ _ _ u⟩)
        26 (by norm_num) (fixedPhysicalBump_tsupport_subset _ _ _ _) _ ρ hρ _
    exact he.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρ' 3)
      (by positivity)).trans (le_add_of_nonneg_left zero_le_one))
  have heq : coarseIncidenceMass L θ hL N γ hγ X hX 11 p b d =
      Z^p * coarseIncidenceMass L θ hL N γ hγ X hX 11 p b' d := by
    unfold coarseIncidenceMass
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hscale, Real.mul_rpow hZ.le (hb' _), mul_assoc]
  have hm : coarseIncidenceMass L θ hL N γ hγ X hX 11 p b' d ≤
      (weightedMassBoundConstant Cnet (C/Z) a 1 26 11 p / θ^9) *
        (d.val 0)^(p-(chi 11:ℝ)-3) * (d.val 1)^(p-(chi 11:ℝ)-1) * (d.val 2)^(p-(chi 11:ℝ)+1) :=
    coarseWeightedMass_le 11 p (C/Z) Cnet hp hCZ hnet a ha 25 26 (by norm_num) (by norm_num)
      L θ hL N 1 ρ one_pos hθ hθ1 hρ X hX d hN (fun j => hbound ⟨d,j⟩)
  have hd (i) := ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 i).1
  rw [heq, mul_assoc (Z^p), mul_assoc (Z^p), mul_assoc (Z^p)]
  refine mul_le_mul_of_nonneg_left (hm.trans ?_) (Real.rpow_nonneg hZ.le _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hd 2).le _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hd 1).le _)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hd 0).le _)
  exact div_le_div_of_nonneg_right
    (weightedMassBoundConstant_le_class Cnet _ A hnet hCZ K hK a haK haA 1 26 one_pos
      (by norm_num) 11 p) (pow_nonneg hθ.le _)

#print axioms shape_mass
end PaperII.LVChart
end

/-! II1592–1632. Take the p-th roots of the measurable majorants
before summing over shapes. The bound uses Minkowski without a cardinality
loss or a requirement that the allocation rule be measurable. -/
noncomputable section
open PaperI MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LVChart

theorem sum_majorants {ι : Type} [Fintype ι] {p : ℝ} (hp : 1 < p)
    (U : Set (CoefficientSpace 11)) (g : ι → CoefficientSpace 11 → ℝ)
    (hg : ∀ i F, 0 ≤ g i F) (T : ι → ℝ)
    (h : ∀ i, ∃ f : CoefficientSpace 11 → ℝ≥0∞, Measurable f ∧
      (∀ F ∈ U, (ENNReal.ofReal (g i F))^p ≤ f F) ∧
      (∫⁻ F, f F ∂coefficientMeasure 11) ≤ ENNReal.ofReal (T i))
    (hT : ∀ i, 0 ≤ T i) :
    eLpNorm (fun F => ∑ i, g i F) (ENNReal.ofReal p) ((coefficientMeasure 11).restrict U) ≤
      ENNReal.ofReal (∑ i, (T i)^(p⁻¹)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  choose f hf hdom hint using h
  let u (i : ι) (F : CoefficientSpace 11) := (f i F)^(p⁻¹)
  let N (v : CoefficientSpace 11 → ℝ≥0∞) :=
    (∫⁻ F, v F ^ p ∂coefficientMeasure 11) ^ (1 / p)
  have hu (i : ι) : Measurable (u i) := (hf i).pow_const _
  have hN : N 0 = 0 := by
    simp [N, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0)]
  have htriangle : N (∑ i, u i) ≤ ∑ i, N (u i) :=
    Finset.le_sum_of_subadditive_on_pred N Measurable hN
      (fun _ _ ha hb => ENNReal.lintegral_Lp_add_le ha.aemeasurable hb.aemeasurable hp.le)
      (fun _ _ ha hb => ha.add hb) u (fun i _ => hu i)
  have hmeas : Measurable (fun F => ((∑ i, u i) F) ^ p) := by
    simp_rw [Finset.sum_apply]
    exact (Finset.measurable_sum _ fun i _ => hu i).pow_const _
  refine le_trans ?_ (htriangle.trans ?_)
  · rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hp0.le)
    refine (setLIntegral_mono hmeas ?_).trans (setLIntegral_le_lintegral U _)
    intro F hF
    apply ENNReal.rpow_le_rpow _ hp0.le
    rw [Real.enorm_eq_ofReal (Finset.sum_nonneg fun i _ => hg i F),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hg i F), Finset.sum_apply]
    exact Finset.sum_le_sum fun i _ => (ENNReal.le_rpow_inv_iff hp0).mpr (hdom i F hF)
  · rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hT i) _)]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold N u
    simp_rw [ENNReal.rpow_inv_rpow hp0.ne', one_div]
    rw [← ENNReal.ofReal_rpow_of_nonneg (hT i) (inv_nonneg.mpr hp0.le)]
    exact ENNReal.rpow_le_rpow (hint i) (inv_nonneg.mpr hp0.le)

#print axioms sum_majorants
end PaperII.LVChart
end

/-! II1592–1632. The positive and complex sums use exactly the same
original indices on every coarse physical shape. Inactive shapes contribute
zero even when the catalogue itself is nonempty. -/
noncomputable section
open PaperI PaperII.Anchors MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LVChart

variable (L θ : ℝ) (hL : 0 < L) (N : CoarseOrientationFamily L θ hL)
  (γ : ℝ) (hγ : 0 < γ) (X : Set PhysicalSpace) (hX : Bornology.IsBounded X)

def physicalSum (ρ lam : ℝ) (hlam : 0 < lam) (K : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (e : ∀ d : CoarseShapeIndex L hL, CoefficientSpace 11 →
      ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX) → Prop)
    (F : CoefficientSpace 11) : ℂ :=
  ∑ d : CoarseShapeIndex L hL, ∑ j : ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX),
    if e d F j then coarseIndexIntegral 25 26 (by norm_num) (by norm_num)
      L θ hL N γ hγ X hX ρ 1 lam hlam K a F ⟨d,j.val⟩ else 0

def positiveSum (ρ : ℝ) (a : PhysicalSpace → ℂ) (C : ℝ)
    (e : ∀ d : CoarseShapeIndex L hL, CoefficientSpace 11 →
      ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX) → Prop)
    (F : CoefficientSpace 11) : ℝ :=
  ∑ d : CoarseShapeIndex L hL, ∑ j : ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX),
    if e d F j then coarseIndexMassWeight C a 25 26 (by norm_num) (by norm_num)
      L θ hL γ ρ ⟨d,j.val⟩ * |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det| else 0

theorem physical_sum (ρ lam : ℝ) (hlam : 0 < lam) (K : Set PhysicalSpace)
    (a : PhysicalSpace → ℂ) (R T C p : ℝ) (hp : 1 < p) (hC : 1 ≤ C)
    (ha : SmoothCompactAmplitude a)
    (hcov : ∀ F ∈ coefficientAnnulus 11 R, ∀ x ∈ K, CoarseGreedyBumpCover 25 26
      (by norm_num) (by norm_num) L θ hL N γ hγ X hX ρ 1 lam hlam F x)
    (cost : CoarseShapeIndex L hL → ℝ) (hc : ∀ d, 0 ≤ cost d)
    (e : ∀ d : CoarseShapeIndex L hL, CoefficientSpace 11 →
      ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX) → Prop)
    (he : ∀ d Y j, e d Y j → CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam Y T ⟨d,j.val⟩)
    (hd : ∀ d, Dominated (fun j => |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|)
      (e d) (coefficientAnnulus 11 R) p (cost d)) :
    let b := coarseIndexMassWeight C a 25 26 (by norm_num) (by norm_num) L θ hL γ ρ
    let active := fun d : CoarseShapeIndex L hL =>
      ∃ F ∈ coefficientAnnulus 11 R, ∃ j : ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX),
        CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam F T ⟨d,j.val⟩
    let rhs := ENNReal.ofReal (∑ d : CoarseShapeIndex L hL, if active d then
      (cost d * coarseIncidenceMass L θ hL N γ hγ X hX 11 p b d)^(p⁻¹) else 0)
    eLpNorm (positiveSum L θ hL N γ hγ X hX ρ a C e) (ENNReal.ofReal p)
      ((coefficientMeasure 11).restrict (coefficientAnnulus 11 R)) ≤ rhs ∧
    eLpNorm (physicalSum L θ hL N γ hγ X hX ρ lam hlam K a e) (ENNReal.ofReal p)
      ((coefficientMeasure 11).restrict (coefficientAnnulus 11 R)) ≤ rhs := by
  intro b active rhs
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb : ∀ j, 0 ≤ b j :=
    coarseIndexMassWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ (zero_le_one.trans hC)
  let J (d : CoarseShapeIndex L hL) := fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX
  let g (d : CoarseShapeIndex L hL) (F : CoefficientSpace 11) :=
    ∑ j : ↥(J d), if e d F j then b ⟨d,j.val⟩ * |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det| else 0
  let W (d : CoarseShapeIndex L hL) :=
    if active d then cost d * coarseIncidenceMass L θ hL N γ hγ X hX 11 p b d else 0
  have hg (d F) : 0 ≤ g d F := by
    apply Finset.sum_nonneg
    intro j _
    split
    · exact mul_nonneg (hb _) (abs_nonneg _)
    · exact le_rfl
  have hW (d) : 0 ≤ W d := by
    unfold W
    split
    · exact mul_nonneg (hc d) (coarseIncidenceMass_nonneg _ _ _ _ _ _ _ _ p b hb d)
    · exact le_rfl
  have hpos : eLpNorm (positiveSum L θ hL N γ hγ X hX ρ a C e) (ENNReal.ofReal p)
      ((coefficientMeasure 11).restrict (coefficientAnnulus 11 R)) ≤ rhs := by
    refine (sum_majorants hp (coefficientAnnulus 11 R) g hg W ?_ hW).trans_eq ?_
    · intro d
      by_cases hact : active d
      · have hm : coarseIncidenceMass L θ hL N γ hγ X hX 11 p b d =
            ∑ j : ↥(J d), b ⟨d,j.val⟩^p * |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|^(p-(chi 11:ℝ)) :=
          ((J d).sum_coe_sort (fun j => b ⟨d,j⟩^p *
            |(coarseIndexFrame L θ hL ⟨d,j⟩).val.det|^(p-(chi 11:ℝ)))).symm
        unfold W
        rw [if_pos hact,hm]
        exact hd d (fun j => b ⟨d,j.val⟩) (fun j => hb _)
      · refine ⟨fun _ => 0,measurable_const,?_,by simp⟩
        intro F hF
        have hnone (j : ↥(J d)) : ¬ e d F j := fun hj => hact ⟨F,hF,j,he d F j hj⟩
        simp [g,hnone,ENNReal.zero_rpow_of_pos hp0]
    · apply congrArg ENNReal.ofReal
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold W
      split <;> simp [*,Real.zero_rpow (inv_pos.mpr hp0).ne']
  refine ⟨hpos, le_trans (eLpNorm_mono_ae_real ?_) hpos⟩
  refine (ae_restrict_mem (measurableSet_coefficientAnnulus 11 R)).mono ?_
  intro F hF
  unfold physicalSum positiveSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  by_cases hj : e d F j
  · rw [if_pos hj,if_pos hj,mul_comm]
    exact coarseIndexMassWeight_dominates C hC a ha 25 26 (by norm_num) (by norm_num)
      L θ hL N γ hγ X hX ρ 1 lam hlam K F (hcov F hF) ⟨d,j.val⟩
  · rw [if_neg hj,if_neg hj,norm_zero]

#print axioms positiveSum
#print axioms physicalSum
#print axioms physical_sum
end PaperII.LVChart
end

/-! II1592–1632. The physical sum runs over the original coarse shapes
admitting at least one selected label at the prescribed radius. -/
noncomputable section
open PaperI PaperI.MainAssemblyDecember PaperII.LowDegrees MeasureTheory
open scoped Classical
namespace PaperII.LVChart

theorem shape_budget {p Ap Bp Cnet η : ℝ} (D : Family 11 p Ap Bp Cnet)
    (hp : 1004 < p) (_hη : 0 < η) (_hq : (1+η)*(p-1) < 1139) (hnet : 0 ≤ Cnet)
    (K : Set PhysicalSpace) (hK : IsCompact K)
    (A Cinc C : ℝ) (hA : 0 ≤ A) (hinc : 0 ≤ Cinc) (hC : 1 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a : PhysicalSpace → ℂ), SmoothCompactAmplitude a →
      tsupport a ⊆ K → (∀ x, ‖a x‖ ≤ A) → ∀ (R : ℝ) (hR : 2 ≤ R),
      let L := D.c_len K hK / R
      let hL : 0 < L := div_pos (D.hc_len K hK) (by linarith)
      let θ := D.θ K hK
      let lam := sourceRegularization 2 2 R
      let hlam := sourceRegularization_pos 2 2 R le_rfl le_rfl hR
      let ρ := D.c0 K hK * Real.sqrt lam
      let γ := 1 * θ * ρ
      let hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK))
        (mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam))
      let N := D.N K hK R hR
      let X := D.X K hK
      let hX := D.hX K hK
      let b := coarseIndexMassWeight C a 25 26 (by norm_num) (by norm_num) L θ hL γ ρ
      let active := fun d : CoarseShapeIndex L hL =>
        ∃ F ∈ coefficientAnnulus 11 R, ∃ j : ↥(fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX),
          CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam F (R^D.δ) ⟨d,j.val⟩
      (∑ d : CoarseShapeIndex L hL, if active d then
        (Cinc*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp*(d.val 1)^(-middleLoss 11 ((1+η)*(p-1))) *
          coarseIncidenceMass L θ hL N γ hγ X hX 11 p b d)^(p⁻¹) else 0) ≤
        M*R^(D.δ*Ap/p-(1-D.δ)*(p-(chi 11:ℝ)-3)/(2*(11:ℝ)*p))*(sourceLogScale 2 R)^(Bp/p) := by
  have hp' : (chi 11:ℝ)+3 < p := by norm_num [show chi 11 = 1001 by decide]; linarith
  obtain ⟨hp1,_,hu,hv,hw⟩ := degree11_powers p η hp'
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hθ1 : D.θ K hK ≤ 1 := by linarith [D.mesh K hK]
  let ρ₀ := D.c0 K hK * Real.sqrt (sourceRegularization 2 2 2)
  have hρ₀ : 0 ≤ ρ₀ := mul_nonneg (D.hc0 K hK).le (Real.sqrt_nonneg _)
  obtain ⟨W,hW,hm⟩ := shape_mass hp1.le (zero_le_one.trans hC) hnet hA
    (D.hθ K hK) hθ1 hρ₀ K hK
  obtain ⟨J,hJ,hshort⟩ :=
    source_selected_inverseTaylor_shortness 11 (by decide) _ (D.hX K hK) 2 2 le_rfl le_rfl
  let H := (J*((↑(11:ℕ):ℝ)+1))^((↑(11:ℕ):ℝ)⁻¹)
  have hH : 0 ≤ H := by unfold H; positivity
  let loss := middleLoss 11 ((1+η)*(p-1))
  let u := p-(chi 11:ℝ)-3
  let v := p-(chi 11:ℝ)-1-loss
  let w := p-(chi 11:ℝ)+1
  refine ⟨annularDyadicConstant (Cinc*W) H p u v w,
    annularDyadicConstant_nonneg _ _ _ _ _ _ (mul_nonneg hinc hW) hH hp0 hu hv hw, ?_⟩
  intro a ha haK haA R hR L hL θ lam hlam ρ γ hγ N X hX b active
  have hR0 : 0 < R := by linarith
  have hρ : 0 < ρ := mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam)
  have hρ' : ρ ≤ ρ₀ := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sourceRegularization_le_at_two 2 2 R le_rfl le_rfl hR)) (D.hc0 K hK).le
  have hLR := sourceLogScale_pos 2 R le_rfl hR
  have hT : 1 ≤ R^D.δ := Real.one_le_rpow (by linarith) D.hδ.le
  have hN := (D.cover K hK a ha haK R hR).1
  have hb : ∀ j, 0 ≤ b j := coarseIndexMassWeight_nonneg _ _ _ _ _ _ _ _ _ _ _ (zero_le_one.trans hC)
  have hd (d : CoarseShapeIndex L hL) (i : Fin 3) : 0 < d.val i :=
    ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 i).1
  let f := fun d : CoarseShapeIndex L hL =>
    Cinc*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp*(d.val 1)^(-loss) *
      coarseIncidenceMass L θ hL N γ hγ X hX 11 p b d
  have hf (d) : 0 ≤ f d := by
    have hd2 := hd d 1
    exact mul_nonneg (by positivity) (coarseIncidenceMass_nonneg _ _ _ _ _ _ _ _ p b hb d)
  refine le_trans (DChart.active_shape_sum (T:=Cinc*W*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp)
    (H:=H*R^(-(1-D.δ)/(↑(11:ℕ):ℝ))) hp0 (by positivity) (by positivity)
    hu hv hw active f hf ?_ ?_) ?_
  · rintro d ⟨F,hF,j,hsel⟩
    exact annular_power_cutoff (k:=11) (by decide) (J*((↑(11:ℕ):ℝ)+1)) R (d.val 0) D.δ
      (by positivity) hR0 (hd d 0)
      (hshort R hR L θ hL (D.hθ K hK) (D.mesh K hK).le N γ hγ ρ 1 F hF.1 hF.2 _
        hT ⟨d,j.val⟩ hsel.1 hsel.2).2
  · intro d
    have hd2 := hd d 1
    refine (mul_le_mul_of_nonneg_left (hm a ha haK haA L hL N ρ hρ hρ' X hX d (hN d))
      (show 0 ≤ Cinc*(R^D.δ)^Ap*(sourceLogScale 2 R)^Bp*(d.val 1)^(-loss) by positivity)).trans_eq ?_
    exact middleSide_resource_identity Cinc (R^D.δ) (sourceLogScale 2 R) W _ _ _ Ap Bp
      u (p-(chi 11:ℝ)-1) w loss hd2
  · simpa only [Nat.cast_ofNat] using
      (annular_dyadic_factor_identity (Cinc*W) H R (sourceLogScale 2 R) p Ap Bp D.δ u v w
        11 (mul_nonneg hinc hW) hH hR0 hLR).le

#print axioms shape_budget
end PaperII.LVChart
end
