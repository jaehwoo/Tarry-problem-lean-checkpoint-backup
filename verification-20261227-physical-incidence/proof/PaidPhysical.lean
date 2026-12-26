import PaidSetup

/-! II5145–5172. Hölder across the actual image of the RQ map.
The empty family is included. The subcollection is used only via
pointwise domination by the measurable original selection. -/
noncomputable section
open PaperI PaperI.Incidence MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LowDegrees

variable {k : ℕ} {p : ℝ} {κ ι : Type} [Fintype κ]

theorem sum_bins [DecidableEq ι] {U : Set (CoefficientSpace k)} {cost : ℝ}
    (hp : 1 < p) (q : κ → ι) (vol : κ → ℝ) (hv : ∀ j, 0 ≤ vol j)
    (sel : CoefficientSpace k → κ → Prop)
    (hm : ∀ j, MeasurableSet {F | sel F j})
    (h : ∀ i ∈ Finset.univ.image q, Estimate vol (fun F j => q j = i ∧ sel F j) U p cost) :
    Estimate vol sel U p (((Finset.univ.image q).card : ℝ)^p * cost) := by
  intro b hb
  let I := Finset.univ.image q
  let S := fun (i : ι) (F : CoefficientSpace k) (j : κ) => q j = i ∧ sel F j
  let f : ι → CoefficientSpace k → ℝ := fun i F =>
    ∑ j, @ite ℝ (S i F j) (Classical.propDecidable _) (b j * vol j) 0
  let M := ∑ j, b j^p * vol j^(p-(chi k:ℝ))
  have hf (i : ι) (F) : 0 ≤ f i F := by
    apply Finset.sum_nonneg
    intro j _
    split
    · exact mul_nonneg (hb j) (hv j)
    · exact le_rfl
  have hmeas (i : ι) : Measurable (fun F => (ENNReal.ofReal (f i F))^p) := by
    refine Measurable.pow_const (Measurable.ennreal_ofReal ?_) _
    apply Finset.measurable_sum
    intro j _
    have hset : MeasurableSet {F | S i F j} := by
      by_cases hij : q j = i
      · simpa [S,hij] using hm j
      · simp [S,hij]
    exact Measurable.ite hset measurable_const measurable_const
  have hsum (F : CoefficientSpace k) :
      (∑ i ∈ I, ENNReal.ofReal (f i F)) =
        ENNReal.ofReal (∑ j, if sel F j then b j * vol j else 0) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i F)]
    unfold f
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_eq_single_of_mem (q j) (Finset.mem_image_of_mem q (Finset.mem_univ _))]
    · simp [S]
    · intro i _ hne
      simp [S,Ne.symm hne]
  have hc : (I.card : ℝ)^(p-1) * I.card = (I.card : ℝ)^p := by
    by_cases hi : (I.card : ℝ) = 0
    · rw [hi,mul_zero,Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← Real.rpow_add_one hi,sub_add_cancel]
  let C := ENNReal.ofReal ((I.card : ℝ)^(p-1))
  calc
    _ ≤ ∫⁻ F in U, C * ∑ i ∈ I, (ENNReal.ofReal (f i F))^p ∂coefficientMeasure k := by
      apply lintegral_mono
      intro F
      dsimp only
      rw [← hsum F]
      unfold C
      rw [← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg I.card) (by linarith : 0 ≤ p-1),ENNReal.ofReal_natCast]
      exact ENNReal.rpow_sum_le_const_mul_sum_rpow I _ hp.le
    _ ≤ C * ∑ _i ∈ I, ENNReal.ofReal (cost * M) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finset_sum I (fun i _ => hmeas i)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi => h i hi b hb)) (zero_le C)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg I.card)]
      unfold C
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg I.card) _),
        ← mul_assoc,hc,← mul_assoc]

#print axioms sum_bins
end PaperII.LowDegrees


/-! Paper II 5145–5147, 5172. The middle-side loss is paid in the
physical shape, independently of the dyadic diagonal in the RQ bin. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.MainAssemblyDecember MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LowDegrees

variable {k : ℕ} {p Ap Bp Cnet loss C₀ : ℝ} {m n : ℕ}

theorem estimate_subset {κ : Type} [Fintype κ] {vol : κ → ℝ}
    (hp : 1 < p) (hv : ∀ j, 0 ≤ vol j)
    {sel sub : CoefficientSpace k → κ → Prop} {U : Set (CoefficientSpace k)}
    (hU : MeasurableSet U) {A B : ℝ} (hAB : A ≤ B)
    (hsub : ∀ F ∈ U, ∀ j, sub F j → sel F j)
    (h : Estimate vol sel U p A) :
    Estimate vol sub U p B := by
  intro b hb
  refine le_trans ?_ ((h b hb).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hAB (Finset.sum_nonneg (fun j _ =>
      mul_nonneg (Real.rpow_nonneg (hb j) _) (Real.rpow_nonneg (hv j) _))))))
  refine lintegral_mono_ae ((ae_restrict_mem hU).mono ?_)
  intro F hF
  apply ENNReal.rpow_le_rpow _ (by linarith : 0 ≤ p)
  refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum ?_)
  intro j _
  by_cases hs : sub F j
  · simp [hs,hsub F hF j hs]
  · simp only [if_neg hs]
    split
    · exact mul_nonneg (hb j) (hv j)
    · exact le_rfl

def PaidUniform (D : Family k p Ap Bp Cnet) (loss U V : ℝ) : Prop :=
  ∀ (K : Set PhysicalSpace) (hK : IsCompact K), ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, ∀ hR : 2 ≤ R,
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
      ∀ d : CoarseShapeIndex L hL,
        let J := fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX
        let sel := fun (T : ℝ) (F : CoefficientSpace k) (j : ↥J) =>
          CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam F T ⟨d,j.val⟩
        let vol := fun j : ↥J => |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|
        ∀ T : ℝ, 1 ≤ T → ∀ sub : CoefficientSpace k → ↥J → Prop,
          (∀ F ∈ coefficientAnnulus k R, ∀ j, sub F j → sel T F j) →
          Estimate vol sub (coefficientAnnulus k R) p
            (B*T^U*(sourceLogScale 2 R)^V*(d.val 1)^(-loss))

theorem paid_sum {κ : Type} [Fintype κ] {P Λ d₁ d₂ cost : ℝ}
    (hp : 1 < p) (h₀ : 0 ≤ C₀) (hP : 2 ≤ P) (hΛ : 0 ≤ Λ)
    (hd : 0 < d₁) (hd1 : d₁ ≤ 1) (hd₂ : 0 < d₂)
    (q : κ → RQBins.Bin (RQBins.scaled d₁ 2)) (vol : κ → ℝ)
    (hv : ∀ j, 0 ≤ vol j) (sel sub : CoefficientSpace k → κ → Prop)
    (hsel : ∀ j, MeasurableSet {F | sel F j})
    (U : Set (CoefficientSpace k)) (hU : MeasurableSet U)
    (hsub : ∀ F ∈ U, ∀ j, sub F j → sel F j)
    (hc : ∀ i ∈ Finset.univ.image q, Estimate vol (fun F j => q j = i ∧ sel F j)
      U p (price C₀ m n p P Λ d₁ d₂ loss))
    (hb : C₀ * P ^ rqA m p * Λ^(p-1) * (1+Real.log P+Real.log d₁⁻¹)^rqB n p ≤ cost) :
    Estimate vol sub U p (cost * d₂^(-loss)) := by
  have hbins := sum_bins hp q vol hv sel hsel hc
  have hcost := rq_cost (loss:=loss) m n hp h₀ hP hΛ hd hd1 hd₂ q
  have hle := hcost.trans (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hd₂.le (-loss)))
  exact estimate_subset hp hv hU hle hsub hbins

#print axioms paid_sum

theorem paid_uniform (hp : 1 < p) (h₀ : 0 ≤ C₀) (D : Family k p Ap Bp Cnet)
    (h : PreparedEstimate D loss C₀ m n) :
    PaidUniform D loss (physicalA m n p) (physicalB n p) := by
  intro K hK
  obtain ⟨C,W,hC,hW,prep⟩ := source_prepared_uniform_data D K hK
  obtain ⟨B,hB,hb⟩ := radius_uniform hp (rqA m p) (rqB n p) h₀ hC hW.le
    (D.hc_len K hK) (D.len_le K hK)
  refine ⟨B,hB,?_⟩
  intro R hR L hL θ lam hlam ρ γ hγ N X hX d J sel vol T hT sub hsub
  obtain ⟨hd,hd1,q,g,A,hf,hpack,hs⟩ := prep R hR d
  have hP : 2 ≤ C*T := hC.trans (le_mul_of_one_le_right (by linarith) hT)
  have hlog := sourceLogScale_pos 2 R le_rfl hR
  have hΛ : 0 ≤ W * (sourceLogScale 2 R)^3 := by positivity
  have hv : ∀ j, 0 ≤ vol j := fun _ => abs_nonneg _
  have hsel : ∀ j, MeasurableSet {F | sel T F j} := fun j =>
    measurableSet_coarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 lam hlam T ⟨d,j.val⟩
  have hc := h K hK R hR d q g A hf _ _ T hP hΛ hT hpack (hs T hT)
  have hd₂ := hL.trans_le ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 1).2.1
  exact paid_sum (m:=m) (n:=n) (loss:=loss) hp h₀ hP hΛ (hL.trans_le hd) hd1 hd₂ q
    vol hv (sel T) sub hsel _ (measurableSet_coefficientAnnulus k R) hsub hc (hb hT hR hd hd1)

#print axioms estimate_subset
#print axioms paid_uniform
end PaperII.LowDegrees


/-! II5172 and II5179. Pull the finite subtype estimate back to the
original oblique family and specialize at the prescribed low cutoff. -/
noncomputable section
open PaperI PaperI.Incidence PaperI.MainAssemblyDecember MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LowDegrees
variable {k : ℕ} {p Ap Bp Cnet loss C₀ : ℝ} {m n : ℕ}

theorem physical_of_uniform (D : Family k p Ap Bp Cnet)
    (h : PaidUniform D loss Ap Bp) :
    physicalIncidence D loss := by
  intro K hK
  obtain ⟨B,hB,hb⟩ := h K hK
  refine ⟨B,hB,?_⟩
  intro R hR hL ρ hlam hρ d b hnb
  let L := D.c_len K hK / R
  let θ := D.θ K hK
  let γ := 1 * θ * ρ
  have hγ : 0 < γ := mul_pos (mul_pos one_pos (D.hθ K hK)) hρ
  let N := D.N K hK R hR
  let X := D.X K hK
  let hX := D.hX K hK
  let J := fineAffineCatalogue L 1 θ d.val hL (N d) γ hγ X hX
  let w : ↥J → ℝ := fun j => b ⟨d,j.val⟩
  let T := R^D.δ
  have hT : 1 ≤ T := Real.one_le_rpow (by linarith) D.hδ.le
  let s := fun (F : CoefficientSpace k) (j : ↥J) =>
    CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 (sourceRegularization 2 2 R)
      hlam F T ⟨d,j.val⟩
  let v : ↥J → ℝ := fun j => |(coarseIndexFrame L θ hL ⟨d,j.val⟩).val.det|
  have hs := hb R hR d T hT s (fun _ _ _ hj => hj) w (fun j => hnb ⟨d,j.val⟩)
  have he (F : CoefficientSpace k) :
      coarseSelectedWeightedSum L θ hL N γ hγ X hX ρ 1
        (sourceRegularization 2 2 R) hlam b F T d =
        ∑ j, if s F j then w j * v j else 0 := by
    exact (J.sum_coe_sort (fun j =>
      if CoarseLowLinearSelected L θ hL N γ hγ X hX ρ 1 (sourceRegularization 2 2 R)
        hlam F T ⟨d,j⟩ then b ⟨d,j⟩ * |(coarseIndexFrame L θ hL ⟨d,j⟩).val.det| else 0)).symm
  have hm : coarseIncidenceMass L θ hL N γ hγ X hX k p b d =
      ∑ j, w j^p * v j^(p-(chi k:ℝ)) := by
    exact (J.sum_coe_sort (fun j =>
      b ⟨d,j⟩ ^ p * |(coarseIndexFrame L θ hL ⟨d,j⟩).val.det| ^ (p-(chi k:ℝ)))).symm
  change (∫⁻ F in coefficientAnnulus k R, (ENNReal.ofReal
    (coarseSelectedWeightedSum L θ hL N γ hγ X hX ρ 1 (sourceRegularization 2 2 R)
      hlam b F T d)) ^ p ∂coefficientMeasure k) ≤
    ENNReal.ofReal (B * T^Ap * (sourceLogScale 2 R)^Bp * (d.val 1)^(-loss) *
      coarseIncidenceMass L θ hL N γ hγ X hX k p b d)
  rw [hm]
  simp_rw [he]
  exact hs

theorem physical_transfer (hp : 1 < p) (h₀ : 0 ≤ C₀)
    (D : Family k p (physicalA m n p) (physicalB n p) Cnet)
    (h : PreparedEstimate D loss C₀ m n) :
    physicalIncidence D loss :=
  physical_of_uniform D (paid_uniform hp h₀ D h)

#print axioms physical_of_uniform
#print axioms physical_transfer
end PaperII.LowDegrees
