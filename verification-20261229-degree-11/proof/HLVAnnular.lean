import HLVFamily
import HLVShape
import DDyadic

/-! Paper I 540–554 at degree 11. Both sums are on the same radii,
labels and coefficient annuli. Their upper bounds are uniform over
amplitudes on the chosen support. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LVChart

variable {p U V Z η : ℝ}

def annularSize (D : MainAssemblyDecember.Family 11 p U V Z)
    (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R)
    (e : Rule D K hK R hR) (f : PhysicalSpace → ℂ) (C : ℝ) : ℝ≥0∞ :=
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
      let μ := (coefficientMeasure 11).restrict (coefficientAnnulus 11 R)
      max (eLpNorm (positiveSum L θ hL N γ hγ X hX ρ f C e) (ENNReal.ofReal p) μ)
        (eLpNorm (physicalSum L θ hL N γ hγ X hX ρ lam hlam K f e) (ENNReal.ofReal p) μ)

theorem annular_shape_bound
    {T : Parameters 11} {m r a b v l E s : ℕ} {τ β : ℝ}
    (D : MainAssemblyDecember.Family 11 p U V Z)
    (hp : 1004 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 1139) (hnet : 0 ≤ Z)
    (K : Set PhysicalSpace) (hK : IsCompact K)
    {C W B : ℝ} (hB : 0 ≤ B) (e : ∀ R hR, Rule D K hK R hR)
    (he : ∀ R hR, PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR))
    (A c : ℝ) (hA : 0 ≤ A) (hc : 1 ≤ c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : PhysicalSpace → ℂ), SmoothCompactAmplitude f →
      tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ A) →
      ∀ R : ℝ, ∀ hR : 2 ≤ R, ∀ z : Rule D K hK R hR,
        (∀ d Y j, z d Y j → e R hR d Y j) →
        annularSize D K hK R hR z f c ≤ ENNReal.ofReal
          (M*R^(D.δ*U/p-(1-D.δ)*(p-(chi 11:ℝ)-3)/(2*(11:ℝ)*p))*(sourceLogScale 2 R)^(V/p)) := by
  obtain ⟨M,hM,hcost⟩ := shape_budget D hp hη hq hnet K hK A B c hA hB hc
  refine ⟨M,hM,?_⟩
  intro f hf hfK hA' R hR z hz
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
  let cost := fun d : CoarseShapeIndex L hL =>
    B*(R^D.δ)^U*(sourceLogScale 2 R)^V*(d.val 1)^(-middleLoss 11 ((1+η)*(p-1)))
  have hcost₀ (d) : 0 ≤ cost d := by
    have hR₀ : 0 < R := by linarith
    have hlog := sourceLogScale_pos 2 R le_rfl hR
    have hd := ((coarseDyadicShapes_admissible L hL d.val d.property).2.2 1).1
    unfold cost
    positivity
  have hw := (D.cover K hK f hf hfK R hR).2.1
  obtain ⟨hpos,hosc⟩ := physical_sum L θ hL N γ hγ X hX ρ lam hlam K f R (R^D.δ) c p
    (by linarith) hc hf (fun F hF => hw F hF.2) cost hcost₀ z
    (fun d Y j hj => (he R hR d).2.1 Y j (hz d Y j hj))
    (fun d => (he R hR d).2.2 (z d) (fun Y _ => hz d Y))
  exact (max_le hpos hosc).trans (ENNReal.ofReal_le_ofReal (hcost f hf hfK hA' R hR))

#print axioms annularSize
#print axioms annular_shape_bound
end PaperII.LVChart
end

/-! II1592–1632. Use a common power of R for the original family.
Convergence is stated in the extended nonnegative reals, including the
finiteness of each term. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LVChart

export PaperII.DChart (radius_ge_two dyadic_finite)

variable {p U V Z η : ℝ}

def Summed (D : MainAssemblyDecember.Family 11 p U V Z)
    (K : Set PhysicalSpace) (hK : IsCompact K)
    (e : ∀ R hR, Rule D K hK R hR) (σ : ℝ) : Prop :=
  ∀ A c : ℝ, 0 ≤ A → 1 ≤ c → ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f : PhysicalSpace → ℂ), SmoothCompactAmplitude f →
      tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ A) →
      ∀ z : ∀ R hR, Rule D K hK R hR,
        (∀ R hR d Y j, z R hR d Y j → e R hR d Y j) →
        (∀ R hR, annularSize D K hK R hR (z R hR) f c ≤ ENNReal.ofReal (M*R^(-σ))) ∧
        (∑' n : ℕ, annularSize D K hK _ (radius_ge_two n)
          (z _ (radius_ge_two n)) f c) < ⊤

theorem sum_of_allocation
    {T : Parameters 11} {m r a b v l E s : ℕ} {τ β : ℝ}
    (D : MainAssemblyDecember.Family 11 p U V Z)
    (hp : 1004 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 1139) (hnet : 0 ≤ Z) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (K : Set PhysicalSpace) (hK : IsCompact K)
      {C W B : ℝ}, 0 ≤ B → ∀ e : ∀ R hR, Rule D K hK R hR,
      (∀ R hR, PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR)) →
      Summed D K hK e σ := by
  obtain ⟨σ,hσ,H,hH,hR,hs⟩ := family_decay D hp
  refine ⟨σ,hσ,?_⟩
  intro K hK C W B hB e he A c hA hc
  obtain ⟨M,hM,h⟩ := annular_shape_bound D hp hη hq hnet K hK hB e he A c hA hc
  refine ⟨M*H,mul_nonneg hM hH.le,?_⟩
  intro f hf hK' ha z hz
  have bound (R : ℝ) (hR' : 2 ≤ R) :
      annularSize D K hK R hR' (z R hR') f c ≤ ENNReal.ofReal (M*H*R^(-σ)) := by
    refine (h f hf hK' ha R hR' _ (hz R hR')).trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hR R hR') hM
  exact ⟨bound,dyadic_finite (mul_nonneg hM hH.le) hs
    (fun R hR' => annularSize D K hK R hR' (z R hR') f c) bound⟩

#print axioms sum_of_allocation
end PaperII.LVChart
end

/-! II1592–1632. Borel label events make both physical sums measurable.
Together with the annular bound this gives genuine membership in Lᵖ. -/
noncomputable section
open PaperI MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LVChart

variable {p U V Z : ℝ}

theorem physical_measurable (D : MainAssemblyDecember.Family 11 p U V Z)
    (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R)
    (e : Rule D K hK R hR) (f : PhysicalSpace → ℂ) (c : ℝ)
    (hf : SmoothCompactAmplitude f) (hK' : tsupport f ⊆ K)
    (he : ∀ d j, MeasurableSet {Y | e d Y j}) :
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
      let μ := (coefficientMeasure 11).restrict (coefficientAnnulus 11 R)
      AEStronglyMeasurable (positiveSum L θ hL N γ hγ X hX ρ f c e) μ ∧
      AEStronglyMeasurable (physicalSum L θ hL N γ hγ X hX ρ lam hlam K f e) μ := by
  intro L hL θ lam hlam ρ γ hγ N X hX μ
  have hρ : 0 < ρ := mul_pos (D.hc0 K hK) (Real.sqrt_pos.mpr hlam)
  constructor
  · apply StronglyMeasurable.aestronglyMeasurable
    unfold positiveSum
    refine Finset.stronglyMeasurable_sum _ fun d _ =>
      Finset.stronglyMeasurable_sum _ fun j _ => ?_
    exact StronglyMeasurable.ite (he d j) stronglyMeasurable_const stronglyMeasurable_const
  · apply StronglyMeasurable.aestronglyMeasurable
    unfold physicalSum
    refine Finset.stronglyMeasurable_sum _ fun d _ =>
      Finset.stronglyMeasurable_sum _ fun j _ => ?_
    refine StronglyMeasurable.ite (he d j) ?_ stronglyMeasurable_const
    exact stronglyMeasurable_coarseIndexIntegral 25 26 (by norm_num) (by norm_num)
      L θ hL N γ hγ X hX ρ 1 lam hρ hlam K f hf.1.continuous.measurable
      ((subset_tsupport f).trans hK') ⟨d,j.val⟩

theorem physical_memLp (D : MainAssemblyDecember.Family 11 p U V Z)
    (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R)
    (e : Rule D K hK R hR) (f : PhysicalSpace → ℂ) (c : ℝ)
    (hf : SmoothCompactAmplitude f) (hK' : tsupport f ⊆ K)
    (he : ∀ d j, MeasurableSet {Y | e d Y j})
    (hfin : annularSize D K hK R hR e f c < ⊤) :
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
      let μ := (coefficientMeasure 11).restrict (coefficientAnnulus 11 R)
      MemLp (positiveSum L θ hL N γ hγ X hX ρ f c e) (ENNReal.ofReal p) μ ∧
      MemLp (physicalSum L θ hL N γ hγ X hX ρ lam hlam K f e) (ENNReal.ofReal p) μ := by
  obtain ⟨hpos,hosc⟩ := physical_measurable D K hK R hR e f c hf hK' he
  unfold annularSize at hfin
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hfin
  exact ⟨⟨hpos,h₁⟩,⟨hosc,h₂⟩⟩

#print axioms physical_measurable
#print axioms physical_memLp
end PaperII.LVChart
end

/-! II1592–1632. Uniform convergence for the actual assigned regular
selection and its subcollections. The incidence and summation conclusions
are on the same family of rules, fixed before any amplitude or weights. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.CurveSection
open scoped Classical ENNReal
namespace PaperII.LVChart

theorem degree11_interval {p : ℝ} (hp : 1004 < p) (hp' : p < 1005) :
    0 < (1140-p)/(p-1) ∧ ∀ η : ℝ, 0 < η → η < (1140-p)/(p-1) →
      (1+η)*(p-1) < 1139 := by
  have h : 0 < p-1 := by linarith
  refine ⟨div_pos (by linarith) h,?_⟩
  intro η _ hη
  have hm := (lt_div_iff₀ h).mp hη
  linarith

theorem degree11_reduction :
    ∃ Cnet : ℝ, 0 < Cnet ∧
    ∀ p η : ℝ, (chi 11 : ℝ)+3 < p →
    ∀ Ap Bp : ℝ, ∃ D : MainAssemblyDecember.Family 11 p Ap Bp Cnet,
      physicalIncidence D (middleLoss 11 ((1+η)*(p-1))) → SmoothUniformBound 11 p := by
  obtain ⟨Cnet,hCnet,h⟩ := source_smoothUniformBound_incidence_reduction
  refine ⟨Cnet,hCnet,?_⟩
  intro p η hp Ap Bp
  obtain ⟨hp1,hγ,hu,hv,hw⟩ := degree11_powers p η hp
  obtain ⟨δ,σ,m,hm,hδ,hδ',hσ,low,high,hfam⟩ :=
    h 11 (by decide) p Ap Bp _ hp1 hγ hu hv hw
  obtain ⟨X,hX,enlarge,Kstar,CU,hKstar,hCU,c_len,θ,c0,hc_len,hθ,hc0,len_le,mesh,N,cover,hbound⟩ :=
    hfam 2 2 le_rfl le_rfl
  refine ⟨⟨δ,σ,m,hm,hδ,hδ',hσ,low,high,X,hX,enlarge,Kstar,CU,hKstar,hCU,
    c_len,θ,c0,hc_len,hθ,hc0,len_le,mesh,N,cover⟩, ?_⟩
  exact fun hinc => (hbound hinc).1

#print axioms degree11_reduction

theorem regular_physical_sum (m r a b v : ℕ) (τ β : ℝ)
    (tail : AnchorEstimate m r a b v τ β)
    (p η : ℝ) (hp : 1004 < p) (hη : 0 < η) (hq : (1+η)*(p-1) < 1139) :
    ∃ T : Parameters 11, ∃ l E s : ℕ, ∃ U V : ℝ,
      (∃ Z : ℝ, 0 < Z ∧ ∃ D : MainAssemblyDecember.Family 11 p U V Z,
        physicalIncidence D (middleLoss 11 ((1+η)*(p-1))) → SmoothUniformBound 11 p) ∧
      ∀ {Z : ℝ} (D : MainAssemblyDecember.Family 11 p U V Z), 0 ≤ Z →
        ∃ σ : ℝ, 0 < σ ∧ ∀ (K : Set PhysicalSpace) (hK : IsCompact K),
        ∃ C W B : ℝ, 2 ≤ C ∧ 0 < W ∧ 0 ≤ B ∧
        ∃ e : ∀ R hR, Rule D K hK R hR,
          (∀ R hR, PhysicalAllocation T m r a b v l E s τ β η D K hK C W B R hR (e R hR)) ∧
          Summed D K hK e σ := by
  have hp' : (chi 11 : ℝ)+3 < p := by norm_num [show chi 11 = 1001 by decide]; exact hp
  have hq' : (1+η)*(p-1) < 1139 := hq
  obtain ⟨T,l,E,s,U,V,h⟩ :=
    physical_allocation m r a b v τ β tail p η hp' hη hq'
  obtain ⟨Z₀,hZ₀,hsrc⟩ := degree11_reduction
  refine ⟨T,l,E,s,U,V,⟨Z₀,hZ₀,hsrc p η hp' U V⟩,?_⟩
  intro Z D hZ
  obtain ⟨σ,hσ,hd⟩ := sum_of_allocation (T:=T) (m:=m) (r:=r) (a:=a) (b:=b) (v:=v)
    (l:=l) (E:=E) (s:=s) (τ:=τ) (β:=β) D hp hη hq hZ
  refine ⟨σ,hσ,?_⟩
  intro K hK
  obtain ⟨C,W,B,hC,hW,hB,halloc⟩ := h D K hK
  choose e he using halloc
  exact ⟨C,W,B,hC,hW,hB,e,he,hd K hK hB e he⟩

#print axioms degree11_interval
#print axioms regular_physical_sum
end PaperII.LVChart
end

/-! For measurable subcollections the two norm estimates are Lᵖ
estimates of measurable functions. The maximum is summable over the
dyadic radii with one constant for the whole bounded amplitude class. -/
noncomputable section
open PaperI PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.LVChart

variable {p U V Z σ : ℝ}

def InLp (D : MainAssemblyDecember.Family 11 p U V Z)
    (K : Set PhysicalSpace) (hK : IsCompact K) (R : ℝ) (hR : 2 ≤ R)
    (e : Rule D K hK R hR) (f : PhysicalSpace → ℂ) (c : ℝ) : Prop :=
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
      let μ := (coefficientMeasure 11).restrict (coefficientAnnulus 11 R)
      MemLp (positiveSum L θ hL N γ hγ X hX ρ f c e) (ENNReal.ofReal p) μ ∧
      MemLp (physicalSum L θ hL N γ hγ X hX ρ lam hlam K f e) (ENNReal.ofReal p) μ

theorem Summed.memLp {D : MainAssemblyDecember.Family 11 p U V Z}
    {K : Set PhysicalSpace} {hK : IsCompact K}
    {e : ∀ R hR, Rule D K hK R hR}
    (h : Summed D K hK e σ)
    (z : ∀ R hR, Rule D K hK R hR)
    (hz : ∀ R hR d Y j, z R hR d Y j → e R hR d Y j)
    (hm : ∀ R hR d j, MeasurableSet {Y | z R hR d Y j})
    (f : PhysicalSpace → ℂ) (hf : SmoothCompactAmplitude f) (hK' : tsupport f ⊆ K)
    (c : ℝ) (hc : 1 ≤ c) :
    (∀ R hR, InLp D K hK R hR (z R hR) f c) ∧
    (∑' n : ℕ, annularSize D K hK _ (radius_ge_two n) (z _ (radius_ge_two n)) f c) < ⊤ := by
  obtain ⟨A,hA⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  obtain ⟨M,_,hb⟩ := h A c ((norm_nonneg _).trans (hA 0)) hc
  obtain ⟨hu,hs⟩ := hb f hf hK' hA z hz
  refine ⟨?_,hs⟩
  intro R hR
  exact physical_memLp D K hK R hR (z R hR) f c hf hK' (hm R hR)
    (lt_of_le_of_lt (hu R hR) ENNReal.ofReal_lt_top)

#print axioms Summed.memLp
end PaperII.LVChart
end
