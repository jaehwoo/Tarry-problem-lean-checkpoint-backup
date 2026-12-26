import MeshPrice
import MeshBins

/-! II639. Count the actual active poses at the common lower radius.
There is no need to multiply by the number of radius bins in this count. -/
noncomputable section
open PaperI PaperII.Adaptive PaperII.AdaptiveTail PaperII.DifferentialWeight
open PaperII.Regular PaperII.CubicLocalComparison MeasureTheory
open scoped Classical
namespace PaperII.CubicSum
variable {θ l u : ℝ} {X : Set PhysicalSpace}


def localized (g : Grid θ l u X) (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ)
    (L : ℝ) (hL : 0 < L) (K b R : ℝ) (above : Bool) (i : g.Key) :=
  coefficientAnnulus 3 R ∩ hit g U a L hL K b above i

abbrev coarseKeys (g : Grid θ l u X) (d : Fin 3 → ℝ) :=
  g.family.filter fun i => i.2.1.val = d

theorem active_poses (R₀ D : ℝ) (hr : 1 ≤ R₀) (hd : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {θ l u : ℝ} {X : Set PhysicalSpace} (g : Grid θ l u X)
    (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ) (L : ℝ) (hL : 0 < L)
    (K b R σ : ℝ) (above : Bool) (d : Fin 3 → ℝ),
    (∀ x ∈ X, ‖x‖ ≤ R₀) → 0 < l → l ≤ u → u ≤ 1 → 1 ≤ K → 0 < σ → σ ≤ 1 →
    (∀ i ∈ coarseKeys g d, ∀ P ∈ localized g U a L hL K b R above i,
      regularAt g i P K D σ) →
    ∀ P t, ((active (coarseKeys g d) (fineBin g d)
      (localized g U a L hL K b R above) P t).card : ℝ) ≤ perBin C coreRatio 1 l K σ := by
  obtain ⟨C,hC,count⟩ := PaperII.Chart.regular_window_count R₀ D hr hd
  refine ⟨C,hC,?_⟩
  intro θ l u X g U a L hL K b R σ above d hX hl hu hu' hK hs hs' hj P t
  let E := localized g U a L hL K b R above
  let A := active (coarseKeys g d) (fineBin g d) E P t
  have hm (i : g.Key) (hi : i ∈ A) :
      i ∈ coarseKeys g d ∧ fineBin g d i = t ∧ P ∈ E i := by
    simpa only [A,active,Finset.mem_filter] using hi
  have hη : 0 < coreRatio := by norm_num [coreRatio]
  have hk := zero_lt_one.trans_le hK
  rcases A.eq_empty_or_nonempty with hem | ⟨i₀,hi₀⟩
  · change (A.card : ℝ) ≤ _
    rw [hem,Finset.card_empty,Nat.cast_zero,perBin]
    positivity
  let s := labelSides g i₀
  let q := labelPose g
  have hside : ∀ k, s.e k ≤ R₀ := by
    intro k
    have hf := fineShapeMesh_admissible g.L 1 θ i₀.2.1.val i₀.2.2.1.val i₀.2.2.1.property
    exact (hf.2.2 k).2.1.trans hr
  have sides (i : g.Key) (hi : i ∈ A) : s = labelSides g i := by
    have h := fineBin_eq g (Finset.mem_filter.mp (hm i₀ hi₀).1).2
      (Finset.mem_filter.mp (hm i hi).1).2
      ((hm i₀ hi₀).2.1.trans (hm i hi).2.1.symm)
    have he : s.e = (labelSides g i).e := h
    revert he
    generalize s = t₁
    generalize labelSides g i = t₂
    cases t₁
    cases t₂
    simp
  have frame_eq (i : g.Key) (hi : i ∈ A) :
      physical s (q i) = (g.label bump i).B :=
    labelFrame g i s (congrArg Sides.e (sides i hi))
  have hpos := mul_pos hη hl
  have sep (i : g.Key) (hi : i ∈ A) (k : g.Key) (hk' : k ∈ A) (hne : i ≠ k) :
      q k ∉ window s (q i) (coreRatio*l) := by
    intro hw
    have ht : (q k).1 ∈ frameBall (q i).1 (coreRatio*l) (physical s (q i)).val := hw.1
    rw [frame_eq i hi] at ht
    exact core_separation g hl hu (chosen_of_hit g (hm i hi).2.2.2)
      (chosen_of_hit g (hm k hk').2.2.2) hne ht
  have hinj : Set.InjOn q (A : Set g.Key) := by
    intro i hi k hk' he
    refine Classical.byContradiction fun hne => ?_
    exact sep i hi k hk' hne (by rw [he]; exact window_center s _ hpos)
  have hle : coreRatio*l ≤ 1 :=
    (mul_le_of_le_one_right hη.le (hu.trans hu')).trans (by norm_num [coreRatio])
  have h := (count s hside (PaperI.phase P) (q '' (A : Set g.Key)) K σ (coreRatio*l)
      hK hs hs' hpos hle (by
        rintro _ ⟨i,hi,rfl⟩ _ ⟨k,hk',rfl⟩ hne
        exact sep i hi k hk' (fun e => hne (congrArg q e))) (by
        rintro _ ⟨i,hi,rfl⟩
        have hJ := (hm i hi).1
        refine ⟨hX _ (g.label_mem bump i (Finset.mem_filter.mp hJ).1).1,?_⟩
        rw [frame,frame_eq i hi,sides i hi]
        exact hj i hJ P (hm i hi).2.2)).2
  rw [Set.ncard_image_of_injOn hinj, Set.ncard_coe_Finset] at h
  refine h.trans_eq ?_
  rw [perBin, div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms active_poses


def incidenceBound (A C W θ l K σ p : ℝ) :=
  cap (PaperII.DifferentialWeight.factor (weightBound 1 A 2) 513 C coreRatio) (θ^3)⁻¹ 1 l K σ ^ (p-1) * (W*K^3)

theorem moment_on_grid (R₀ D : ℝ) (hr : 1 ≤ R₀) (hd : 1 ≤ D) :
    ∃ C W : ℝ, 0 < C ∧ 0 ≤ W ∧
    ∀ {θ l u : ℝ} {X : Set PhysicalSpace} (g : Grid θ l u X)
    (U : Set PhysicalSpace) (a : PhysicalSpace → ℂ) (L : ℝ) (hL : 0 < L)
    (K b R σ A p : ℝ) (above : Bool) (d : Fin 3 → ℝ),
    (∀ x ∈ X, ‖x‖ ≤ R₀) → 0 < l → l ≤ u → u ≤ 1 → θ ≤ 1 →
    1 ≤ K → 0 < σ → σ ≤ 1 → 0 ≤ A → (∀ x, ‖a x‖ ≤ A) → 1 ≤ p →
    (∀ i ∈ coarseKeys g d, ∀ P ∈ localized g U a L hL K b R above i,
      regularAt g i P K D σ) →
    let M := incidence g U a L hL K b above d
    Integrable (fun P => M P ^ p) (shell R) ∧
      (∫ P, M P ^ p ∂shell R) ≤ incidenceBound A C W θ l K σ p *
        Z (coarseKeys g d) (g.label bump) a 1 := by
  obtain ⟨C,hC,hcount⟩ := active_poses R₀ D hr hd
  obtain ⟨W,hW,hw⟩ := weighted_consequence (2*D)
  refine ⟨C,W,hC,hW,?_⟩
  intro θ l u X g U a L hL K b R σ A p above d hX hl hu hu' ht hK hs hs' hA ha hp hj
  let j := g.label bump
  let J := coarseKeys g d
  let E := localized g U a L hL K b R above
  have hbin : (Fintype.card (Groups g d) : ℝ) ≤ 513 * (θ^3)⁻¹ * ((1:ℝ)^3)⁻¹ := by
    simpa only [one_pow,inv_one,mul_one] using groups_bound g d ht
  have hb (i : g.Key) (_hi : i ∈ J) : Bump 2 (j i) := by
    obtain ⟨h,h',_⟩ := g.label_bounds bump hu' i
    exact ⟨h,h',fun x => ⟨fixedPhysicalBump_nonneg _ _ _ _ x,
      fixedPhysicalBump_le_one _ _ _ _ x⟩,fixedPhysicalBump_tsupport_subset _ _ _ _⟩
  have hm (i : g.Key) (_hi : i ∈ J) : MeasurableSet (E i) :=
    (measurableSet_coefficientAnnulus 3 R).inter (hit_measurable g U a L hL K b hK above i)
  have hθ := g.hθ
  obtain ⟨_,hi,hmom⟩ := hw J (fineBin g d) j a E 1 A 2 513 C coreRatio (θ^3)⁻¹ 1 l K σ R p
    zero_le_one hA ha (by norm_num) hb (by norm_num) hC.le (by norm_num [coreRatio])
    (by positivity) zero_lt_one hl hK hs hp hbin hm (by
      intro i hi P hP
      obtain ⟨f,hf,hl',hq,_⟩ := hj i hi P hP
      exact window_of_realizes hf hl' hq)
    (hcount g U a L hL K b R σ above d hX hl hu hu' hK hs hs' hj)
  intro M
  have he : (fun P => M P ^ p) =ᵐ[shell R]
      (fun P => mass J (fun i => (j i).weight a 1) E P ^ p) := by
    filter_upwards [ae_restrict_mem (μ := coefficientMeasure 3)
      (measurableSet_coefficientAnnulus 3 R)] with P hP
    change (mass J (fun i => (j i).weight a 1) (hit g U a L hL K b above) P)^p = _
    congr 1
    unfold mass
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hh : P ∈ hit g U a L hL K b above i <;> simp [E,localized,hP,hh,j]
  refine ⟨Integrable.congr hi he.symm,?_⟩
  rw [integral_congr_ae he]
  exact hmom

#print axioms moment_on_grid


def scaleK (A : ℕ) (p : ℝ) := ((21+24*A : ℕ) : ℝ)*(p-1)+3
def scaleLog (A : ℕ) (p : ℝ) := ((12+24*A : ℕ) : ℝ)*(p-1)
def coefficient (T C W C₀ b c₁ c : ℝ) (A : ℕ) (p : ℝ) :=
  basePrice (PaperII.DifferentialWeight.factor (weightBound 1 T 2) 513 C coreRatio) C₀ b c₁ c A ^ (p-1) * W

theorem price_nonneg {T C C₀ b c₁ c : ℝ} (A : ℕ)
    (hT : 0 ≤ T) (hC : 0 < C) (hc : 2 ≤ C₀) (hb : 0 < b) (hc₁ : 0 < c₁)
    (h : 0 < c) :
    0 ≤ basePrice (PaperII.DifferentialWeight.factor (weightBound 1 T 2) 513 C coreRatio) C₀ b c₁ c A := by
  have hc' : 0 < C₀ := by linarith
  unfold basePrice PaperII.DifferentialWeight.factor weightBound coreRatio
  positivity

theorem scaled_incidence (T C W CX C₀ R K b c₁ c : ℝ) (A : ℕ) (p : ℝ)
    (hT : 0 ≤ T) (hC : 0 < C) (hW : 0 ≤ W) (hx : 2 ≤ CX) (hc : 2 ≤ C₀)
    (hr : 2 ≤ R) (hk : 1 ≤ K) (hb : 0 < b) (hc₁ : 0 < c₁) (h : 0 < c)
    (hp : 1 ≤ p) :
    let L := cubicRegularization CX C₀ R K
    incidenceBound T C W (precision c₁ L K) (bottom b L) K (jetFloor c A L K) p ≤
      coefficient T C W C₀ b c₁ c A p * K^(scaleK A p) * Real.log (CX*R)^(scaleLog A p) := by
  intro L
  have hy : 0 < Real.log (CX*R) := zero_lt_one.trans_le (log_lower hx hr)
  have hk' := zero_lt_one.trans_le hk
  have hl : 0 < L := cubicRegularization_pos CX C₀ R K hx hc hr hk
  have hu : L ≤ 1 := by
    have h₀ : 1 ≤ C₀ := by linarith
    exact (div_le_one (mul_pos (zero_lt_one.trans_le h₀) (pow_pos hy 2))).mpr
      ((inv_le_one_of_one_le₀ hk).trans (one_le_mul_of_one_le_of_one_le h₀
        (one_le_pow₀ (log_lower hx hr))))
  let F := PaperII.DifferentialWeight.factor (weightBound 1 T 2) 513 C coreRatio
  have hf : 0 ≤ F := by unfold F PaperII.DifferentialWeight.factor weightBound coreRatio; positivity
  have hb' := price_nonneg A hT hC hc hb hc₁ h
  have hθ : 0 < precision c₁ L K := by unfold precision; positivity
  have hρ : 0 < bottom b L := by unfold bottom; positivity
  have hs := (jetFloor_bounds A h hl hk).1
  have he : 0 ≤ cap F ((precision c₁ L K)^3)⁻¹ 1 (bottom b L) K (jetFloor c A L K) := by
    unfold cap
    positivity
  refine (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow he (price CX C₀ R K b c₁ c F A h hk hb hc₁ hf hl hu)
      (sub_nonneg.mpr hp)) (mul_nonneg hW (pow_nonneg hk'.le 3))).trans_eq ?_
  unfold coefficient scaleK scaleLog F
  rw [Real.mul_rpow (mul_nonneg hb' (by positivity)) (by positivity),
    Real.mul_rpow hb' (by positivity), Real.rpow_add hk', Real.rpow_mul hk'.le,
    Real.rpow_mul hy.le, Real.rpow_natCast, Real.rpow_natCast,
    show (3:ℝ) = ((3:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

theorem amplitude_cap (a : Amplitude) : ∃ T : ℝ, 0 ≤ T ∧ ∀ x, ‖a.val x‖ ≤ T := by
  obtain ⟨T,hT⟩ := (show IsCompact (tsupport a.val) from a.property.2).exists_bound_of_continuousOn
    a.property.1.continuous.continuousOn
  refine ⟨max 0 T,le_max_left _ _,fun x => ?_⟩
  by_cases hx : x ∈ tsupport a.val
  · exact (hT x hx).trans (le_max_right _ _)
  · rw [image_eq_zero_of_nmem_tsupport hx, norm_zero]
    exact le_max_left _ _

#print axioms price_nonneg
#print axioms scaled_incidence
#print axioms amplitude_cap
