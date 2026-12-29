import CurveNet
import PaperILean.RegularSampleLevels

/-! II1592–1632. Compare complete samples at fixed relative d levels. Each
of the two descriptions of a right frame change is accepted. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.OriginalSamplingComparisons
namespace PaperII.LVChart

def RightMove (R : ℝ) (h p : Gp) : Prop :=
  (∃ u, h = originalUpperAffineComp p u ∧ ‖u‖ ≤ R) ∨
  (∃ u, p = originalUpperAffineComp h u ∧ ‖u‖ ≤ R)

private theorem comp_zero (h : Gp) : originalUpperAffineComp h 0 = h := by
  funext i
  fin_cases i <;> simp [originalUpperAffineComp]

private theorem change {h p : Gp} {R : ℝ} (hR : 1 ≤ R) (hr : RightMove R h p) :
    ∃ u, h = originalUpperAffineComp p u ∧ ‖u‖ ≤ R*(1+R)^2 ∧
      ‖originalUpperAffineInv u‖ ≤ R*(1+R)^2 := by
  have h0 : 0 ≤ R := zero_le_one.trans hR
  have hle : R ≤ R*(1+R)^2 :=
    le_mul_of_one_le_right h0 (one_le_pow₀ (by linarith))
  rcases hr with ⟨u,he,hu⟩ | ⟨u,he,hu⟩
  · exact ⟨u,he,hu.trans hle,originalUpperAffineInv_norm_bound u R h0 hu⟩
  · refine ⟨originalUpperAffineInv u,?_,originalUpperAffineInv_norm_bound u R h0 hu,?_⟩
    · rw [he,originalUpperAffineComp_assoc,(originalUpperAffineComp_inv u).2,comp_zero]
    · have hi : originalUpperAffineInv (originalUpperAffineInv u) = u := by
        calc
          _ = originalUpperAffineComp (originalUpperAffineInv (originalUpperAffineInv u))
              (originalUpperAffineComp (originalUpperAffineInv u) u) := by
                rw [(originalUpperAffineComp_inv u).1,comp_zero]
          _ = u := by rw [← originalUpperAffineComp_assoc,
            (originalUpperAffineComp_inv (originalUpperAffineInv u)).1,zero_comp]
      rw [hi]
      exact hu.trans hle

theorem close_from_moves {r : ℕ} {h p : Tuple r} {R : ℝ}
    (hR : 1 ≤ R) (hmove : ∀ i, RightMove R (h i) (p i)) :
    RightClose (R*(1+R)^2) h p := by
  choose u he hu hi using fun i => change hR (hmove i)
  exact ⟨u,he,hu,hi⟩

private theorem gram_power (C : ℝ) (hC : 1 ≤ C) (a : ℕ) :
    ∃ n : ℕ, ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
      (C * (3 * (1 + P^a*(1 + P^a)^2)) ^ (2*11))^2 ≤ P^β := by
  obtain ⟨b,hb⟩ := pow_unbounded_of_one_lt ((C*15^22)^2) (by norm_num : (1:ℝ) < 2)
  refine ⟨b+a*132,?_⟩
  intro P β hP hβ
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hc : 0 < C := by linarith
  have hu : 1 ≤ P^a := one_le_pow₀ hP1
  have hv : 1 ≤ (P^a)^3 := one_le_pow₀ hu
  have h1 : 1+P^a ≤ 2*P^a := by linarith
  have h2 : P^a*(1 + P^a)^2 ≤ P^a*(2*P^a)^2 := by gcongr
  have h3 : 3 * (1 + P^a*(1 + P^a)^2) ≤ 15*(P^a)^3 := by linarith
  calc
    _ ≤ (C * (15*(P^a)^3)^22)^2 := by norm_num; gcongr
    _ = (C*15^22)^2 * (P^a)^132 := by ring
    _ ≤ P^b * (P^a)^132 :=
      mul_le_mul_of_nonneg_right (hb.le.trans (pow_le_pow_left₀ (by norm_num) hP b)) (by positivity)
    _ ≤ P^β := by
      rw [← pow_mul,← pow_add,← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hP1 hβ

theorem moved_gram (a : ℕ) :
    ∃ n : ℕ, ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ {r : ℕ} (h p : Tuple r), (∀ i, RightMove (P^a) (h i) (p i)) →
    ∀ F : CoefficientSpace 11,
      P ^ (-β) * coordinateL2Norm (completeSampleMap 11 (r+1) p F)^2 ≤
        coordinateL2Norm (completeSampleMap 11 (r+1) h F)^2 ∧
      coordinateL2Norm (completeSampleMap 11 (r+1) h F)^2 ≤
        P^β * coordinateL2Norm (completeSampleMap 11 (r+1) p F)^2 := by
  obtain ⟨C,hC,hbound⟩ := completeSampleMap_rightClose_bound 11
  obtain ⟨n,hn⟩ := gram_power C hC a
  refine ⟨n,?_⟩
  intro P β hP hβ r h p hm F
  have h0 : 0 < P := by linarith
  have hc := close_from_moves (one_le_pow₀ (by linarith : 1 ≤ P)) hm
  obtain ⟨h₁,h₂⟩ := hbound (r+1) _ (by positivity) h p hc F
  have hd := hn P β hP hβ
  constructor
  · rw [Real.rpow_neg h0.le,inv_mul_le_iff₀ (Real.rpow_pos_of_pos h0 β)]
    refine (pow_le_pow_left₀ (coordinateL2Norm_nonneg _) h₂ 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  · refine (pow_le_pow_left₀ (coordinateL2Norm_nonneg _) h₁ 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)

theorem relative_d (j x u : Gp) (hu : u 3 = 0) :
    originalUpperRelativeFrame j (originalUpperAffineComp x u) 3 = x 3 - j 3 := by
  have h := congrFun (relative_comp j (originalUpperAffineComp x u)) 3
  change j 3 + originalUpperRelativeFrame j (originalUpperAffineComp x u) 3 = x 3 + u 3 at h
  linarith

theorem section_levels (m : ℕ) (j : Gp) (x u : ℝ → Gp)
    {H speed err spacing σ : ℝ} (hs : σ*σ = 1)
    (hH : 0 < H) (hspeed : 0 < speed) (herr : 0 ≤ err) (hspacing : err < spacing)
    (hroom : (m:ℝ)*spacing + err ≤ speed*H)
    (hu : ∀ t ∈ Set.Icc 0 H, u t 3 = 0)
    (hq : ContinuousOn (fun t => σ*(x t 3 - j 3)) (Set.Icc 0 H))
    (hstart : |σ*(x 0 3 - j 3)| ≤ err)
    (hslope : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc 0 H → t ∈ Set.Icc 0 H → s ≤ t →
      speed*(t-s) ≤ σ*(x t 3 - j 3) - σ*(x s 3 - j 3)) :
    ∃ t : Fin m → ℝ, StrictMono t ∧ ∀ i, 0 < t i ∧ t i ≤ H ∧
      originalUpperRelativeFrame j (originalUpperAffineComp (x (t i)) (u (t i))) 3 =
        σ*((i.val:ℝ)+1)*spacing := by
  obtain ⟨t,ht,hmon⟩ := RegularSampleLevels.fixed_levels_of_positive_derivative
    m hH hspeed herr hspacing hroom hq hstart hslope
  refine ⟨t,hmon,?_⟩
  intro i
  obtain ⟨hi,hH',he⟩ := ht i
  refine ⟨hi,hH',?_⟩
  rw [relative_d _ _ _ (hu _ ⟨hi.le,hH'⟩)]
  calc
    _ = σ * (σ * (x (t i) 3 - j 3)) := by rw [← mul_assoc,hs,one_mul]
    _ = _ := by rw [he,mul_assoc]

#print axioms close_from_moves
#print axioms moved_gram
#print axioms relative_d
#print axioms section_levels
#print axioms gram_power
#print axioms change
#print axioms comp_zero
end PaperII.LVChart
