import PaperILean.RankEntrySpatialGraph
import PaperILean.RankEntryComplexNormalLipschitz
import PaperILean.RankEntryActualAxis

/-! Uniform real spatial neighborhood of the actual phase and its actual
normal polynomial. The analytic estimates use the pre-existing I897 inputs. -/

namespace PaperI.RankEntryActualGraph

open Set Metric RankEntrySpatialGraph RankEntryRealJetBounds
open RankEntryComplexNormalLipschitz

noncomputable def graphVariation {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (u : ℝ) : ℝ :=
  max 1 ((Fintype.card (MonomialIndex k) : ℝ) * ((k : ℝ)+1)^(n+1) *
    (3*(k : ℝ))*(|u|+1)^(3*k)*coefficientEuclideanNorm F)

private theorem variation_pos {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (u : ℝ) :
    0 < graphVariation F n u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private theorem equation_center {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (u s : ℝ) :
    equation F n u s (0,0) = (originalNormalPhase F n (RankEntryActualAxis.axis u) : ℂ) := by
  rw [equation, ← originalComplexNormal_real]
  congr 1
  ext i
  fin_cases i <;> simp [spatialPoint, RankEntryActualAxis.axis]

private theorem spatial_equation_le {k : ℕ} (F : CoefficientSpace k) (n j : ℕ)
    (hj : j ≤ n+1) (u s E : ℝ) (hE : 0 ≤ E) (hE1 : E ≤ 1) {p : ℂ × ℂ} {w : ℂ}
    (hw : ‖w‖ ≤ E) (hp : ‖(s : ℂ)*p.1‖ ≤ E) (hq : ‖(s : ℂ)*p.2‖ ≤ E) :
    ‖equation F j u s (p,w)-equation F j u s (0,0)‖ ≤ graphVariation F n u * E := by
  let R := |u|+1
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg u]
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans hR
  have he : ∀ i : Fin 3, ‖spatialPoint u s (p,w) i‖ ≤ R := by
    intro i
    fin_cases i
    · change ‖w+(u : ℂ)‖ ≤ |u|+1
      rw [add_comm]
      exact (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
    · exact hp.trans (hE1.trans hR)
    · exact hq.trans (hE1.trans hR)
  have hc : ∀ i : Fin 3, ‖spatialPoint u s (0,0) i‖ ≤ R := by
    intro i
    fin_cases i <;> simp [spatialPoint,R,hR0]
  have hd : ∀ i : Fin 3, ‖spatialPoint u s (p,w) i-spatialPoint u s (0,0) i‖ ≤ E := by
    intro i
    fin_cases i
    · simpa [spatialPoint] using hw
    · simpa [spatialPoint] using hp
    · simpa [spatialPoint] using hq
  refine (complex_normal_polynomial_lipschitz F j hR hE _ _ he hc hd).trans ?_
  apply mul_le_mul_of_nonneg_right ?_ hE
  apply le_trans ?_ (le_max_right _ _)
  have hj' : ((k : ℝ)+1)^j ≤ ((k : ℝ)+1)^(n+1) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hj
  have hF := coefficientEuclideanNorm_nonneg F
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj' (by positivity)) (by positivity)) (by positivity)) hF

private theorem embedding_norm_le {s : ℝ} (hs : 0 < s) : ‖spatialEmbedding s‖ ≤ s⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le)
  intro x
  simp [spatialEmbedding,norm_smul,originalNullRealEmbedding_norm,abs_of_pos hs]

private theorem embedding_apply {s : ℝ} (hs : 0 < s) (x : ℝ × ℝ) :
    (s : ℂ)*(spatialEmbedding s x).1 = (x.1 : ℂ) ∧
      (s : ℂ)*(spatialEmbedding s x).2 = (x.2 : ℂ) := by
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  constructor <;> simp [spatialEmbedding, originalNullRealEmbedding, smul_eq_mul, ← Complex.ofReal_mul,
    mul_assoc, hsc, hs.ne']

theorem actual_real_spatial_graph
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (u : ℝ)
    (hz : originalNormalPhase F n (RankEntryActualAxis.axis u)=0)
    (hp : originalNormalPhase F (n+1) (RankEntryActualAxis.axis u) ≠ 0) :
    let κ := |originalNormalPhase F (n+1) (RankEntryActualAxis.axis u)|
    let B := graphVariation F n u
    let r := min 1 (κ/(4*B))
    let s := min (r/2) (κ*r/(8*B))
    0 < s ∧ 0 < r ∧ s ≤ 1 ∧ r ≤ 1 ∧ ∃ c : (ℝ × ℝ) → ℝ,
      c 0 = 0 ∧ ContDiffOn ℝ ⊤ c (ball 0 s) ∧
      (∀ x ∈ ball (0 : ℝ × ℝ) s,
        |c x| < r ∧ originalNormalPhase F n ![u+c x,x.1,x.2]=0 ∧
          κ/2 ≤ |originalNormalPhase F (n+1) ![u+c x,x.1,x.2]|) ∧
      ∀ N : ℕ, ∀ j ≤ N, ∀ x ∈ ball (0 : ℝ × ℝ) s,
        ‖iteratedFDeriv ℝ j c x‖ ≤ cauchyConstant hCauchy N*r*(s⁻¹)^j := by
  dsimp only
  let κ := |originalNormalPhase F (n+1) (RankEntryActualAxis.axis u)|
  let B := graphVariation F n u
  let r := min 1 (κ/(4*B))
  let s := min (r/2) (κ*r/(8*B))
  change 0 < s ∧ 0 < r ∧ s ≤ 1 ∧ r ≤ 1 ∧ _
  have hκ : 0 < κ := abs_pos.mpr hp
  have hB : 0 < B := variation_pos F n u
  have hr : 0 < r := lt_min (by norm_num) (div_pos hκ (by positivity))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsR : 2*s ≤ r := by linarith [min_le_left (r/2) (κ*r/(8*B))]
  have hκr : B*r ≤ κ/4 := by
    have hrκ : r ≤ κ/(4*B) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0 < 4*B)).mp hrκ
    nlinarith
  have hκs : B*(2*s) ≤ κ*r/4 := by
    have hsκ : s ≤ κ*r/(8*B) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : 0 < 8*B)).mp hsκ
    nlinarith
  have hnorm (p : ℂ × ℂ) (hpp : p ∈ ball (0 : ℂ × ℂ) 2) :
      ‖(s : ℂ)*p.1‖ ≤ 2*s ∧ ‖(s : ℂ)*p.2‖ ≤ 2*s := by
    have hp' : ‖p‖ ≤ 2 := (by simpa [mem_ball,dist_zero_right] using hpp : ‖p‖ < 2).le
    have hp1 := (norm_fst_le p).trans hp'
    have hp2 := (norm_snd_le p).trans hp'
    constructor <;> rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] <;> nlinarith
  have ha : ‖equation F (n+1) u s (0,0)‖ = κ := by
    rw [equation_center, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨b,hba,hb0,hb,hjet⟩ := implicit_spatial_complex_graph hIFT hCauchy F n u s r hr
    (by rw [equation_center,hz]; norm_num) (by rw [equation_center]; exact_mod_cast hp) (by
      intro p hpp w hww
      rw [ha]
      obtain ⟨hp1,hp2⟩ := hnorm p hpp
      exact (spatial_equation_le F n (n+1) le_rfl u s r hr.le hr1
        (by simpa [mem_closedBall,dist_zero_right] using hww) (hp1.trans hsR) (hp2.trans hsR)).trans
        (hκr.trans (by linarith))) (by
      intro p hpp
      rw [ha]
      obtain ⟨hp1,hp2⟩ := hnorm p hpp
      have h := spatial_equation_le F n n (by omega) u s (2*s) (by positivity) (hsR.trans hr1)
        (w := (0:ℂ)) (by rw [norm_zero]; positivity) hp1 hp2
      rw [equation_center,hz,Complex.ofReal_zero,sub_zero] at h
      exact h.trans hκs)
  let c := spatialHeight b s
  have hE (x : ℝ × ℝ) (hx : x ∈ ball (0 : ℝ × ℝ) s) : spatialEmbedding s x ∈ ball 0 1 := by
    rw [mem_ball, dist_zero_right] at hx ⊢
    simp only [spatialEmbedding, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hs, originalNullRealEmbedding_norm]
    rwa [inv_mul_lt_iff₀ hs, mul_one]
  have hE2 (x : ℝ × ℝ) (hx : x ∈ ball (0 : ℝ × ℝ) s) : spatialEmbedding s x ∈ ball 0 2 :=
    Metric.ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) (hE x hx)
  refine ⟨hs,hr,by linarith,hr1,c,?_,?_,?_,?_⟩
  · simp [c,spatialHeight,hb0]
  · have haR : AnalyticOnNhd ℝ b (ball 0 2) := hba.restrictScalars
    have hap : AnalyticOnNhd ℝ (b ∘ spatialEmbedding s) (ball (0 : ℝ × ℝ) s) :=
      haR.comp ((spatialEmbedding s).analyticOnNhd _) (fun x hx => hE2 x hx)
    exact ((Complex.reCLM.analyticOnNhd (s := univ)).comp hap (mapsTo_univ _ _)).contDiffOn
      isOpen_ball.uniqueDiffOn
  · intro x hx
    let p := spatialEmbedding s x
    obtain ⟨hDisc,hRoot,hPiv,hUniq⟩ := hb p (hE2 x hx)
    have he := embedding_apply hs x
    have hConj : spatialPoint u s (p,star (b p)) = fun i => star (spatialPoint u s (p,b p) i) := by
      ext i
      fin_cases i <;> simp [spatialPoint,p,he.1,he.2]
    have hflip : equation F n u s (p,star (b p))=0 := by
      rw [equation,hConj,originalComplexNormal_conj,← equation,hRoot]
      simp
    have hreal := hUniq (star (b p)) (by simpa [mem_closedBall,dist_zero_right] using hDisc.le) hflip
    have hcval : (c x : ℂ) = b p := Complex.conj_eq_iff_re.mp hreal
    have hcoords : spatialPoint u s (p,b p) = fun i => ((![u+c x,x.1,x.2] : PhysicalSpace) i : ℂ) := by
      ext i
      fin_cases i <;> simp [spatialPoint,p,he.1,he.2,hcval,add_comm]
    have h01 : equation F n u s (p,b p) = (originalNormalPhase F n ![u+c x,x.1,x.2] : ℂ) := by
      rw [equation,hcoords,originalComplexNormal_real]
    have h11 : equation F (n+1) u s (p,b p) = (originalNormalPhase F (n+1) ![u+c x,x.1,x.2] : ℂ) := by
      rw [equation,hcoords,originalComplexNormal_real]
    rw [← hcval, Complex.norm_real, Real.norm_eq_abs] at hDisc
    rw [ha,h11,Complex.norm_real,Real.norm_eq_abs] at hPiv
    exact ⟨hDisc, by exact_mod_cast h01.symm.trans hRoot,hPiv⟩
  · intro N
    refine fun j hjN x hx => (hjet N j hjN x (hE x hx)).trans ?_
    have hC : 0 ≤ cauchyConstant hCauchy N := zero_le_one.trans (cauchyConstant_one hCauchy N)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (embedding_norm_le hs) _) (by positivity)

end PaperI.RankEntryActualGraph
