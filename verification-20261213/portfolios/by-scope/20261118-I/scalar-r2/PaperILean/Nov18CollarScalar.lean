import PaperILean.CommonNullFinalTypes
import PaperILean.CollarNetWhole
import PaperILean.OriginalWideMixedAxes
import PaperILean.OriginalWideRibbonPhaseCovariance
import PaperILean.OriginalWideRibbonAxisReadout

/-! Same-point raw seed and normal-coordinate correspondence for the collar net. -/

noncomputable section
namespace PaperI.CollarScalar
open Set CommonNullAssignment CollarNet WideRibbon Preparation ParabolicCollar
open scoped ContDiff

def centeredSeedAt (γ : ℝ → CollarPlane) (d v : CollarPlane → ℝ) (q : CollarPlane) : Seed :=
  let d₀ := d (parabolicEval γ d v q)
  ⟨centeredCollarA (fun s => (γ s).1) (fun s => (γ s).2) (d ∘ γ) (v ∘ γ) q.1 q.2 d₀,
    centeredCollarB (fun s => (γ s).2) q.1,
    centeredCollarD (d ∘ γ) (v ∘ γ) q.1 q.2 d₀,
    centeredCollarV (v ∘ γ) q.1⟩

theorem centeredSeedAt_point (γ : ℝ → CollarPlane) (d v : CollarPlane → ℝ)
    (q x : CollarPlane) :
    let p := parabolicEval γ d v q
    let z := (centeredSeedAt γ d v q).map x
    (z.1 + d p*z.2 + p.1,z.2+p.2) = parabolicEval γ d v (q+x) := by
  apply Prod.ext <;>
    simp [centeredSeedAt, Seed.map, centeredCollarA, centeredCollarB, centeredCollarD,
      centeredCollarV, parabolicEval, collarPoint, collarMap] <;> ring

theorem centeredSeedAt_raw {k N e : ℕ} {P L δ : ℝ} {γ : ℝ → CollarPlane}
    {d v : CollarPlane → ℝ} {q : CollarPlane} {J : CollarPlane → ℝ}
    (hP : 2 ≤ P) (hL : 1 ≤ L) (hδ : δ ≤ 1) (hN : 2*k+1 ≤ N)
    (H : CenteredGermBounds (fun s => (γ s).1) (fun s => (γ s).2) (d ∘ γ) (v ∘ γ)
      J q.1 q.2 (d (parabolicEval γ d v q)) P L δ e N) :
    let S := centeredSeedAt γ d v q
    S.Centered ∧ atlasLinearFit S (deriv S.b 0) (P^e*δ) ∧ RawPrepared k S L (P^e) := by
  let S := centeredSeedAt γ d v q
  have hL₀ : 0<L := by linarith
  have hPe : 0≤P^e := pow_nonneg (by linarith) _
  have hR : 0≤P^e*δ := (abs_nonneg _).trans H.linear.1
  refine ⟨H.centers,⟨H.linear.1,by simpa using hR,H.linear.2.2.1⟩,?_⟩
  refine ⟨by simpa only [iteratedDeriv_one] using H.linear.2.2.2,?_,?_,
    H.linear.2.2.1.trans (mul_le_of_le_one_right hPe hδ),?_,?_⟩
  · intro j hj hmin
    exact (le_div_iff₀ (pow_pos hL₀ j)).mp ((H.seed j (by omega) (by omega)).1 hmin)
  · intro j hj
    have hb := (H.seed (j+1) (by omega) (by omega)).2.1
    have h := (le_div_iff₀ (pow_pos hL₀ (j+1))).mp ((le_add_of_nonneg_right (abs_nonneg _)).trans hb)
    rw [pow_succ,←mul_assoc] at h
    exact le_of_mul_le_mul_right h hL₀
  · intro j hj
    have hd := (H.seed (j+1) (by omega) (by omega)).2.1
    have h := (le_div_iff₀ (pow_pos hL₀ (j+1))).mp ((le_add_of_nonneg_left (abs_nonneg _)).trans hd)
    rw [pow_succ,←mul_assoc] at h
    exact le_of_mul_le_mul_right h hL₀
  · intro j hj
    by_cases hzero : j=0
    · subst j
      simpa [iteratedDeriv_zero] using H.retained_curvature.2
    · exact (le_div_iff₀ (pow_pos hL₀ j)).mp (H.seed j (by omega) (by omega)).2.2


def tangentGraph (c : CollarPlane → ℝ) (v : Fin 2 → ℝ) : ℝ := c (v 0,v 1)

theorem centered_base_change (γ : ℝ → CollarPlane) (d v : CollarPlane → ℝ)
    (q x : CollarPlane) (g : Fin 6 → ℝ)
    (hd : g 3=d (parabolicEval γ d v q))
    (hy : g 4=(parabolicEval γ d v q).1) (hz : g 5=(parabolicEval γ d v q).2) :
    originalGaussGraphBaseChange g (tangentOfPlane ((centeredSeedAt γ d v q).map x)) =
      tangentOfPlane (parabolicEval γ d v (q+x)) := by
  have h := centeredSeedAt_point γ d v q x
  rw [tangentOfPlane_apply,tangentOfPlane_apply]
  funext i
  fin_cases i
  · simpa [originalGaussGraphBaseChange, hd, hy] using congrArg Prod.fst h
  · simpa [originalGaussGraphBaseChange, hz] using congrArg Prod.snd h

theorem original_scalar_centered {k : ℕ} (F : CoefficientSpace k) (c : CollarPlane → ℝ)
    (γ : ℝ → CollarPlane) (d v : CollarPlane → ℝ) (q : CollarPlane) (g : Fin 6 → ℝ)
    (hx : g 2=c (parabolicEval γ d v q)) (hd : g 3=d (parabolicEval γ d v q))
    (hy : g 4=(parabolicEval γ d v q).1) (hz : g 5=(parabolicEval γ d v q).2)
    (n : ℕ) :
    let normalized := graphRestriction (originalUpperCoefficientPullback F g)
      (originalGaussGraphPullback g (tangentGraph c)) n ∘ tangentOfPlane
    normalized ∘ (centeredSeedAt γ d v q).map =
      fun x => nullNormalScalar F c n (parabolicEval γ d v (q+x)) -
        (if n=0 then nullNormalScalar F c 0 (parabolicEval γ d v q) else 0) := by
  dsimp only
  funext x
  by_cases hn : n=0
  · subst n
    simp only [Function.comp_apply,if_pos rfl,graphRestriction,nullNormalScalar,originalNormalPhase,
      iteratedFDeriv_zero_apply]
    rw [originalUpperCoefficientPullback_phase,originalGaussGraphPullback_point,
      centered_base_change γ d v q x g hd hy hz,hx,hy,hz]
    simp [tangentGraph]
  · simp only [Function.comp_apply,if_neg hn,sub_zero,graphRestriction,nullNormalScalar]
    rw [originalUpperCoefficientPullback_graph_root F g n (by omega),
      centered_base_change γ d v q x g hd hy hz]
    simp [tangentGraph]

/-- Exact widths for the non-graph scalar rows of the ordinary native chart. -/
theorem rounded_scalar_rows {k n : ℕ} {f : CollarPlane → ℝ} {T : Seed} {L A : ℝ}
    (hSmooth : ContDiffAt ℝ (2*k:ℕ) (f ∘ T.map) 0)
    (hB : n≠0 → retainedBoundedWidth k (f ∘ T.map) L A)
    (hC : n=0 → retainedCriticalWidth k (f ∘ T.map) L A)
    (i j : ℕ) (hij : i+j≤2*k) (hi : i≤k) (hn : n ≠ 0 ∨ 0 < i + j) :
    |mixedJet (f ∘ T.map) i j 0| *
      L^(if n=0 ∧ j=0 then i-1 else i) ≤ A := by
  have h := mixedAxisWord_counts i j
  rw [mixedJet_eq_axisJet _ _ _ (hSmooth.of_le (coe_order_le hij))]
  by_cases hzero : n=0
  · have hpos : 1 ≤ i + j := by rcases hn with hn|hn <;> omega
    have hb := hC hzero (i+j) hij hpos (mixedAxisWord i j) (h.1.trans_le hi)
    rw [h.1] at hb
    by_cases hj : j=0
    · subst j
      simpa [hzero,mixedAxisWord] using hb
    · have hh : ¬∀ t, mixedAxisWord i j t=false := by
        intro ht
        have he : mixedAxisWord i j = fun _ => false := funext ht
        have hv := h.2
        rw [he] at hv
        have hz : 0=j := by simpa [verticalCount] using hv
        exact hj hz.symm
      simpa [hzero,hj,hh] using hb
  · have hb := hB hzero (i+j) hij (mixedAxisWord i j) (h.1.trans_le hi)
    simpa only [h.1,hzero,false_and,if_false] using hb

end PaperI.CollarScalar
