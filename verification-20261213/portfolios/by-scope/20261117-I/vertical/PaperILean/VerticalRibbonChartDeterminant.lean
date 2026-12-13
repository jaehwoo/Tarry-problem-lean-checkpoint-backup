import PaperILean.DeterminantChartDichotomy
import PaperILean.ParentLiftConclusion
import PaperILean.OriginalWideRibbonCutoffs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace PaperI.VerticalRibbon

open ParentLift StrongAtlas DeterminantChartDichotomy

theorem vertical_quadratic_chart_lower_bound {D : ℕ} (hD : 6≤D)
    {c M : ℝ} (hc : 0<c) (hM : 0≤M) :
    ∃ (qg qw : ℝ), 0<qg ∧ 0<qw ∧
      ∀ B r e : ℝ, c≤|B| → |r/2|≤M →
        let A := longA B r e
        let b := longMixed B r e
        let C := longC r
        qg≤|quadraticDet D hD false A b C| ∨
          qw*(1+|e|)^(tD D)≤|quadraticDet D hD true A b C| := by
  obtain ⟨g,K,hg,hK,hOrd,hOrd',hWeight⟩ := parentFactors D hD
  have h0 : 0 < |g.eval 0| := abs_pos.mpr hg
  have hContinuous : ContinuousAt (fun x : ℝ => g.eval x) 0 := g.continuous.continuousAt
  obtain ⟨η,hη,hRange⟩ := Metric.continuousAt_iff.mp hContinuous (|g.eval 0|/2) (by positivity)
  obtain ⟨ε,_,hε,hChart⟩ := determinant_chart_dichotomy_stage c M (η/2) hc hM (by positivity)
  refine ⟨(c/2)^(tD D)*(|g.eval 0|/2), |K| * ε^(tD D), by positivity, by positivity, ?_⟩
  intro B r e hB hr
  dsimp only
  rcases (hChart B r e hB hr).2.2 with hWeighted | ⟨hb,hRatio⟩
  · right
    rw [hWeight,abs_mul,abs_pow,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hWeighted _) (abs_nonneg _)
  · left
    have hb0 : longMixed B r e ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hb)
    let x := longA B r e*longC r/longMixed B r e^2
    have hx : dist x 0 < η := by
      rw [Real.dist_eq,sub_zero]
      exact hRatio.trans_lt (by linarith)
    have hd := hRange hx
    rw [Real.dist_eq] at hd
    have ht : |g.eval 0|≤|g.eval x-g.eval 0|+|g.eval x| := by
      simpa only [abs_sub_comm,sub_zero] using abs_sub_le (g.eval 0) (g.eval x) 0
    have hG : |g.eval 0|/2≤|g.eval x| := by linarith only [hd,ht]
    rw [hOrd,hOrd' _ _ _ hb0,abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hb _) hG (by positivity) (by positivity)

theorem conditioned_vertical_quadratic_chart {D : ℕ} (hD : 6≤D) (s : ℕ) :
    ∃ q : ℕ, ∀ (P : ℝ), 2≤P → ∀ B r e : ℝ,
      (P^s)⁻¹≤|B| → |r/2|≤P^s →
      let A := longA B r e
      let b := longMixed B r e
      let C := longC r
      (P^q)⁻¹≤|quadraticDet D hD false A b C| ∨
        (P^q)⁻¹*(1+|e|)^(tD D)≤|quadraticDet D hD true A b C| := by
  obtain ⟨g,K,hg,hK,hOrd,hOrd',hWeight⟩ := parentFactors D hD
  have h0 : 0 < |g.eval 0| := abs_pos.mpr hg
  have hContinuous : ContinuousAt (fun x : ℝ => g.eval x) 0 := g.continuous.continuousAt
  obtain ⟨η,hη,hRange⟩ := Metric.continuousAt_iff.mp hContinuous (|g.eval 0|/2) (by positivity)
  let t := tD D
  let a := min (1:ℝ) (η/2)/64
  let Cg := (1/2:ℝ)^t*(|g.eval 0|/2)
  let Cw := |K| * a^t
  have ha : 0<a := by dsimp [a]; positivity
  have hCg : 0<Cg := by dsimp [Cg]; positivity
  have hCw : 0<Cw := by dsimp [Cw]; positivity
  obtain ⟨d,hd⟩ := uniform_constant_le_power (Cg⁻¹+Cw⁻¹)
  refine ⟨d+3*s*t,?_⟩
  intro P hP B r e hB hr
  have hP0 : 0<P := by linarith
  let R := P^s
  have hR : 1≤R := one_le_pow₀ (by linarith)
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hDp : 0<P^d := by positivity
  have hCg' : (P^d)⁻¹≤Cg := by
    apply (inv_le_comm₀ hDp hCg).2
    exact (le_add_of_nonneg_right (by positivity)).trans (hd P hP)
  have hCw' : (P^d)⁻¹≤Cw := by
    apply (inv_le_comm₀ hDp hCw).2
    exact (le_add_of_nonneg_left (by positivity)).trans (hd P hP)
  obtain ⟨ε,hεForm,hε,hChart⟩ := determinant_chart_dichotomy_stage R⁻¹ R (η/2)
    (inv_pos.mpr hR0) hR0.le (by positivity)
  have hEps : a*(R⁻¹)^3≤ε := by
    rw [hεForm]
    dsimp only [a]
    rw [div_eq_mul_inv, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_min
    · have h := inv_le_one_of_one_le₀ hR
      have hh : (R⁻¹)^3≤R⁻¹ := by
        calc
          _ = R⁻¹*(R⁻¹)^2 := by ring
          _ ≤ R⁻¹*1 := by gcongr; exact pow_le_one₀ (by positivity) h
          _ = _ := by rw [mul_one]
      linarith only [hh, show 0≤R⁻¹ by positivity]
    · have hDen : 0<(32:ℝ)*(R+1) := by positivity
      apply (le_div_iff₀ hDen).2
      have hTop : R+1≤2*R := by linarith
      calc
        _ ≤ (by exact (64:ℝ)⁻¹*(R⁻¹)^3) * (32*(2*R)) := by gcongr
        _ = _ := by field_simp [hR0.ne']; ring
  have hPscale : (P^(d+3*s*t))⁻¹=(P^d)⁻¹*((R⁻¹)^3)^t := by
    dsimp only [R]
    rw [pow_add,mul_inv,pow_mul,pow_mul,inv_pow,inv_pow]
    congr 1
    rw [← pow_mul,← pow_mul]
    congr 1
    ring
  dsimp only
  rcases (hChart B r e hB hr).2.2 with hWeighted | ⟨hb,hRatio⟩
  · right
    rw [hWeight,abs_mul,abs_pow]
    have hw : a*(R⁻¹)^3*(1+|e|)≤|longA B r e| :=
      (mul_le_mul_of_nonneg_right hEps (by positivity)).trans hWeighted
    calc
      _ ≤ Cw*((R⁻¹)^3)^t*(1+|e|)^t := by rw [hPscale]; gcongr
      _ = |K| * (a*(R⁻¹)^3*(1+|e|))^t := by dsimp [Cw]; rw [mul_pow,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw _) (abs_nonneg _)
  · left
    have hb0 : longMixed B r e ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) hb)
    let x := longA B r e*longC r/longMixed B r e^2
    have hx : dist x 0 < η := by
      rw [Real.dist_eq,sub_zero]
      exact hRatio.trans_lt (by linarith)
    have ht := hRange hx
    rw [Real.dist_eq] at ht
    have hTriangle : |g.eval 0|≤|g.eval x-g.eval 0|+|g.eval x| := by
      simpa only [abs_sub_comm,sub_zero] using abs_sub_le (g.eval 0) (g.eval x) 0
    have hG : |g.eval 0|/2≤|g.eval x| := by linarith only [ht,hTriangle]
    have hInv : R⁻¹≤1 := inv_le_one_of_one_le₀ hR
    have hSmall : (R⁻¹)^3≤R⁻¹ := by
      rw [show (3:ℕ)=2+1 by norm_num,pow_succ]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hInv) (by positivity)).trans_eq
        (one_mul _)
    rw [hOrd,hOrd' _ _ _ hb0,abs_mul,abs_pow]
    calc
      _ ≤ Cg*(R⁻¹)^t := by
        rw [hPscale]
        exact mul_le_mul hCg' (pow_le_pow_left₀ (by positivity) hSmall _) (by positivity) hCg.le
      _ = (R⁻¹/2)^t*(|g.eval 0|/2) := by
        dsimp only [Cg]
        rw [show R⁻¹/2=(1/2:ℝ)*R⁻¹ by ring,mul_pow]
        ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hb _) hG (by positivity) (by positivity)

end PaperI.VerticalRibbon
