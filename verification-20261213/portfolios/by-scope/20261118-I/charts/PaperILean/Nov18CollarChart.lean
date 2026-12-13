import PaperILean.ParentLiftConclusion
import PaperILean.BufferedComponentIndexPacking
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace PaperI.CollarVolume

open ParentLift StrongAtlas

def longCoeff (R B a v : ℝ) := R*a^2+B*a*v
def mixedCoeff (R B a d v : ℝ) := 2*R*a*d+B*(a+d*v)
def crossCoeff (R B d : ℝ) := R*d^2+B*d

theorem coefficient_discriminant (R B a d v : ℝ) :
    (mixedCoeff R B a d v)^2-4*(longCoeff R B a v)*(crossCoeff R B d) =
      B^2*(a-d*v)^2 := by
  unfold mixedCoeff longCoeff crossCoeff
  ring

private theorem coeff_bounds {R B a d v M ε : ℝ}
    (hM : 1≤M) (hR : |R|≤M) (hB : |B|≤M)
    (ha : |a-1|≤ε) (hd : |d|≤ε) (hv : |v|≤2) (he : ε≤1) :
    |longCoeff R B a v|≤8*M ∧ |mixedCoeff R B a d v-B|≤7*M*ε ∧
      |crossCoeff R B d|≤2*M*ε := by
  have he0 : 0≤ε := (abs_nonneg _).trans hd
  have hM0 : 0≤M := by linarith
  have ha' : |a|≤2 := by
    have h := abs_sub_le a 1 0
    simp only [sub_zero,abs_one] at h
    linarith
  have hd' : |d|≤1 := hd.trans he
  constructor
  · unfold longCoeff
    apply (abs_add_le _ _).trans
    simp only [abs_mul,abs_pow]
    calc
      _ ≤ M*2^2+M*2*2 := by gcongr
      _ = _ := by ring
  constructor
  · rw [show mixedCoeff R B a d v-B = 2*R*a*d+B*(a-1)+B*d*v by unfold mixedCoeff; ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add_right (abs_add_le _ _) _).trans
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      _ ≤ 2*M*2*ε+M*ε+M*ε*2 := by gcongr
      _ = _ := by ring
  · rw [show crossCoeff R B d=R*d*d+B*d by unfold crossCoeff; ring]
    apply (abs_add_le _ _).trans
    simp only [abs_mul]
    calc
      _ ≤ M*1*ε+M*ε := by gcongr
      _ = _ := by ring

/-- A single polynomial mesh power works uniformly for the full two-shear
first matrix and for all permitted coefficients on the original null slice. -/
theorem conditioned_ordinary_chart {D : ℕ} (hD : 6≤D) (s : ℕ) :
    ∃ n q : ℕ, ∀ (P : ℝ), 2≤P → ∀ R B a d v : ℝ,
      |R|≤P^s → |B|≤P^s → (P^s)⁻¹≤|B| →
      |a-1|≤(P^n)⁻¹ → |d|≤(P^n)⁻¹ → |v|≤2 →
      (P^q)⁻¹ ≤ |quadraticDet D hD false (longCoeff R B a v)
        (mixedCoeff R B a d v) (crossCoeff R B d)| := by
  obtain ⟨g,K,hg,_,hOrd,hOrd',_⟩ := parentFactors D hD
  have hg0 : 0< |g.eval 0| := abs_pos.mpr hg
  obtain ⟨η,hη,hRange⟩ := Metric.continuousAt_iff.mp g.continuous.continuousAt
    (|g.eval 0|/2) (by positivity)
  obtain ⟨n,hn⟩ := uniform_constant_le_power (128 / min 1 η)
  let c := (1/2:ℝ)^(tD D)*(|g.eval 0|/2)
  have hc : 0<c := by dsimp [c]; positivity
  obtain ⟨q,hq⟩ := uniform_constant_le_power c⁻¹
  refine ⟨n+4*s,q+s*tD D,?_⟩
  intro P hP R B a d v hR hB hB' ha hd hv
  let M := P^s
  let ε := (P^(n+4*s))⁻¹
  have hp0 : 0<P := by linarith
  have hM : 1≤M := one_le_pow₀ (by linarith)
  have hM0 : 0<M := zero_lt_one.trans_le hM
  have he0 : 0<ε := by dsimp [ε]; positivity
  have he1 : ε≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have he : ε*(128*M^4)≤min 1 η := by
    have hu := hn P hP
    have hmin : 0<min 1 η := lt_min (by norm_num) hη
    have hx := (div_le_iff₀ hmin).mp hu
    have hPow : P^(n+4*s) = P^n*M^4 := by dsimp only [M]; rw [pow_add,Nat.mul_comm 4 s,pow_mul]
    dsimp only [ε]
    rw [hPow,inv_mul_le_iff₀ (by positivity : 0<P^n*M^4)]
    calc
      _ ≤ (P^n*min 1 η)*M^4 := by gcongr
      _ = _ := by ring
  have heSmall : ε*(128*M^4)≤1 := he.trans (min_le_left _ _)
  have heη : ε*(128*M^4)≤η := he.trans (min_le_right _ _)
  obtain ⟨hA,hm,hC⟩ := coeff_bounds hM hR hB ha hd hv he1
  let b := mixedCoeff R B a d v
  let A := longCoeff R B a v
  let C := crossCoeff R B d
  have hM2 : M^2≤M^4 := pow_le_pow_right₀ hM (by norm_num)
  have h7 : (7*M*ε)*M ≤ 1/2 := by
    calc
      _ = ε*(7*M^2) := by ring
      _ ≤ ε*(64*M^4) := by gcongr; nlinarith only [hM2,sq_nonneg (M^2)]
      _ ≤ _ := by linarith only [heSmall]
  have hb : M⁻¹/2≤|b| := by
    have hb1 : |B|≤|b-B|+|b| := by
      simpa only [sub_zero,abs_sub_comm B b] using abs_sub_le B b 0
    have hh : 7*M*ε ≤ M⁻¹/2 := by
      apply le_of_mul_le_mul_right _ hM0
      calc
        _ ≤ 1/2 := h7
        _ = _ := by field_simp
    change |b-B|≤7*M*ε at hm
    linarith only [hb1,hm,hh,hB']
  have hb0 : 0< |b| := (by positivity : 0<M⁻¹/2).trans_le hb
  let x := A*C/b^2
  have hx : |x|<η := by
    have hl : 1≤4*M^2*|b|^2 := by
      have h1 : 1≤(2*M)*|b| := by
        calc
          _ = (2*M)*(M⁻¹/2) := by field_simp; ring
          _ ≤ _ := by gcongr
      have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h1 2
      nlinarith only [h2]
    have hProd : |A*C|≤16*M^2*ε := by
      rw [abs_mul]
      calc
        _ ≤ (8*M)*(2*M*ε) := by gcongr
        _ = _ := by ring
    have hz : 64*ε*M^4≤η/2 := by linarith only [heη]
    dsimp [x]
    rw [abs_div,abs_pow]
    apply (div_lt_iff₀ (pow_pos hb0 2)).2
    calc
      _ ≤ 16*M^2*ε*1 := by simpa only [mul_one] using hProd
      _ ≤ 16*M^2*ε*(4*M^2*|b|^2) := by gcongr
      _ = (64*ε*M^4)*|b|^2 := by ring
      _ < _ := by gcongr; linarith
  have hdist : dist x 0<η := by rwa [Real.dist_eq,sub_zero]
  have hdg := hRange hdist
  rw [Real.dist_eq] at hdg
  have ht : |g.eval 0|≤|g.eval x-g.eval 0|+|g.eval x| := by
    simpa only [abs_sub_comm,sub_zero] using abs_sub_le (g.eval 0) (g.eval x) 0
  have hG : |g.eval 0|/2 ≤ |g.eval x| := by linarith
  have hq' : (P^q)⁻¹≤c := (inv_le_comm₀ (by positivity) hc).2 (hq P hP)
  change _ ≤ |quadraticDet _ _ false A b C|
  rw [hOrd,hOrd' _ _ _ (abs_pos.mp hb0),abs_mul,abs_pow]
  calc
    _ = (P^q)⁻¹*(M⁻¹)^(tD D) := by dsimp only [M]; rw [pow_add,pow_mul,mul_inv,inv_pow]
    _ ≤ c*(M⁻¹)^(tD D) := by gcongr
    _ = (M⁻¹/2)^(tD D)*(|g.eval 0|/2) := by dsimp [c]; rw [show M⁻¹/2=(1/2)*M⁻¹ by ring,mul_pow]; ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) hb _) hG (by positivity) (by positivity)

end PaperI.CollarVolume
