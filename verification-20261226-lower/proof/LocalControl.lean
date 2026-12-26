import Uniform
import Differential
import Shape
noncomputable section
namespace PaperII.Regular

/-- Uniform for all bounded normalized tangent entries, including collapsed shapes. -/
theorem D_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (F : Jet) (w : Shift), ‖w‖ ≤ 1 → ‖D F w‖ ≤ B * ‖F‖ := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Jet × Shift) 1).exists_bound_of_continuousOn
    smooth_D.continuous.continuousOn
  refine ⟨max B 1, le_max_right _ _, fun F w hw => ?_⟩
  by_cases h : F = 0
  · have he := D_smul 0 (0 : Jet) w
    simp only [zero_smul] at he
    simp [h,he]
  have hp := norm_pos_iff.mpr h
  have hn : ‖‖F‖⁻¹ • F‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hb := hB (‖F‖⁻¹ • F,w) (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact max_le hn hw)
  change ‖D (‖F‖⁻¹ • F) w‖ ≤ B at hb
  rw [D_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)] at hb
  exact ((inv_mul_le_iff₀ hp).mp hb).trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le)

/-- II363 and II481, using the orthogonal physical output identifications. -/
def J (d : I → ℝ) (r : I → I → ℝ) (F : Jet) (h u : V) : Result :=
  aug (D F (direction r h u)) (tensor fun i => d i * h i) (omega r u)

def higherJ (r : I → I → ℝ) (F : Jet) (h u : V) : Result :=
  aug (0,(D F (direction r h u)).2) 0 (omega r u)

def UnitPair (h u : V) : Prop := ‖h‖^2 + ‖u‖^2 = 1

def Lower (A : V → V → Result) (σ : ℝ) : Prop :=
  ∀ h u : V, UnitPair h u → σ ≤ ‖A h u‖

theorem higher_implies_full (d : I → ℝ) (r : I → I → ℝ) (F : Jet) (σ : ℝ)
    (hl : Lower (higherJ r F) σ) : Lower (J d r F) σ :=
  fun h u hu => (hl h u hu).trans (adjoin_rows _ _ _)

theorem J_lip :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (d : I → ℝ) (r : I → I → ℝ),
      (∀ i j, i < j → |r i j| ≤ 1) → ∀ (F G : Jet) (h u : V), UnitPair h u →
      ‖J d r F h u - J d r G h u‖ ≤ B * ‖F-G‖ := by
  obtain ⟨B,hB,hd⟩ := D_bound
  refine ⟨2*B, by linarith, fun d r hr F G h u hu => ?_⟩
  unfold UnitPair at hu
  have hh : ‖h‖ ≤ 1 := by nlinarith [sq_nonneg ‖u‖]
  have uh : ‖u‖ ≤ 1 := by nlinarith [sq_nonneg ‖h‖]
  unfold J
  rw [aug_sub, ← D_sub, mul_assoc]
  exact (aug_bound _).trans (mul_le_mul_of_nonneg_left
    (hd (F-G) _ (direction_le r hr h u hh uh)) (by norm_num))

/-- II491–493 and II503 on a relative affine neighborhood, measured by the
maximum of the translation entries and the entries of the linear perturbation.
The shape condition deliberately includes the boundary of the compact range. -/
theorem local_control :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (d : I → ℝ) (r : I → I → ℝ),
      (∀ i j, i < j → |r i j| ≤ 1) → ∀ (F : Jet) (z : Shift) (H K s : ℝ),
      1 ≤ H → 1 ≤ K → ‖F.1‖ ≤ H → ‖F.2‖ ≤ K → ‖z‖ ≤ s → s ≤ 1 →
      ‖pull F z‖ ≤ A * K * H ∧ ‖(pull F z).2‖ ≤ A * K ∧
      ∀ h u : V, UnitPair h u →
        ‖J d r (pull F z) h u - J d r F h u‖ ≤ A * K * H * s := by
  obtain ⟨B,hB,hb⟩ := J_lip
  obtain ⟨L,hL,hl⟩ := jet_control
  let A := max (L+1) (B*L)
  have ha : L+1 ≤ A := le_max_left _ _
  have hw : B*L ≤ A := le_max_right _ _
  refine ⟨A,by linarith,fun d r hr F z H K s hH hK hF hG hz hs => ?_⟩
  obtain ⟨hm,hj,hq⟩ := hl F z H K s hH hK hF hG hz hs
  have hk : 0 ≤ K := by linarith
  have hh : 0 ≤ H := by linarith
  have hn := (norm_nonneg z).trans hz
  have he := mul_le_mul_of_nonneg_right ha hk
  refine ⟨hj.trans (mul_le_mul_of_nonneg_right he hh), hq.trans he, fun h u hu => ?_⟩
  refine (hb d r hr _ _ h u hu).trans ((mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ B)).trans ?_)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw hk) hh) hn

/-- The σ/2 lower bound used in II518, with the constant fixed before H, σ
and separation. Orthogonal output rotations are identified as in II481. -/
theorem stable_lower (K : ℝ) (hK : 1 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (d : I → ℝ) (r : I → I → ℝ),
      (∀ i j, i < j → |r i j| ≤ 1) → ∀ (F : Jet) (z : Shift) (H σ a : ℝ),
      1 ≤ H → 0 < σ → σ ≤ 1 → 0 < a → a ≤ 1 →
      ‖F.1‖ ≤ H → ‖F.2‖ ≤ K → ‖z‖ ≤ c*a*σ/H →
      (Lower (J d r F) σ ∨ Lower (higherJ r F) σ) →
      Lower (J d r (pull F z)) (σ/2) := by
  obtain ⟨A,hA,ha⟩ := local_control
  have hAK : 1 ≤ A*K := one_le_mul_of_one_le_of_one_le hA hK
  have hp : 0 < 2*A*K := by nlinarith
  let c := (2*A*K)⁻¹
  have hc : c ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hc' : 0 < c := inv_pos.mpr hp
  refine ⟨c,hc',hc,fun d r hr F z H σ a hH hσ hσ' h₀ h₁ hF hG hz hlow h u hu => ?_⟩
  have ho : Lower (J d r F) σ := hlow.elim id (higher_implies_full d r F σ)
  have hh : 0 < H := by linarith
  have hs : c*a*σ/H ≤ 1 := (div_le_iff₀ hh).mpr ((mul_le_one₀
    (mul_le_one₀ hc h₀.le h₁) hσ.le hσ').trans (by linarith))
  have he := (ha d r hr F z H K _ hH hK hF hG hz hs).2.2 h u hu
  have eq : A*K*H*(c*a*σ/H) = a*σ/2 := by
    have cc : c*(2*A*K) = 1 := inv_mul_cancel₀ hp.ne'
    rw [← mul_div_assoc, div_eq_iff hh.ne']
    calc
      _ = (a*σ/2*H)*(c*(2*A*K)) := by ring
      _ = _ := by rw [cc, mul_one]
  rw [eq] at he
  have tr : ‖J d r F h u‖ ≤ ‖J d r (pull F z) h u - J d r F h u‖ +
      ‖J d r (pull F z) h u‖ := by
    rw [norm_sub_rev]
    simpa using norm_add_le (J d r F h u - J d r (pull F z) h u) (J d r (pull F z) h u)
  linarith [ho h u hu, mul_le_of_le_one_left hσ.le h₁]

#print axioms jet_control
#print axioms higher_implies_full
#print axioms local_control
#print axioms stable_lower
