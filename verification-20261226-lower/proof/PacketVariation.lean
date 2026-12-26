import PacketOrbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! S661: uniformity of the right-coordinate comparison. The raw product
coordinates use maximum norms. No bound on the accumulated shear occurs. -/
noncomputable section
open Matrix
namespace PaperI.PlanarPacket

abbrev Square := Fin 2 → Fin 2 → ℝ
abbrev Raw := BinaryVec × Square × BinaryCubic
abbrev Shift := BinaryVec × Square

def motion (w : Shift) : BinaryQuad :=
  fun i j => (1:BinaryQuad) i j + w.2 i j

def move (J : Raw) (w : Shift) : Raw :=
  let m := binaryAffineJetAction J.1 J.2.1 J.2.2 w.1 (motion w)
  (m.1,fun i j => m.2.1 i j,m.2.2)

theorem move_zero (J : Raw) : move J 0 = J := by
  apply Prod.ext
  · funext i
    fin_cases i <;> simp [move,motion,binaryAffineJetAction,Matrix.one_apply,Fin.sum_univ_two]
  apply Prod.ext
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [move,motion,binaryAffineJetAction,Matrix.one_apply,Fin.sum_univ_two]
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [move,motion,binaryAffineJetAction,Matrix.one_apply,Fin.sum_univ_two]
  
theorem move_smul (a : ℝ) (J : Raw) (w : Shift) : move (a • J) w = a • move J w := by
  apply Prod.ext
  · funext i
    simp only [move,binaryAffineJetAction,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
      smul_eq_mul,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    ring
  apply Prod.ext
  · funext i j
    simp only [move,binaryAffineJetAction,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
      smul_eq_mul,Fin.sum_univ_two]
    ring
  · funext i j k
    simp only [move,binaryAffineJetAction,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
      smul_eq_mul,Fin.sum_univ_two]
    ring

theorem move_smooth : ContDiff ℝ 1 (fun p : Raw × Shift => move p.1 p.2) := by
  have hl : ContDiff ℝ 1 (fun p : Raw × Shift => p.1.1) := contDiff_fst.fst
  have hq : ContDiff ℝ 1 (fun p : Raw × Shift => p.1.2.1) := contDiff_fst.snd.fst
  have hc : ContDiff ℝ 1 (fun p : Raw × Shift => p.1.2.2) := contDiff_fst.snd.snd
  have ht : ContDiff ℝ 1 (fun p : Raw × Shift => p.2.1) := contDiff_snd.fst
  have hs : ContDiff ℝ 1 (fun p : Raw × Shift => p.2.2) := contDiff_snd.snd
  have hm (a i : Fin 2) : ContDiff ℝ 1 (fun p : Raw × Shift => (1 : BinaryQuad) a i + p.2.2 a i) :=
    contDiff_const.add (contDiff_pi.mp (contDiff_pi.mp hs a) i)
  have h3 (i j k : Fin 2) := contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hc i) j) k
  simp only [move,binaryAffineJetAction,motion,Matrix.mulVec,dotProduct]
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    refine ContDiff.sum fun a _ => (hm a i).mul ?_
    refine ContDiff.add (ContDiff.add (contDiff_pi.mp hl a) ?_) ?_
    · exact ContDiff.sum fun b _ => (contDiff_pi.mp (contDiff_pi.mp hq a) b).mul (contDiff_pi.mp ht b)
    · refine ContDiff.mul contDiff_const (ContDiff.sum fun b _ => ContDiff.sum fun c _ => ?_)
      exact ((h3 b c a).mul (contDiff_pi.mp ht b)).mul (contDiff_pi.mp ht c)
  apply ContDiff.prodMk
  · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ((hm a i).mul (hm b j)).mul ?_
    refine ContDiff.add (contDiff_pi.mp (contDiff_pi.mp hq a) b) ?_
    exact ContDiff.sum fun c _ => (contDiff_pi.mp ht c).mul (h3 c a b)
  · refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun k => ?_
    refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun c _ => ?_
    exact (((hm a i).mul (hm b j)).mul (hm c k)).mul (h3 a b c)

theorem move_variation :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (J : Raw) (w : Shift) (B : ℝ),
    0 < B → ‖J‖ ≤ B → ‖w‖ ≤ 1 → ‖move J w - J‖ ≤ L * B * ‖w‖ := by
  let f : Raw × Shift → Raw := fun p => move p.1 p.2
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : Raw × Shift) 1).exists_bound_of_continuousOn
    (move_smooth.continuous_fderiv le_rfl).continuousOn
  refine ⟨max L 1,le_max_right _ _,?_⟩
  intro J w B hp hB hw
  let G := B⁻¹ • J
  have hn : ‖G‖ ≤ 1 := by
    unfold G; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    exact (inv_mul_le_iff₀ hp).mpr (by simpa using hB)
  have h : ‖f (G,w) - f (G,0)‖ ≤ max L 1 * ‖(G,w)-(G,(0:Shift))‖ := by
    refine (convex_closedBall (0 : Raw × Shift) 1).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := f) (fun p _ => move_smooth.differentiable le_rfl p)
      (fun p h => (hL p h).trans (le_max_left L 1)) ?_ ?_
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact max_le hn (by simp)
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact max_le hn hw
  have h' : ‖move G w - G‖ ≤ max L 1 * ‖w‖ := by
    simpa [f,move_zero,Prod.norm_def,max_eq_right (norm_nonneg w)] using h
  unfold G at h'
  rw [move_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)] at h'
  exact ((inv_mul_le_iff₀ hp).mp h').trans_eq (by ring)

def rightShift (τ : ℝ) (v : BinaryVec) (ω : ℝ) : Shift :=
  (v,fun i j => planarNormalizedOrbitMatrix τ ω i j - (1:BinaryQuad) i j)

theorem rightShift_norm {τ r ω : ℝ} {v : BinaryVec}
    (hτ : 0 < τ) (hu : τ ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hv : ∀ i, |v i| ≤ r) (hω : |ω| ≤ r) :
    ‖rightShift τ v ω‖ ≤ r := by
  have harg : |τ*ω| ≤ r := by
    rw [abs_mul,abs_of_pos hτ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hω
  have hs : |Real.sin (τ*ω)| ≤ |τ*ω| := Real.abs_sin_le_abs
  have hd : |Real.cos (τ*ω)-1| ≤ r := by
    have ht := Real.one_sub_sq_div_two_le_cos (x := τ*ω)
    rw [abs_le]
    have hsq : (τ*ω)^2 ≤ r^2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) harg 2
    constructor <;> nlinarith [Real.cos_le_one (τ*ω)]
  have h12 : |-(τ⁻¹ * Real.sin (τ*ω))| ≤ r := by
    rw [abs_neg,abs_mul,abs_of_pos (inv_pos.mpr hτ),inv_mul_le_iff₀ hτ]
    rw [abs_mul,abs_of_pos hτ] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left hω hτ.le)
  have h21 : |τ * Real.sin (τ*ω)| ≤ r := by
    rw [abs_mul,abs_of_pos hτ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (hs.trans harg)
  refine max_le ((pi_norm_le_iff_of_nonneg hr).mpr hv) ?_
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [rightShift,planarNormalizedOrbitMatrix,Real.norm_eq_abs,Matrix.one_apply] <;>
    first | exact hd | simpa [abs_mul,abs_inv] using h12 | simpa [abs_mul,abs_inv] using h21

theorem orbit_right (ξ : Fin 9 → ℝ) (τ : ℝ) (hτ : 0 < τ) (D : BinaryQuad)
    (z v : BinaryVec) (s ω : ℝ) :
    planarRawOrbitMap ξ τ D (z+planarNormalizedOrbitMatrix τ s *ᵥ v,s+ω) =
      move (planarRawOrbitMap ξ τ D (z,s)) (rightShift τ v ω) := by
  have he : motion (rightShift τ v ω) = planarNormalizedOrbitMatrix τ ω := by
    ext i j
    simp only [motion,rightShift]
    ring
  unfold move
  rw [he]
  simp only [planarRawOrbitMap,Matrix.mulVec_add,Matrix.mulVec_mulVec,
    planarNormalizedOrbitMatrix_add τ s ω hτ.ne',← Matrix.mul_assoc]
  exact planarRawBinaryJetCoordinates_affine_change _ _ _ _ _
end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.move_variation
#print axioms PaperI.PlanarPacket.orbit_right
