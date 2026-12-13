import PaperILean.OriginalGaussJointPolynomial
import PaperILean.OriginalNormalJetCalculus
import PaperILean.OriginalModelBoxRealNormalization

/-! The selected original normal and null root at a frame are expressed by
four explicit polynomial jet rows. The mixed row records the same normalized
curvature pivot, with its normal derivative as a multiplier. -/

noncomputable section
namespace PaperI.FullParentCore
open Filter
open scoped BigOperators Topology

def normalPartial {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x : PhysicalSpace) (i : Fin 3) : ℝ :=
  MvPolynomial.eval x (MvPolynomial.pderiv i (originalNormalPolynomial F n))

def normalSecond {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x : PhysicalSpace) (i j : Fin 3) : ℝ :=
  MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j (originalNormalPolynomial F n)))

def normalFirstForm {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x u : PhysicalSpace) : ℝ :=
  ∑ i : Fin 3, u i * normalPartial F n x i

def normalSecondForm {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x u v : PhysicalSpace) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, u i * v j * normalSecond F n x i j

theorem normalFirstForm_eq_fderiv {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x u : PhysicalSpace) :
    normalFirstForm F n x u = fderiv ℝ (originalNormalPhase F n) x u := by
  have h : (∑ i : Fin 3, u i • (Pi.single i (1 : ℝ) : PhysicalSpace)) = u := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,eq_comm]
  conv_rhs => rw [← h]
  simp [normalFirstForm,originalNormalPhase_partial,normalPartial]

theorem normalSecond_eq_fderiv {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x : PhysicalSpace) (i j : Fin 3) :
    normalSecond F n x i j = fderiv ℝ (fderiv ℝ (originalNormalPhase F n)) x (Pi.single i 1) (Pi.single j 1) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ (originalNormalPhase F n)) x :=
    (((originalNormalPhase_contDiff F n 2).contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : (fun q : PhysicalSpace => fderiv ℝ (originalNormalPhase F n) q (Pi.single j 1)) =
      (fun q : PhysicalSpace => normalPartial F n q j) := by
    funext q
    exact originalNormalPhase_partial F n q j
  have h := originalNormal_clm_apply_fderiv (fderiv ℝ (originalNormalPhase F n))
    (fun _ : PhysicalSpace => (Pi.single j (1 : ℝ) : PhysicalSpace)) x (Pi.single i 1) hD (differentiableAt_const _)
  simpa [he,normalSecond,normalPartial,fderiv_evalPolynomial_single] using h

theorem normalSecondForm_eq_fderiv {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (x u v : PhysicalSpace) :
    normalSecondForm F n x u v = fderiv ℝ (fderiv ℝ (originalNormalPhase F n)) x u v := by
  have hs (w : PhysicalSpace) : (∑ i : Fin 3, w i • (Pi.single i (1 : ℝ) : PhysicalSpace)) = w := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,eq_comm]
  conv_rhs => rw [← hs u, ← hs v]
  simp only [normalSecondForm,normalSecond_eq_fderiv,map_sum,map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

def frameCenter (g : Fin 6 → ℝ) : PhysicalSpace := ![g 2,g 4,g 5]
def frameY (g : Fin 6 → ℝ) : PhysicalSpace := ![g 0,1,0]
def frameZ (g : Fin 6 → ℝ) : PhysicalSpace := ![g 1,g 3,1]

def originalNullFrameRows {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (g : Fin 6 → ℝ) : Prop :=
  originalNormalPhase F n (frameCenter g) = 0 ∧
  normalFirstForm F n (frameCenter g) (frameY g) = 0 ∧
  normalFirstForm F n (frameCenter g) (frameZ g) = 0 ∧
  normalSecondForm F n (frameCenter g) (frameZ g) (frameZ g) = 0

theorem originalNullFrameRows_graph_iff {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (c : (Fin 2 → ℝ) → ℝ) (v : Fin 2 → ℝ) (b a d : ℝ)
    (hc : ContDiffAt ℝ 2 c v)
    (hroot : ∀ᶠ w in 𝓝 v, originalNormalPhase F n (originalNormalLift c w) = 0)
    (hκ : originalNormalPhase F (n+1) (originalNormalLift c v) ≠ 0) :
    originalNullFrameRows F n ![a,b,c v,d,v 0,v 1] ↔
      a = fderiv ℝ c v ![1,0] ∧ b = fderiv ℝ c v ![d,1] ∧
        fderiv ℝ (fderiv ℝ c) v ![d,1] ![d,1] = 0 := by
  let G := originalNormalPhase F n
  let x := originalNormalLift c v
  let Y : Fin 2 → ℝ := ![1,0]
  let Z : Fin 2 → ℝ := ![d,1]
  have hG : ContDiffAt ℝ 2 G x := (originalNormalPhase_contDiff F n 2).contDiffAt
  have hY : fderiv ℝ c v Y * fderiv ℝ G x ![1,0,0]+fderiv ℝ G x ![0,1,0]=0 :=
    originalNormal_root_first_equation G c v Y (hG.differentiableAt (by norm_num))
      (hc.differentiableAt (by norm_num)) hroot
  have hZ : fderiv ℝ c v Z * fderiv ℝ G x ![1,0,0]+fderiv ℝ G x ![0,d,1]=0 :=
    originalNormal_root_first_equation G c v Z (hG.differentiableAt (by norm_num))
      (hc.differentiableAt (by norm_num)) hroot
  have hS := originalNormal_root_second_identity G c v Z Z hG hc hroot
  have hx : frameCenter ![a,b,c v,d,v 0,v 1] = x := by rfl
  have hYa : frameY ![a,b,c v,d,v 0,v 1] = a • (![1,0,0] : PhysicalSpace)+![0,1,0] := by
    ext i; fin_cases i <;> simp [frameY]
  have hZb : frameZ ![a,b,c v,d,v 0,v 1] = b • (![1,0,0] : PhysicalSpace)+![0,d,1] := by
    ext i; fin_cases i <;> simp [frameZ]
  have hGx : fderiv ℝ G x ![1,0,0] ≠ 0 := by simpa only [G,originalNormalPhase_dx] using hκ
  have ha : normalFirstForm F n x (frameY ![a,b,c v,d,v 0,v 1]) = 0 ↔ a = fderiv ℝ c v Y := by
    rw [normalFirstForm_eq_fderiv,hYa,map_add,map_smul]
    change a*fderiv ℝ G x ![1,0,0]+fderiv ℝ G x ![0,1,0]=0 ↔ _
    constructor
    · intro h
      apply (mul_left_inj' hGx).mp
      linarith only [h,hY]
    · intro h
      simpa only [h] using hY
  have hb : normalFirstForm F n x (frameZ ![a,b,c v,d,v 0,v 1]) = 0 ↔ b = fderiv ℝ c v Z := by
    rw [normalFirstForm_eq_fderiv,hZb,map_add,map_smul]
    change b*fderiv ℝ G x ![1,0,0]+fderiv ℝ G x ![0,d,1]=0 ↔ _
    constructor
    · intro h
      apply (mul_left_inj' hGx).mp
      linarith only [h,hZ]
    · intro h
      simpa only [h] using hZ
  have h0 : originalNormalPhase F n x = 0 := hroot.self_of_nhds
  unfold originalNullFrameRows
  rw [hx,h0,ha,hb]
  simp only [true_and]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hb'
  have hzLift : frameZ ![a,b,c v,d,v 0,v 1] = originalNormalLiftLinear c v Z := by
    rw [originalNormalLiftLinear_apply,← hb']
    rfl
  rw [hzLift,normalSecondForm_eq_fderiv]
  change fderiv ℝ (fderiv ℝ G) x (originalNormalLiftLinear c v Z) (originalNormalLiftLinear c v Z) = 0 ↔ _
  constructor
  · intro h
    have hz : fderiv ℝ (fderiv ℝ c) v Z Z * fderiv ℝ G x ![1,0,0] = 0 := by linarith only [h,hS]
    exact (mul_eq_zero.mp hz).resolve_right hGx
  · intro h
    change fderiv ℝ (fderiv ℝ c) v Z Z = 0 at h
    rwa [h,zero_mul,add_zero] at hS

end PaperI.FullParentCore
