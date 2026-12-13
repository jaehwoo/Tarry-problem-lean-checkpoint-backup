import PaperILean.CollarImplicitJets

namespace PaperI.CollarNet

open Filter Function Set
open scoped BigOperators ContDiff Topology

noncomputable section

abbrev CollarPlane := ℝ × ℝ

theorem collar_fst_norm_le (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ‖ContinuousLinearMap.fst ℝ E F‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa using norm_fst_le x

theorem collar_snd_norm_le (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ‖ContinuousLinearMap.snd ℝ E F‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa using norm_snd_le x

structure Seed where
  a : ℝ → ℝ
  b : ℝ → ℝ
  d : ℝ → ℝ
  v : ℝ → ℝ

def Seed.map (S : Seed) (x : CollarPlane) : CollarPlane :=
  (S.a x.1 + S.d x.1 * x.2 + S.v x.1 * x.2^2 / 2, S.b x.1+x.2)

def Seed.jac (S : Seed) (x : CollarPlane) : ℝ :=
  deriv S.a x.1 - S.d x.1 * deriv S.b x.1 +
    (deriv S.d x.1 - S.v x.1 * deriv S.b x.1) * x.2 + deriv S.v x.1 * x.2^2/2

def Seed.Centered (S : Seed) : Prop := S.a 0=0 ∧ S.b 0=0

def Seed.Smooth (S : Seed) (n : ℕ) : Prop :=
  ContDiffAt ℝ n S.a 0 ∧ ContDiffAt ℝ n S.b 0 ∧
    ContDiffAt ℝ n S.d 0 ∧ ContDiffAt ℝ n S.v 0

instance : Add Seed where
  add S T := ⟨S.a + T.a,S.b + T.b,S.d + T.d,S.v + T.v⟩

theorem Seed.centered_add {S T : Seed} (hS : S.Centered) (hT : T.Centered) : (S+T).Centered := by
  constructor
  · change S.a 0+T.a 0=0
    simp [hS.1,hT.1]
  · change S.b 0+T.b 0=0
    simp [hS.2,hT.2]

theorem Seed.smooth_add {n : ℕ} {S T : Seed} (hS : S.Smooth n) (hT : T.Smooth n) : (S+T).Smooth n :=
  ⟨hS.1.add hT.1,hS.2.1.add hT.2.1,hS.2.2.1.add hT.2.2.1,hS.2.2.2.add hT.2.2.2⟩

def stretch (L : ℝ) : CollarPlane →L[ℝ] CollarPlane :=
  (L • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem stretch_apply (L : ℝ) (x : CollarPlane) : stretch L x = (L*x.1,x.2) := rfl

def longStretch (L : ℝ) : ℝ →L[ℝ] ℝ := L • ContinuousLinearMap.id ℝ ℝ

@[simp] theorem longStretch_apply (L x : ℝ) : longStretch L x = L*x := rfl

def driftLong (L : ℝ) : (CollarPlane × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ CollarPlane ℝ) +
    L⁻¹ • ContinuousLinearMap.snd ℝ CollarPlane ℝ

@[simp] theorem driftLong_apply (L : ℝ) (z : CollarPlane × ℝ) :
    driftLong L z = z.1.1 + L⁻¹*z.2 := rfl

theorem driftLong_norm_le {L : ℝ} (hL : 1 ≤ L) : ‖driftLong L‖ ≤ 2 := by
  apply (norm_add_le _ _).trans
  rw [show (2:ℝ)=1+1 by norm_num]
  apply add_le_add
  · apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact mul_le_one₀ (collar_fst_norm_le ℝ ℝ) (norm_nonneg _) (collar_fst_norm_le CollarPlane ℝ)
  · apply (ContinuousLinearMap.opNorm_smul_le _ _).trans
    apply mul_le_one₀
    · rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hL))]
      exact inv_le_one_of_one_le₀ hL
    · exact norm_nonneg _
    · exact collar_snd_norm_le CollarPlane ℝ

-- All the arguments below are normalized by `s = L*S`. The displacement `u`
-- itself is measured in the original longitudinal coordinate.
def collarMovedT (S Δ : Seed) (L : ℝ) (z : CollarPlane × ℝ) : ℝ :=
  z.1.2 + Δ.b (L*z.1.1) - (S.b (L*z.1.1+z.2)-S.b (L*z.1.1))

def collarBDiff (S : Seed) (L : ℝ) (z : CollarPlane × ℝ) : ℝ :=
  S.b (L*z.1.1+z.2) - S.b (L*z.1.1)

def collarHDiff (S Δ : Seed) (L : ℝ) (z : CollarPlane × ℝ) : ℝ :=
  (S.map (L*z.1.1+z.2,collarMovedT S Δ L z)).1 -
    (S.map (L*z.1.1,z.1.2+Δ.b (L*z.1.1))).1

def collarResidual (S Δ : Seed) (L : ℝ) (x : CollarPlane) : ℝ :=
  let s := L*x.1
  let t := x.2
  Δ.a s + Δ.d s*t + Δ.v s*t^2/2 -
    (S.d s + S.v s*t)*Δ.b s - S.v s*(Δ.b s)^2/2

def collarEquation (S Δ : Seed) (L : ℝ) (z : CollarPlane × ℝ) : ℝ :=
  collarHDiff S Δ L z - collarResidual S Δ L z.1

theorem collarEquivalent {S Δ : Seed} {L : ℝ} (x : CollarPlane) (u : ℝ) :
    collarEquation S Δ L (x,u)=0 ↔
      S.map (L*x.1+u,collarMovedT S Δ L (x,u)) = (S+Δ).map (stretch L x) := by
  constructor
  · intro he
    apply Prod.ext
    · simp only [collarEquation, sub_eq_zero] at he
      simp only [collarHDiff, collarResidual, Seed.map] at he
      simp only [Seed.map, stretch_apply]
      change _ = (S.a (L*x.1)+Δ.a (L*x.1)) + (S.d (L*x.1)+Δ.d (L*x.1))*x.2 +
        (S.v (L*x.1)+Δ.v (L*x.1))*x.2^2/2
      linarith only [he]
    · simp only [Seed.map, collarMovedT, stretch_apply]
      change S.b (L*x.1+u)+(x.2+Δ.b (L*x.1)-(S.b (L*x.1+u)-S.b (L*x.1))) =
        (S.b (L*x.1)+Δ.b (L*x.1))+x.2
      ring
  · intro he
    have hy := congrArg Prod.fst he
    simp only [Seed.map, stretch_apply] at hy
    simp only [collarEquation, collarHDiff, collarResidual, Seed.map]
    change _ = 0
    change _ = (S.a (L*x.1)+Δ.a (L*x.1))+(S.d (L*x.1)+Δ.d (L*x.1))*x.2 +
      (S.v (L*x.1)+Δ.v (L*x.1))*x.2^2/2 at hy
    linarith only [hy]

theorem collarMovedT_zero {S Δ : Seed} {L : ℝ} (hΔ : Δ.Centered) :
    collarMovedT S Δ L 0 = 0 := by simp [collarMovedT,hΔ.2]

theorem collarEquation_zero {S Δ : Seed} {L : ℝ} (hΔ : Δ.Centered) :
    collarEquation S Δ L 0 = 0 := by simp [collarEquation,collarHDiff,collarMovedT,collarResidual,hΔ.1,hΔ.2]

theorem collarBDiff_plane_zero (S : Seed) (L : ℝ) (x : CollarPlane) : collarBDiff S L (x,0)=0 := by
  simp [collarBDiff]

theorem collarHDiff_plane_zero (S Δ : Seed) (L : ℝ) (x : CollarPlane) : collarHDiff S Δ L (x,0)=0 := by
  simp [collarHDiff,collarMovedT]

private theorem collar_smooth_at_drift {N : ℕ} {S Δ : Seed} {L : ℝ}
    (hS : S.Smooth N) (hΔ : Δ.Smooth N) :
    ContDiffAt ℝ N (collarMovedT S Δ L) 0 ∧ ContDiffAt ℝ N (collarBDiff S L) 0 ∧
    ContDiffAt ℝ N (collarHDiff S Δ L) 0 ∧ ContDiffAt ℝ N (collarResidual S Δ L) 0 := by
  have hLong : ContDiffAt ℝ N (fun z : CollarPlane × ℝ => L*z.1.1) 0 :=
    contDiffAt_const.mul contDiffAt_fst.fst
  have hLong' : ContDiffAt ℝ N (fun z : CollarPlane × ℝ => L*z.1.1+z.2) 0 := hLong.add contDiffAt_snd
  have hTrans : ContDiffAt ℝ N (fun z : CollarPlane × ℝ => z.1.2) 0 := contDiffAt_fst.snd
  have hLongp : ContDiffAt ℝ N (fun x : CollarPlane => L*x.1) 0 := contDiffAt_const.mul contDiffAt_fst
  have hsa : ContDiffAt ℝ N S.a (L*(0 : CollarPlane × ℝ).1.1) := by simpa using hS.1
  have hsb : ContDiffAt ℝ N S.b (L*(0 : CollarPlane × ℝ).1.1) := by simpa using hS.2.1
  have hsd : ContDiffAt ℝ N S.d (L*(0 : CollarPlane × ℝ).1.1) := by simpa using hS.2.2.1
  have hsv : ContDiffAt ℝ N S.v (L*(0 : CollarPlane × ℝ).1.1) := by simpa using hS.2.2.2
  have hsa' : ContDiffAt ℝ N S.a (L*(0 : CollarPlane × ℝ).1.1+(0 : CollarPlane × ℝ).2) := by simpa using hS.1
  have hsb' : ContDiffAt ℝ N S.b (L*(0 : CollarPlane × ℝ).1.1+(0 : CollarPlane × ℝ).2) := by simpa using hS.2.1
  have hsd' : ContDiffAt ℝ N S.d (L*(0 : CollarPlane × ℝ).1.1+(0 : CollarPlane × ℝ).2) := by simpa using hS.2.2.1
  have hsv' : ContDiffAt ℝ N S.v (L*(0 : CollarPlane × ℝ).1.1+(0 : CollarPlane × ℝ).2) := by simpa using hS.2.2.2
  have hdb' : ContDiffAt ℝ N Δ.b (L*(0 : CollarPlane × ℝ).1.1) := by simpa using hΔ.2.1
  have lift (f : ℝ → ℝ) (hf : ContDiffAt ℝ N f 0) :
      ContDiffAt ℝ N (fun z : CollarPlane×ℝ => f (L*z.1.1)) 0 := by
    exact (ContDiffAt.comp_contDiffWithinAt_of_eq 0 hf hLong.contDiffWithinAt (by simp)).contDiffAt
      (show (Set.univ : Set (CollarPlane×ℝ)) ∈ 𝓝 0 from univ_mem)
  have lift' (f : ℝ → ℝ) (hf : ContDiffAt ℝ N f 0) :
      ContDiffAt ℝ N (fun z : CollarPlane×ℝ => f (L*z.1.1+z.2)) 0 := by
    exact (ContDiffAt.comp_contDiffWithinAt_of_eq 0 hf hLong'.contDiffWithinAt (by simp)).contDiffAt
      (show (Set.univ : Set (CollarPlane×ℝ)) ∈ 𝓝 0 from univ_mem)
  have hB : ContDiffAt ℝ N (collarBDiff S L) 0 := (lift' _ hS.2.1).sub (lift _ hS.2.1)
  have ht : ContDiffAt ℝ N (fun z : CollarPlane × ℝ => z.1.2 + Δ.b (L*z.1.1)) 0 := hTrans.add (lift _ hΔ.2.1)
  have ht' : ContDiffAt ℝ N (collarMovedT S Δ L) 0 := ht.sub hB
  refine ⟨ht',hB,?_,?_⟩
  · exact (((lift' _ hS.1).add ((lift' _ hS.2.2.1).mul ht')).add
      (((lift' _ hS.2.2.2).mul (ht'.pow 2)).div_const 2)).sub
      (((lift _ hS.1).add ((lift _ hS.2.2.1).mul ht)).add
        (((lift _ hS.2.2.2).mul (ht.pow 2)).div_const 2))
  · have liftp (g : ℝ → ℝ) (hg : ContDiffAt ℝ N g 0) :
        ContDiffAt ℝ N (fun x : CollarPlane => g (L*x.1)) 0 := by
      exact (ContDiffAt.comp_contDiffWithinAt_of_eq 0 hg hLongp.contDiffWithinAt (by simp)).contDiffAt
        (show (Set.univ : Set CollarPlane) ∈ 𝓝 0 from univ_mem)
    have ha := liftp _ hΔ.1
    have hb := liftp _ hΔ.2.1
    have hd := liftp _ hΔ.2.2.1
    have hv := liftp _ hΔ.2.2.2
    have hD := liftp _ hS.2.2.1
    have hV := liftp _ hS.2.2.2
    exact (((ha.add (hd.mul contDiffAt_snd)).add ((hv.mul (contDiffAt_snd.pow 2)).div_const 2)).sub
      ((hD.add (hV.mul contDiffAt_snd)).mul hb)).sub ((hV.mul (hb.pow 2)).div_const 2)

theorem collarMovedT_smooth {N : ℕ} {S Δ : Seed} {L : ℝ}
    (hS : S.Smooth N) (hΔ : Δ.Smooth N) : ContDiffAt ℝ N (collarMovedT S Δ L) 0 :=
  (collar_smooth_at_drift hS hΔ).1

theorem collarBDiff_smooth {N : ℕ} {S : Seed} {L : ℝ} (hS : S.Smooth N) :
    ContDiffAt ℝ N (collarBDiff S L) 0 := by
  let z : Seed := ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩
  exact (collar_smooth_at_drift (L:=L) hS (Δ:=z) ⟨contDiffAt_const,contDiffAt_const,contDiffAt_const,contDiffAt_const⟩).2.1

theorem collarHDiff_smooth {N : ℕ} {S Δ : Seed} {L : ℝ}
    (hS : S.Smooth N) (hΔ : Δ.Smooth N) : ContDiffAt ℝ N (collarHDiff S Δ L) 0 :=
  (collar_smooth_at_drift hS hΔ).2.2.1

theorem collarResidual_smooth {N : ℕ} {S Δ : Seed} {L : ℝ}
    (hS : S.Smooth N) (hΔ : Δ.Smooth N) : ContDiffAt ℝ N (collarResidual S Δ L) 0 :=
  (collar_smooth_at_drift hS hΔ).2.2.2

theorem collarEquation_smooth {N : ℕ} {S Δ : Seed} {L : ℝ}
    (hS : S.Smooth N) (hΔ : Δ.Smooth N) : ContDiffAt ℝ N (collarEquation S Δ L) 0 := by
  have p : ContDiffAt ℝ N (collarResidual S Δ L) ((0 : CollarPlane×ℝ).1) := collarResidual_smooth hS hΔ
  exact (collarHDiff_smooth hS hΔ).sub (p.comp 0 contDiffAt_fst)

private theorem slice_deriv {h : CollarPlane×ℝ → ℝ} {z : CollarPlane×ℝ}
    (hh : DifferentiableAt ℝ h z) :
    HasDerivAt (fun u : ℝ => h (z.1,u)) (partialU h z) z.2 := by
  have hi : HasFDerivAt (fun u : ℝ => (z.1,u)) (ContinuousLinearMap.inr ℝ CollarPlane ℝ) z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have he : HasFDerivAt h (fderiv ℝ h z) (z.1,z.2) := hh.hasFDerivAt
  exact (he.comp z.2 hi).hasDerivAt

private theorem collar_smooth_eventually {N : ℕ} {S : Seed} (hS : S.Smooth (N+1)) :
    ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ S.a s ∧ DifferentiableAt ℝ S.b s ∧
      DifferentiableAt ℝ S.d s ∧ DifferentiableAt ℝ S.v s := by
  have hx : (↑(N+1) : WithTop ℕ∞) ≠ ∞ := fun h => ENat.coe_ne_top _ (WithTop.coe_eq_coe.mp h)
  have hN : 1 ≤ (↑(N+1) : WithTop ℕ∞) := by exact_mod_cast Nat.succ_pos N
  filter_upwards [hS.1.eventually hx,hS.2.1.eventually hx,hS.2.2.1.eventually hx,hS.2.2.2.eventually hx]
    with x ha hb hd hv
  exact ⟨ha.differentiableAt hN,hb.differentiableAt hN,hd.differentiableAt hN,hv.differentiableAt hN⟩

theorem collarBDiff_partial {N : ℕ} {S : Seed} {L : ℝ} (hS : S.Smooth (N+1)) :
    partialU (collarBDiff S L) =ᶠ[𝓝 (0:CollarPlane×ℝ)]
      fun z => deriv S.b (L*z.1.1+z.2) := by
  have hLong : ContinuousAt (fun z : CollarPlane×ℝ => L*z.1.1+z.2) 0 :=
    (continuousAt_const.mul (continuous_fst.comp continuous_fst).continuousAt).add continuous_snd.continuousAt
  have hLong₀ : (fun z : CollarPlane×ℝ => L*z.1.1+z.2) 0 = 0 := by simp
  have hbd := collar_smooth_eventually hS
  rw [← hLong₀] at hbd
  have hN : 1 ≤ (↑(N+1) : WithTop ℕ∞) := by exact_mod_cast Nat.succ_pos N
  have hx : (↑(N+1) : WithTop ℕ∞) ≠ ∞ := fun h => ENat.coe_ne_top _ (WithTop.coe_eq_coe.mp h)
  filter_upwards [hLong.eventually hbd, (collarBDiff_smooth (L:=L) hS).eventually hx] with z hz hz'
  let a := L*z.1.1
  have hi : HasDerivAt (fun u : ℝ => a+u) 1 z.2 := (hasDerivAt_id' z.2).const_add a
  have hb := hz.2.1.hasDerivAt.comp z.2 hi
  exact (slice_deriv (hz'.differentiableAt hN)).unique (by
    simpa [collarBDiff,a] using hb.sub_const (S.b a))

theorem collarHDiff_partial {N : ℕ} {S Δ : Seed} {L : ℝ}
    (hS : S.Smooth (N+1)) (hΔ : Δ.Smooth (N+1)) :
    partialU (collarHDiff S Δ L) =ᶠ[𝓝 (0:CollarPlane×ℝ)]
      fun z => S.jac (L*z.1.1+z.2,collarMovedT S Δ L z) := by
  have hLong : ContinuousAt (fun z : CollarPlane×ℝ => L*z.1.1+z.2) 0 :=
    (continuousAt_const.mul (continuous_fst.comp continuous_fst).continuousAt).add continuous_snd.continuousAt
  have hLong₀ : (fun z : CollarPlane×ℝ => L*z.1.1+z.2) 0 = 0 := by simp
  have hder := collar_smooth_eventually hS
  rw [← hLong₀] at hder
  have hN : 1 ≤ (↑(N+1) : WithTop ℕ∞) := by exact_mod_cast Nat.succ_pos N
  have hx : (↑(N+1) : WithTop ℕ∞) ≠ ∞ := fun h => ENat.coe_ne_top _ (WithTop.coe_eq_coe.mp h)
  filter_upwards [hLong.eventually hder, (collarHDiff_smooth (L:=L) hS hΔ).eventually hx] with z hz hz'
  let a := L*z.1.1
  let d := z.1.2 + Δ.b a + S.b a
  let b : ℝ → ℝ := fun u => d - S.b (a+u)
  have hi : HasDerivAt (fun u : ℝ => a+u) 1 z.2 := (hasDerivAt_id' z.2).const_add a
  have hsA : HasDerivAt (fun u : ℝ => S.a (a+u)) (deriv S.a (a+z.2)) z.2 := by
    simpa [a,Function.comp_def] using hz.1.hasDerivAt.comp z.2 hi
  have hsB : HasDerivAt (fun u : ℝ => S.b (a+u)) (deriv S.b (a+z.2)) z.2 := by
    simpa [a,Function.comp_def] using hz.2.1.hasDerivAt.comp z.2 hi
  have hsD : HasDerivAt (fun u : ℝ => S.d (a+u)) (deriv S.d (a+z.2)) z.2 := by
    simpa [a,Function.comp_def] using hz.2.2.1.hasDerivAt.comp z.2 hi
  have hsV : HasDerivAt (fun u : ℝ => S.v (a+u)) (deriv S.v (a+z.2)) z.2 := by
    simpa [a,Function.comp_def] using hz.2.2.2.hasDerivAt.comp z.2 hi
  have hsT : HasDerivAt b (-deriv S.b (a+z.2)) z.2 := hsB.const_sub d
  have hfull := (hsA.add (hsD.mul hsT)).add ((hsV.mul (hsT.pow 2)).div_const 2)
  have hfull' := hfull.sub_const (S.map (a,z.1.2+Δ.b a)).1
  have harg : ∀ u, b u = collarMovedT S Δ L (z.1,u) := by
    intro u
    simp only [b,d,a,collarMovedT]
    ring
  have hm : b z.2=collarMovedT S Δ L z := harg z.2
  have heq : (fun u => S.a (a+u)+S.d (a+u)*b u+S.v (a+u)*(b u)^2/2 -
      (S.map (a,z.1.2+Δ.b a)).1) = (fun u => collarHDiff S Δ L (z.1,u)) := by
    ext u
    simp [a,harg,collarHDiff,Seed.map]
  rw [heq] at hfull'
  have hcomp := (slice_deriv (hz'.differentiableAt hN)).unique hfull'
  rw [hcomp,hm]
  simp only [Seed.jac]
  ring

theorem collarEquation_pivot {N : ℕ} {S Δ : Seed} {L : ℝ}
    (hS : S.Smooth (N+1)) (hΔ : Δ.Smooth (N+1)) (hΔ₀ : Δ.Centered) :
    partialU (collarEquation S Δ L) 0 = S.jac 0 := by
  have hN : 1 ≤ (↑(N+1) : WithTop ℕ∞) := by exact_mod_cast Nat.succ_pos N
  have heq := slice_deriv ((collarEquation_smooth (L:=L) hS hΔ).differentiableAt hN)
  have hhd := slice_deriv ((collarHDiff_smooth (L:=L) hS hΔ).differentiableAt hN)
  have he : partialU (collarEquation S Δ L) 0 = partialU (collarHDiff S Δ L) 0 :=
    heq.unique (hhd.sub_const (collarResidual S Δ L 0))
  rw [he]
  simpa [collarMovedT_zero hΔ₀] using (collarHDiff_partial (L:=L) hS hΔ).eq_of_nhds

def firstCoordinate (L : ℝ) : CollarPlane →L[ℝ] ℝ := L • ContinuousLinearMap.fst ℝ ℝ ℝ

@[simp] theorem firstCoordinate_apply (L : ℝ) (x : CollarPlane) : firstCoordinate L x = L*x.1 := rfl

private theorem deriv_smooth {N : ℕ} {f : ℝ → ℝ} (h : ContDiffAt ℝ (↑N+1) f 0) :
    ContDiffAt ℝ N (deriv f) 0 :=
  (ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).contDiff.contDiffAt.comp 0
    (h.fderiv_right (m:=N) le_rfl)

theorem seed_deriv_normalized {N : ℕ} {A : ℝ → ℝ} {L M : ℝ}
    (hL : 1 ≤ L) (ha : ∀ i ≤ N, |iteratedDeriv (i+1) A 0| * L^i ≤ M)
    (hs : ContDiffAt ℝ (↑N+1) A 0) : JetLE N (deriv A ∘ longStretch L) 0 M := by
  intro i hi
  have hds : ContDiffAt ℝ N (deriv A) (longStretch L 0) := by
    simpa only [map_zero] using deriv_smooth hs
  rw [linear_pre_iterated (longStretch L) hds hi, map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ← iteratedDeriv_succ', Real.norm_eq_abs]
  have hlin : ‖longStretch L‖ ≤ L := by
    unfold longStretch
    apply (ContinuousLinearMap.opNorm_smul_le _ _).trans
    rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hL)]
    exact mul_le_of_le_one_right (zero_le_one.trans hL) ContinuousLinearMap.norm_id_le
  exact (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ (norm_nonneg _) hlin i)
    (abs_nonneg _)).trans (ha i hi)

def collarPrepared (N : ℕ) (S : Seed) (L M : ℝ) : Prop :=
  (∀ i ≤ N, |iteratedDeriv (i+1) S.b 0| * L^i ≤ M) ∧
  JetLE (N+1) (S.d ∘ longStretch L) 0 (M*L) ∧
  JetLE (N+1) (S.v ∘ longStretch L) 0 M ∧
  JetLE N (fun x : CollarPlane => (S.jac (stretch L x))⁻¹) 0 M

def collarPerturbation (N : ℕ) (Δ : Seed) (L c : ℝ) : Prop :=
  JetLE (N+1) (Δ.a ∘ longStretch L) 0 c ∧
  JetLE (N+1) (Δ.b ∘ longStretch L) 0 (c/L) ∧
  JetLE (N+1) (Δ.d ∘ longStretch L) 0 c ∧
  JetLE (N+1) (Δ.v ∘ longStretch L) 0 c

private theorem comp_stretch_zero {N : ℕ} {f : CollarPlane → ℝ} {L : ℝ}
    (hf : ContDiffAt ℝ N f 0) : ContDiffAt ℝ N (f ∘ stretch L) 0 := by
  have h : ContDiffAt ℝ N f (stretch L 0) := by simpa only [map_zero]
  exact h.comp 0 (stretch L).contDiff.contDiffAt

theorem jac_smooth {N : ℕ} {S : Seed} (hS : S.Smooth (N+1)) : ContDiffAt ℝ N S.jac 0 := by
  have lift (f : ℝ→ℝ) (hf : ContDiffAt ℝ N f 0) :
      ContDiffAt ℝ N (fun x : CollarPlane => f x.1) 0 := hf.comp 0 contDiffAt_fst
  have hsN : (N : WithTop ℕ∞) ≤ (↑(N+1) : WithTop ℕ∞) := coe_order_le (Nat.le_succ _)
  have hsa := lift _ (deriv_smooth (by simpa [Nat.cast_add] using hS.1))
  have hsb := lift _ (deriv_smooth (by simpa [Nat.cast_add] using hS.2.1))
  have hsd := lift _ (deriv_smooth (by simpa [Nat.cast_add] using hS.2.2.1))
  have hsv := lift _ (deriv_smooth (by simpa [Nat.cast_add] using hS.2.2.2))
  have hd := lift _ (hS.2.2.1.of_le hsN)
  have hv := lift _ (hS.2.2.2.of_le hsN)
  exact ((hsa.sub (hd.mul hsb)).add ((hsd.sub (hv.mul hsb)).mul contDiffAt_snd)).add
    ((hsv.mul (contDiffAt_snd.pow 2)).div_const 2)

theorem collarPrepared.lower {N q : ℕ} {S : Seed} {L M : ℝ}
    (h : collarPrepared N S L M) (hq : q ≤ N) : collarPrepared q S L M :=
  ⟨fun i hi => h.1 i (hi.trans hq), h.2.1.lower (Nat.succ_le_succ hq),
    h.2.2.1.lower (Nat.succ_le_succ hq), h.2.2.2.lower hq⟩

theorem collar_jac_bound {N : ℕ} {S : Seed} {L M : ℝ}
    (hM : 1 ≤ M) (hJ₀ : S.jac 0 ≠ 0) (hJ : |S.jac 0| ≤ M)
    (hs : S.Smooth (N+1)) (hp : collarPrepared N S L M) :
    JetLE N (S.jac ∘ stretch L) 0 (partitionBound N * (N.factorial*M^(N+1)) * M^N) := by
  let r : CollarPlane → ℝ := fun x => (S.jac (stretch L x))⁻¹
  have hf : ContDiffAt ℝ N (S.jac ∘ stretch L) 0 := comp_stretch_zero (jac_smooth hs)
  have h0 : (S.jac ∘ stretch L) 0 ≠ 0 := by simpa using hJ₀
  have hr := hf.inv h0
  have hr0 : r 0 ≠ 0 := by simpa [r] using hJ₀
  have hri : |(r 0)⁻¹| ≤ M := by simpa [r] using hJ
  simpa [r] using hp.2.2.2.inv hr hM hM hr0 hri

private theorem normalized_smooth {N : ℕ} {f : ℝ→ℝ} {L : ℝ}
    (hf : ContDiffAt ℝ N f 0) : ContDiffAt ℝ N (f ∘ longStretch L) 0 := by
  have h : ContDiffAt ℝ N f (longStretch L 0) := by simpa using hf
  exact h.comp 0 (longStretch L).contDiff.contDiffAt

private theorem sndJet {N : ℕ} : JetLE N (Prod.snd : CollarPlane → ℝ) 0 1 :=
  JetLE.linear (A:=ContinuousLinearMap.snd ℝ ℝ ℝ) (collar_snd_norm_le ℝ ℝ)

private theorem liftJet {N : ℕ} {f : ℝ → ℝ} {L M : ℝ}
    (hf : ContDiffAt ℝ N f 0) (hj : JetLE N (f ∘ longStretch L) 0 M) :
    JetLE N (fun x : CollarPlane => f (L*x.1)) 0 M := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hs : ContDiffAt ℝ N (f ∘ longStretch L) (A 0) := by simpa only [map_zero] using normalized_smooth (L:=L) hf
  have hJ : JetLE N (f ∘ longStretch L) (A 0) M := by simpa only [map_zero] using hj
  exact JetLE.pre A hs hJ (collar_fst_norm_le ℝ ℝ)

private theorem liftJet_smooth {N : ℕ} {f : ℝ → ℝ} {L : ℝ} (hf : ContDiffAt ℝ N f 0) :
    ContDiffAt ℝ N (fun x : CollarPlane => f (L*x.1)) 0 := by
  have hs : ContDiffAt ℝ N (f ∘ longStretch L) ((0:CollarPlane).1) := normalized_smooth hf
  exact hs.comp 0 contDiffAt_fst

theorem collar_residual_bound {N : ℕ} {S Δ : Seed} {L M c : ℝ}
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (hs : S.Smooth (N+1)) (hd : Δ.Smooth (N+1))
    (hp : collarPrepared N S L M) (hδ : collarPerturbation N Δ L c) :
    JetLE (N+1) (collarResidual S Δ L) 0 ((1 + (2:ℝ)^(N+1))^3 * M * (5*c)) := by
  let q : ℝ := (2:ℝ)^(N+1)
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hML : 0 ≤ M*L := by positivity
  have hcL : 0 ≤ c/L := by positivity
  have hc' : c/L ≤ c := div_le_self hc hL
  have hcs : c/L ≤ 1 := hc'.trans hc₁
  let t : CollarPlane → ℝ := Prod.snd
  let X (f : ℝ→ℝ) : CollarPlane → ℝ := fun x => f (L*x.1)
  have ht : JetLE (N+1) t 0 1 := sndJet
  have ht' : ContDiffAt ℝ (N+1:ℕ) t 0 := contDiffAt_snd
  have ht2 : JetLE (N+1) (fun x => (t x)^2) 0 q := by simpa [q,pow_two] using ht.mul ht' ht' ht
  have ha := liftJet hd.1 hδ.1
  have hb := liftJet hd.2.1 hδ.2.1
  have hd' := liftJet hd.2.2.1 hδ.2.2.1
  have hv := liftJet hd.2.2.2 hδ.2.2.2
  have d := liftJet hs.2.2.1 hp.2.1
  have v := liftJet hs.2.2.2 hp.2.2.1
  have has := liftJet_smooth (L:=L) hd.1
  have hbs := liftJet_smooth (L:=L) hd.2.1
  have hds := liftJet_smooth (L:=L) hd.2.2.1
  have hvs := liftJet_smooth (L:=L) hd.2.2.2
  have ds := liftJet_smooth (L:=L) hs.2.2.1
  have vs := liftJet_smooth (L:=L) hs.2.2.2
  have dd := hd'.mul hds ht' ht
  have vv := hv.mul hvs (ht'.pow 2) ht2
  have hm := (d.add ds (vs.mul ht') (v.mul vs ht' ht)).mul (ds.add (vs.mul ht')) hbs hb
  have hbb := hb.mul hbs hbs hb
  have hvbb := v.mul vs (hbs.mul hbs) hbb
  have half (f : CollarPlane → ℝ) (K : ℝ) (hK : 0 ≤ K)
      (hf : JetLE (N+1) f 0 K) (hfs : ContDiffAt ℝ (N+1:ℕ) f 0) :
      JetLE (N+1) (fun x => f x / 2) 0 K := by
    convert (hf.const_smul (1/2) hfs).mono (mul_le_of_le_one_left hK (by norm_num)) using 1
    ext x
    simp [div_eq_mul_inv, mul_comm]
  have vvt := half _ _ (by positivity) vv (hvs.mul (ht'.pow 2))
  have hvbbt := half _ _ (by positivity) hvbb (vs.mul (hbs.mul hbs))
  have hbnd := (((ha.add has (hds.mul ht') dd).add (has.add (hds.mul ht'))
      ((hvs.mul (ht'.pow 2)).div_const 2) vvt).sub
      ((has.add (hds.mul ht')).add ((hvs.mul (ht'.pow 2)).div_const 2))
      ((ds.add (vs.mul ht')).mul hbs) hm).sub
      (((has.add (hds.mul ht')).add ((hvs.mul (ht'.pow 2)).div_const 2)).sub
        ((ds.add (vs.mul ht')).mul hbs)) ((vs.mul (hbs.mul hbs)).div_const 2) hvbbt
  have hc_eq : collarResidual S Δ L =
      fun y => Δ.a (L*y.1) + Δ.d (L*y.1)*t y+Δ.v (L*y.1)*(t y)^2/2 -
        (S.d (L*y.1)+S.v (L*y.1)*t y)*Δ.b (L*y.1) -
        S.v (L*y.1)*(Δ.b (L*y.1)*Δ.b (L*y.1))/2 := by
    ext y
    simp [collarResidual,pow_two,t]
  rw [hc_eq]
  apply hbnd.mono
  change c+q*c*1+q*c*q+q*(M*L+q*M*1)*(c/L)+q*M*(q*(c/L)*(c/L)) ≤ (1+q)^3*M*(5*c)
  have hdivide : L*(c/L)=c := by field_simp
  have hA : q*(M*L+q*M*1)*(c/L) ≤ q*M*c + q^2*M*c := by
    calc
      _ = q*M*(L*(c/L))+q^2*M*(c/L) := by ring
      _ ≤ _ := by rw [hdivide]; gcongr
  have hB : q*M*(q*(c/L)*(c/L)) ≤ q^2*M*c := by
    calc
      _ = q^2*M*((c/L)*(c/L)) := by ring
      _ ≤ _ := by
        gcongr
        exact (mul_le_of_le_one_left hcL hcs).trans hc'
  have hC : c+q*c*1+q*c*q ≤ (1+q+q^2)*M*c := by
    calc
      _ = (1+q+q^2)*c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hM) hc
  have hD : 1+2*q+3*q^2 ≤ 5*(1+q)^3 := by
    have hq0 : 0 ≤ q := zero_le_one.trans hq
    nlinarith [sq_nonneg q, pow_nonneg hq0 3]
  calc
    _ ≤ (1+q+q^2)*M*c + (q*M*c+q^2*M*c) + q^2*M*c := by linarith
    _ = (1+2*q+3*q^2)*(M*c) := by ring
    _ ≤ 5*(1+q)^3*(M*c) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = _ := by ring

def collarBBound (N : ℕ) (M : ℝ) : ℝ :=
  (2:ℝ)^(N+1) * (partitionBound N * M * (2:ℝ)^N)

def collarTBound (N : ℕ) (M : ℝ) : ℝ := 2 + collarBBound N M

def collarEqBound (N : ℕ) (M : ℝ) : ℝ :=
  (2:ℝ)^(N+1) * (partitionBound N * (partitionBound N * (N.factorial * M^(N+1)) * M^N) *
    (2 + collarTBound N M)^N) + (1 + (2:ℝ)^(N+1))^3 * M * 5

theorem collarBBound_nonneg {N : ℕ} {M : ℝ} (hM : 1 ≤ M) : 0 ≤ collarBBound N M := by
  unfold collarBBound
  have hh := zero_le_one.trans (one_le_partitionBound N)
  positivity

theorem collarEqBound_one {N : ℕ} {M : ℝ} (hM : 1 ≤ M) : 1 ≤ collarEqBound N M := by
  unfold collarEqBound
  have hs : (1:ℝ) ≤ 1 + (2:ℝ)^(N+1) := le_add_of_nonneg_right (by positivity)
  have htb := collarBBound_nonneg (N:=N) hM
  have ht : 0 ≤ 2 + collarTBound N M := by unfold collarTBound; positivity
  have hh := zero_le_one.trans (one_le_partitionBound N)
  have hp : (1:ℝ) ≤ (1+(2:ℝ)^(N+1))^3*M*5 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) hM) (by norm_num)
  exact hp.trans (le_add_of_nonneg_left (by positivity))

theorem collar_BDiff_bound {N : ℕ} {S : Seed} {L M : ℝ} (hL : 1 ≤ L)
    (hs : S.Smooth (N+1)) (hb : ∀ i ≤ N, |iteratedDeriv (i+1) S.b 0| * L^i ≤ M) :
    JetLE (N+1) (collarBDiff S L) 0 (collarBBound N M) := by
  have hBs : ContDiffAt ℝ (↑N+1) (collarBDiff S L) 0 := by
    simpa [Nat.cast_add] using collarBDiff_smooth (L:=L) hs
  have hb' := (seed_deriv_normalized hL hb (by simpa [Nat.cast_add] using hs.2.1))
  have hbs : ContDiffAt ℝ N (deriv S.b ∘ longStretch L) ((driftLong L) 0) := by
    rw [map_zero]
    apply normalized_smooth
    exact deriv_smooth (by simpa [Nat.cast_add] using hs.2.1)
  have hlin := JetLE.linear (N:=N) (driftLong_norm_le hL)
  have ha := hlin.comp (driftLong L).contDiff.contDiffAt hbs (by simpa only [map_zero] using hb') (by norm_num)
  have hL₀ : L ≠ 0 := ne_of_gt (zero_lt_one.trans_le hL)
  have hfun : ((deriv S.b ∘ longStretch L) ∘ driftLong L) =
      fun z : CollarPlane×ℝ => deriv S.b (L*z.1.1+z.2) := by
    ext z : 1
    simp only [comp_apply, longStretch_apply, driftLong_apply]
    congr 1
    field_simp <;> ring
  rw [hfun] at ha
  exact vanishing_plane_jet hBs (collarBDiff_plane_zero S L)
    (ha.congr (collarBDiff_partial (L:=L) hs))

theorem collar_movedT_bound {N : ℕ} {S Δ : Seed} {L M c : ℝ} (hL : 1 ≤ L)
    (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hs : S.Smooth (N+1)) (hd : Δ.Smooth (N+1))
    (hp : collarPrepared N S L M) (hδ : collarPerturbation N Δ L c) :
    JetLE (N+1) (collarMovedT S Δ L) 0 (collarTBound N M) := by
  let π := ContinuousLinearMap.fst ℝ CollarPlane ℝ
  have ht : ContDiffAt ℝ (N+1:ℕ) (fun z : CollarPlane×ℝ => z.1.2) 0 := contDiffAt_fst.snd
  have hn : ‖π‖ ≤ 1 := collar_fst_norm_le CollarPlane ℝ
  have hjs : JetLE (N+1) (Prod.snd : CollarPlane→ℝ) (π 0) 1 := by simpa only [map_zero] using sndJet (N:=N+1)
  have htj : JetLE (N+1) (fun z : CollarPlane×ℝ => z.1.2) 0 1 :=
    JetLE.pre π contDiffAt_snd hjs hn
  have hds := liftJet_smooth (L:=L) hd.2.1
  have hdb' : JetLE (N+1) (fun x : CollarPlane => Δ.b (L*x.1)) (π 0) (c/L) := by
    simpa only [map_zero] using liftJet hd.2.1 hδ.2.1
  have hdb := JetLE.pre π (show ContDiffAt ℝ (N+1:ℕ) (fun x : CollarPlane => Δ.b (L*x.1)) (π 0) by
    simpa only [map_zero] using hds) hdb' hn
  have hdbs : ContDiffAt ℝ (N+1:ℕ) (fun z : CollarPlane×ℝ => Δ.b (L*z.1.1)) 0 :=
    (show ContDiffAt ℝ (N+1:ℕ) (fun x : CollarPlane => Δ.b (L*x.1)) (π 0) by
      simpa only [map_zero] using hds).comp 0 π.contDiff.contDiffAt
  have hb := collar_BDiff_bound hL hs hp.1
  have hbt := htj.add ht hdbs hdb
  exact ((hbt.sub (ht.add hdbs) (collarBDiff_smooth hs) hb).mono (by
    have hc' := (div_le_self hc hL).trans hc₁
    unfold collarTBound
    linarith))

theorem collar_equation_bound {N : ℕ} {S Δ : Seed} {L M c : ℝ}
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hJ₀ : S.jac 0 ≠ 0) (hJ : |S.jac 0| ≤ M)
    (hs : S.Smooth (N+1)) (hd : Δ.Smooth (N+1)) (hΔ₀ : Δ.Centered)
    (hp : collarPrepared N S L M) (hδ : collarPerturbation N Δ L c) :
    JetLE (N+1) (collarEquation S Δ L) 0 (collarEqBound N M) := by
  let p : CollarPlane×ℝ → CollarPlane := fun z => (driftLong L z,collarMovedT S Δ L z)
  have h0 : p 0=0 := by simp [p,collarMovedT_zero hΔ₀]
  have hsm : (N:WithTop ℕ∞) ≤ (↑(N+1) : WithTop ℕ∞) := coe_order_le (Nat.le_succ N)
  have ht := collar_movedT_bound hL hc hc₁ hs hd hp hδ
  have hts := collarMovedT_smooth (L:=L) hs hd
  have hps : ContDiffAt ℝ N p 0 := (driftLong L).contDiff.contDiffAt.prodMk (hts.of_le hsm)
  have htb := collarBBound_nonneg (N:=N) hM
  have hT0 : 0 ≤ collarTBound N M := by unfold collarTBound; positivity
  have hpj : JetLE N p 0 (2 + collarTBound N M) :=
    ((JetLE.linear (driftLong_norm_le hL)).mono (le_add_of_nonneg_right hT0)).prodMk
      (driftLong L).contDiff.contDiffAt (hts.of_le hsm)
      ((ht.lower (Nat.le_succ N)).mono (le_add_of_nonneg_left (by norm_num)))
  have hJj := collar_jac_bound hM hJ₀ hJ hs hp
  have hJs := comp_stretch_zero (L:=L) (jac_smooth hs)
  have hj := hpj.comp hps (h0 ▸ hJs) (h0 ▸ hJj) (by linarith)
  have hJactual : (S.jac ∘ stretch L) ∘ p =
      fun z : CollarPlane×ℝ => S.jac (L*z.1.1+z.2,collarMovedT S Δ L z) := by
    have hL₀ : L ≠ 0 := ne_of_gt (zero_lt_one.trans_le hL)
    ext z : 1
    simp only [p, comp_apply, stretch_apply, driftLong_apply]
    congr 2
    field_simp <;> ring
  rw [hJactual] at hj
  have hHs := collarHDiff_smooth (L:=L) hs hd
  have hH := vanishing_plane_jet (by simpa [Nat.cast_add] using hHs)
    (collarHDiff_plane_zero S Δ L) (hj.congr (collarHDiff_partial hs hd))
  let π := ContinuousLinearMap.fst ℝ CollarPlane ℝ
  have hrs := collarResidual_smooth (L:=L) hs hd
  have hrs' : ContDiffAt ℝ (N+1:ℕ) (collarResidual S Δ L) (π 0) := by simpa only [map_zero]
  have hr := JetLE.pre π hrs' (by simpa only [map_zero] using collar_residual_bound hL hM hc hc₁ hs hd hp hδ)
    (collar_fst_norm_le CollarPlane ℝ)
  have hR := hH.sub hHs (hrs'.comp 0 π.contDiff.contDiffAt) hr
  apply hR.mono
  unfold collarEqBound
  have hnon : 0 ≤ (1 + (2:ℝ)^(N+1))^3 * M := by positivity
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hnon) _

def collarDisplacementBound (N : ℕ) (M : ℝ) : ℝ :=
  implicitBound (M + collarEqBound N M) (N+1)

def collarVerticalBound (N : ℕ) (M : ℝ) : ℝ :=
  partitionBound (N+1) * collarTBound N M * (collarDisplacementBound N M)^(N+1)

/-- The actual centered comparison, in stretched input, including both the
unscaled longitudinal displacement and the new transverse coordinate. -/
theorem collar_displacement {N : ℕ} {S Δ : Seed} {L M c : ℝ}
    (hL : 1 ≤ L) (hM : 1 ≤ M) (hc : 0 ≤ c) (hc₁ : c ≤ 1) (hJ₀ : S.jac 0 ≠ 0) (hJ : |S.jac 0| ≤ M)
    (hs : S.Smooth (N+1)) (hd : Δ.Smooth (N+1)) (hΔ₀ : Δ.Centered)
    (hp : collarPrepared N S L M) (hδ : collarPerturbation N Δ L c) :
    ∃ u t : CollarPlane → ℝ,
      u 0=0 ∧ t 0=0 ∧ ContDiffAt ℝ (N+1:ℕ) u 0 ∧ ContDiffAt ℝ (N+1:ℕ) t 0 ∧
      JetLE (N+1) u 0 (collarDisplacementBound N M) ∧
      JetLE (N+1) t 0 (collarVerticalBound N M) ∧
      (∀ᶠ x in 𝓝 (0:CollarPlane), S.map (L*x.1+u x,t x) = (S+Δ).map (stretch L x)) := by
  have hB : 1 ≤ M + collarEqBound N M := hM.trans
    (le_add_of_nonneg_right (zero_le_one.trans (collarEqBound_one hM)))
  have hpiv := collarEquation_pivot (L:=L) hs hd hΔ₀
  have hpi : |(partialU (collarEquation S Δ L) 0)⁻¹| ≤ M + collarEqBound N M := by
    rw [hpiv]
    exact (by simpa only [Real.norm_eq_abs,map_zero] using hp.2.2.2.value : |(S.jac 0)⁻¹| ≤ M).trans
      (le_add_of_nonneg_right (zero_le_one.trans (collarEqBound_one hM)))
  have hEj := (collar_equation_bound hL hM hc hc₁ hJ₀ hJ hs hd hΔ₀ hp hδ).mono
    (le_add_of_nonneg_left (zero_le_one.trans hM))
  obtain ⟨u,hu,hus,huj,hz⟩ := exists_implicitJetBound (Nat.succ_pos N) hB
    (collarEquation_smooth hs hd) (collarEquation_zero hΔ₀) (hpiv.symm ▸ hJ₀) hpi hEj
  let p : CollarPlane → CollarPlane×ℝ := fun x => (x,u x)
  have hps : ContDiffAt ℝ (N+1:ℕ) p 0 := contDiffAt_id.prodMk hus
  have hp₀ : p 0 = 0 := by simp [p,hu]
  have hb : 1 ≤ implicitBound (M + collarEqBound N M) (N+1) := one_le_implicitBound hB _
  have hpj : JetLE (N+1) p 0 (collarDisplacementBound N M) :=
    (JetLE.linear (A := ContinuousLinearMap.id ℝ CollarPlane) (ContinuousLinearMap.norm_id_le.trans hb)).prodMk
      contDiffAt_id hus huj
  have ht := collar_movedT_bound hL hc hc₁ hs hd hp hδ
  have hts := collarMovedT_smooth (L:=L) hs hd
  exact ⟨u,collarMovedT S Δ L ∘ p,hu,by simp [hp₀,collarMovedT_zero hΔ₀],hus,
    (hp₀ ▸ hts).comp 0 hps,huj,hpj.comp hps (hp₀ ▸ hts) (hp₀ ▸ ht) hb,
    hz.mono fun x e => (collarEquivalent x (u x)).mp e⟩

end
end PaperI.CollarNet
