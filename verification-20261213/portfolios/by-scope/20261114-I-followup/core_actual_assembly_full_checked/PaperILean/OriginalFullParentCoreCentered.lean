import PaperILean.OriginalFullParentCoreRootBox
import PaperILean.OriginalNormalGraphSmooth

/-! Starting only from the four actual jet equations at a centered frame
and two conditioned pivots, construct the normalized model-box germs. -/

noncomputable section
namespace PaperI.FullParentCore
open Set Filter
open scoped Topology

theorem centered_mixed_identity {k : ℕ} (F : CoefficientSpace k) (n : ℕ) (c : (Fin 2 → ℝ) → ℝ)
    (hc : ContDiffAt ℝ 2 c 0) (hc₀ : c 0 = 0) (hcy : fderiv ℝ c 0 ![1,0] = 0)
    (hcz : fderiv ℝ c 0 ![0,1] = 0)
    (hroot : ∀ᶠ w in 𝓝 0, originalNormalPhase F n (originalNormalLift c w)=0) :
    normalSecondForm F n 0 ![0,0,1] ![0,1,0] =
      -fderiv ℝ (fderiv ℝ c) 0 ![0,1] ![1,0]*originalNormalPhase F (n+1) 0 := by
  have hx : originalNormalLift c 0 = 0 := by ext i; fin_cases i <;> simp [originalNormalLift,hc₀]
  have hy : originalNormalLiftLinear c 0 ![1,0] = ![0,1,0] := by rw [originalNormalLiftLinear_apply,hcy]; rfl
  have hz : originalNormalLiftLinear c 0 ![0,1] = ![0,0,1] := by rw [originalNormalLiftLinear_apply,hcz]; rfl
  have hG : ContDiffAt ℝ 2 (originalNormalPhase F n) (originalNormalLift c 0) :=
    (originalNormalPhase_contDiff F n 2).contDiffAt
  have h := originalNormal_root_second_identity (originalNormalPhase F n) c 0 ![1,0] ![0,1] hG hc hroot
  rw [hx,hy,hz,originalNormalPhase_dx,← normalSecondForm_eq_fderiv] at h
  linarith only [h]

theorem centered_model_box_germs {k : ℕ} (F : CoefficientSpace k) (n : ℕ)
    (h : originalNullFrameRows F n 0) (hκ : originalNormalPhase F (n+1) 0 ≠ 0)
    (hMixed : normalSecondForm F n 0 ![0,0,1] ![0,1,0] ≠ 0) :
    ∃ c d : OriginalRealNullParameters → ℝ, ContDiffAt ℝ 2 c 0 ∧ ContinuousAt d 0 ∧
      c 0 = 0 ∧ d 0 = 0 ∧ (∀ᶠ w in 𝓝 0, originalNormalPhase F n ![c w,w.1,w.2]=0) ∧
      (∀ᶠ w in 𝓝 0, originalNullRealDt (originalNullRealDt c) w +
        2*d w*originalNullRealDt (originalNullRealDs c) w +(d w)^2*originalNullRealDs (originalNullRealDs c) w=0) := by
  have hb : (![0, (0 : (Fin 2 → ℝ)) 0, (0 : (Fin 2 → ℝ)) 1] : PhysicalSpace) = 0 := by
    ext i; fin_cases i <;> simp
  have hb' : frameCenter (0 : Fin 6 → ℝ) = 0 := by ext i; fin_cases i <;> simp [frameCenter]
  have hD : fderiv ℝ (originalNormalPhase F n) 0 ![1,0,0] ≠ 0 := by rwa [originalNormalPhase_dx]
  obtain ⟨c,hc₀,hc,hroot,_⟩ := originalNormal_local_graph_of_order (originalNormalPhase F n) 0 (0 : Fin 2 → ℝ) 4
    (by norm_num) (by rw [hb]; exact (originalNormalPhase_contDiff F n 4).contDiffAt)
    (by rw [hb,← hb']; exact h.1) (by rwa [hb])
  have h24 : (2 : WithTop ℕ∞) ≤ 4 := by exact_mod_cast (by decide : (2:ℕ) ≤ 4)
  have hc₂ : ContDiffAt ℝ 2 c 0 := hc.of_le h24
  have hcyz := originalNullFrameRows_graph_iff F n c 0 0 0 0 hc₂ hroot (by
    have hh : originalNormalLift c 0 = 0 := by ext i; fin_cases i <;> simp [originalNormalLift,hc₀]
    rwa [hh])
  have hs : (![0,0,c 0,0,(0 : Fin 2 → ℝ) 0,(0 : Fin 2 → ℝ) 1] : Fin 6 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp [hc₀]
  rw [hs] at hcyz
  obtain ⟨hy,hz,hzz⟩ := hcyz.mp h
  have hmix := centered_mixed_identity F n c hc₂ hc₀ hy.symm hz.symm hroot
  have hmix' : fderiv ℝ (fderiv ℝ c) 0 ![0,1] ![1,0] ≠ 0 := by
    intro hzero
    apply hMixed
    simpa [hzero] using hmix
  let cp : OriginalRealNullParameters → ℝ := c ∘ coordinatePair.symm
  have hW0 : coordinatePair.symm (0 : OriginalRealNullParameters) = 0 := map_zero _
  have hcp : ContDiffAt ℝ 4 cp 0 := by
    exact (show ContDiffAt ℝ 4 c (coordinatePair.symm 0) by rwa [hW0]).comp 0
      coordinatePair.symm.toContinuousLinearMap.contDiff.contDiffAt
  have hRootp : ∀ᶠ w in 𝓝 (0 : OriginalRealNullParameters), originalNormalPhase F n ![cp w,w.1,w.2] = 0 := by
    have hCont : Tendsto (fun w : OriginalRealNullParameters => coordinatePair.symm w) (𝓝 0) (𝓝 0) := by
      rw [← hW0]
      exact coordinatePair.symm.continuous.continuousAt
    filter_upwards [hCont.eventually hroot] with w hw
    simpa [cp,coordinatePair_symm_eq] using hw
  have hPair : c = cp ∘ coordinatePair := by
    funext w
    change c w = c (coordinatePair.symm (coordinatePair w))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hc₀' : cp 0 = 0 := by
    change c (coordinatePair.symm 0) = 0
    rwa [hW0]
  have hcp₂ : ContDiffAt ℝ 2 cp 0 := hcp.of_le h24
  have hDD := coordinatePair_graph_second cp 0 (0,1) (0,1) hcp₂
  have hDY := coordinatePair_graph_second cp 0 (0,1) (1,0) hcp₂
  rw [hW0,← hPair,coordinatePair_symm_eq (0,1)] at hDD
  rw [hW0,← hPair,coordinatePair_symm_eq (0,1),coordinatePair_symm_eq (1,0)] at hDY
  have hProjection (u w : OriginalRealNullParameters) :
      fderiv ℝ (fun p => fderiv ℝ cp p w) 0 u = fderiv ℝ (fderiv ℝ cp) 0 u w := by
    have hdf := (hcp₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    simpa using originalNormal_clm_apply_fderiv (fderiv ℝ cp) (fun _ => w) 0 u hdf (differentiableAt_const _)
  have hzz' : originalNullRealDt (originalNullRealDt cp) 0 = 0 := by
    exact (hProjection (0,1) (0,1)).trans (hDD.symm.trans hzz)
  have hzy' : originalNullRealDt (originalNullRealDs cp) 0 ≠ 0 := by
    change fderiv ℝ (fun p => fderiv ℝ cp p (1,0)) 0 (0,1) ≠ 0
    rwa [hProjection,← hDY]
  let Q := fun p : OriginalRealNullParameters × ℝ => originalNullRealDt (originalNullRealDt cp) p.1+
    2*p.2*originalNullRealDt (originalNullRealDs cp) p.1 + p.2^2*originalNullRealDs (originalNullRealDs cp) p.1
  have hP (w u : OriginalRealNullParameters) : ContDiffAt ℝ 1 (fun p => fderiv ℝ (fun t => fderiv ℝ cp t w) p u) 0 := by
    have h34 : (3 : WithTop ℕ∞)+1 ≤ 4 := by exact_mod_cast (by decide : (3:ℕ)+1 ≤ 4)
    have h13 : (1 : WithTop ℕ∞)+1 ≤ 3 := by exact_mod_cast (by decide : (1:ℕ)+1 ≤ 3)
    have hC := (hcp.fderiv_right (m := 3) h34).clm_apply (contDiffAt_const (c := w))
    exact (hC.fderiv_right (m := 1) h13).clm_apply contDiffAt_const
  have hQ : ContDiffAt ℝ 1 Q (0,0) := by
    unfold Q
    let p₀ : OriginalRealNullParameters × ℝ := (0,0)
    have hs := (hP (0,1) (0,1)).comp p₀ contDiffAt_fst
    have hm := (hP (1,0) (0,1)).comp p₀ contDiffAt_fst
    have hy' := (hP (1,0) (1,0)).comp p₀ contDiffAt_fst
    have ht : ContDiffAt ℝ 1 Prod.snd p₀ := contDiffAt_snd
    have ht' : ContDiffAt ℝ 1 (fun p : OriginalRealNullParameters × ℝ => 2*p.2) p₀ := contDiffAt_const.mul ht
    exact (hs.add (ht'.mul hm)).add ((ht.pow 2).mul hy')
  have he : Q (0,0) = 0 := by simp [Q,hzz']
  let B := 2*originalNullRealDt (originalNullRealDs cp) 0
  have hB : B ≠ 0 := mul_ne_zero (by norm_num) hzy'
  have hLin : HasFDerivAt (fun s => Q (0,s)) (originalNormalScalarEquiv B hB).toContinuousLinearMap 0 := by
    have hd : HasDerivAt (fun s => Q (0,s)) B 0 := by
      have hp := ((hasDerivAt_id (0:ℝ)).pow 2).mul_const (originalNullRealDs (originalNullRealDs cp) 0)
      have h := ((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (originalNullRealDt (originalNullRealDs cp) 0)
      simpa [Q,B] using ((h.const_add (originalNullRealDt (originalNullRealDt cp) 0)).add hp)
    have hE : (originalNormalScalarEquiv B hB).toContinuousLinearMap =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) B := by
      apply ContinuousLinearMap.ext
      intro t
      change B*t=t*B
      ring
    rw [hE]
    exact hd.hasFDerivAt
  obtain ⟨d,hd0,hd,hslope,_⟩ := original_parameter_local_zero Q (0 : OriginalRealNullParameters) 0 1 le_rfl hQ he
    (originalNormalScalarEquiv B hB) hLin
  exact ⟨cp,d,hcp₂,hd.continuousAt,hc₀',hd0,hRootp,hslope⟩

end PaperI.FullParentCore
