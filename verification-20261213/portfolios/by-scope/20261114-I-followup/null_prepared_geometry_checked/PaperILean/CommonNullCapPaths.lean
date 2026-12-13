import PaperILean.CommonNullLongCollar

/-! The original label reaches a padded cap through its actual local
characteristic, a contained seed segment, and a parabolic end segment. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.ParabolicCollar

noncomputable section

theorem local_cap_anchor_to_section {P m τ M δ Λ : ℝ} {K k Cf H so do' N C : ℕ}
    {ι : Type} [DecidableEq ι] {E A Ω : Set Plane} {d v : Plane → ℝ}
    {retained : Plane → Prop} {F : Plane → ℝ → ℝ} {labels : Finset ι}
    {rep : ι → Plane} {frame : Plane → Fin 6 → ℝ}
    (cap : PhaseCap P m τ Λ K k Cf H so do' N E Ω d v retained F labels rep)
    (hP : 2≤P) (hm : 1≤m) (hτ : 0<τ) (hτm : τ≤m) (hM : τ+6*m+1<M) (hδ : 0≤δ)
    (hSmall : P^C*δ*(2*m)≤Real.log 2) (hreg : ∀ q∈E,ContDiffAt ℝ 1 d q)
    (box : ∀ q∈A,CertifiedBox P δ M C Cf E d v frame q) (hΩ : Ω⊆A)
    {i : ι} (hp : rep i∈Ω) :
    IntrinsicReach E d (rep i) (horizontalSeed (midheight Ω) (project Ω F (rep i))) τ := by
  let p := rep i
  let x := box p (hΩ hp)
  let t := midheight Ω-p.2
  obtain ⟨y,hy₀,hy,_⟩ := x.signed_trajectory hP hm hδ hSmall x.mem_carrier (by linarith) x.buffer
  obtain ⟨hTime,hF₀,hSol⟩ := cap.time p hp
  have ht : t∈window τ := abs_le.mp (hTime.le.trans (by linarith))
  have hsub : window τ⊆window (2*m) := fun _ ht => abs_le.mp ((abs_le.mpr ht).trans (by linarith))
  have hY : DirectedSolution E d p.2 1 (-τ) τ y :=
    fun u hu => ⟨x.carrier_subset (hy _ (hsub hu)).1,(hy _ (hsub hu)).2.mono hsub⟩
  have hEq := signed_solution_unique hτ.le hreg hY hSol (hy₀.trans hF₀.symm) ht
  have hzero : point y p.2 0=p := by simp [point,hy₀]
  have hFinal : point y p.2 t = horizontalSeed (midheight Ω) (project Ω F p) := by
    apply Prod.ext
    · exact hEq
    · change p.2+(midheight Ω-p.2)=midheight Ω
      ring
  have hReach := signed_flow_reach (fun q hq => (x.small_rates q hq).1)
    (fun q hq => (x.small_rates q hq).2.2.1) (fun q hq => (x.small_rates q hq).2.2.2.2.2.2)
    hy (s:=0) (t:=t) (hsub (by simp [window]; linarith : (0:ℝ)∈window τ)) (hsub ht)
    (show |t-0|<τ by simpa only [sub_zero] using hTime.trans (by linarith))
  rw [hzero,hFinal] at hReach
  obtain ⟨T,hT,γ,hAC,h₀,h₁,_,hLen⟩ := hReach
  have hγ_mem (t : ℝ) (ht : t∈Icc 0 T) : γ t ∈ x.carrier := by
    apply reach_stays_in_box x.isOpen_carrier x.mem_carrier x.buffer
    have hSub : (∫⁻ u in Ioc 0 t, ENNReal.ofReal (coframeSpeed d γ u)) < ENNReal.ofReal M := by
      calc
        _ ≤ acLength d γ T := lintegral_mono_set (Ioc_subset_Ioc_right ht.2)
        _ < ENNReal.ofReal τ := hLen
        _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by linarith)
    have hr := intrinsicReach_of_subarc hAC (fun _ _ => mem_univ _) ⟨le_rfl,hT⟩ ht ht.1 hSub
    rwa [h₀] at hr
  exact ⟨T,hT,γ,hAC,h₀,h₁,fun u hu => x.carrier_subset (hγ_mem u hu),hLen⟩

theorem cap_section_and_end {E : Set Plane} {d v : Plane → ℝ}
    {a b z w L : ℝ} {p : Plane} {u s t τ : ℝ}
    (hReach : IntrinsicReach E d p (horizontalSeed z u) τ) (hτ : 0≤τ) (hτL : τ≤L)
    (hL : 1≤L) (hu : u∈Ioo a b) (hs : s∈Ioo a b) (hSeed : ∀ x∈Ioo a b,horizontalSeed z x∈E)
    (hLong : b-a≤L) (hw : 0<w) (hwL : w≤L) (ht : |t|<w)
    (hPatch : ∀ r∈Ioo (-w) w,parabolicEval (horizontalSeed z) d v (s,r)∈E)
    (hDef : ∀ r∈Ioo (-w) w,
      |d (horizontalSeed z s)+v (horizontalSeed z s)*r-d (parabolicEval (horizontalSeed z) d v (s,r))|≤1) :
    IntrinsicReach E d p (parabolicEval (horizontalSeed z) d v (s,t)) (6*L) := by
  have hdiff : |s-u|≤L := (abs_le.mpr ⟨by linarith [hu.2,hs.1],by linarith [hu.1,hs.2]⟩ : |s-u|≤b-a).trans hLong
  have hLine : IntrinsicReach E d (horizontalSeed z u) (horizontalSeed z s) (2*L) := by
    apply actual_horizontal_path (p:=horizontalSeed z u) (q:=horizontalSeed z s) rfl
    · change |s-u|<2*L
      linarith
    · intro r hr
      have h := convex_Ioo a b hu hs (by linarith [hr.2] : 0≤1-r) hr.1 (show (1-r)+r=1 by ring)
      apply hSeed
      convert h using 1
      simp [horizontal,horizontalSeed,smul_eq_mul]
      ring
  have ht' := collar_transverse_path (γ:=horizontalSeed z) hw ht hPatch hDef
    (show 2*|t|<3*L by linarith)
  have hS : 0≤2*L := by linarith
  have hU : 0≤3*L := by linarith
  exact ((hReach.trans hτ hS hLine).trans (add_nonneg hτ hS) hU ht').mono (by linarith)

end

end PaperI.CommonNullAssignment
