import PaperILean.CommonNullCollarSeed

/-! Contained physical paths for the original band anchor, an actual flux
seed and a parabolic extension at a fixed seed parameter. -/

namespace PaperI.CommonNullAssignment

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps PaperI.ParabolicCollar

noncomputable section

theorem actual_horizontal_path {E : Set Plane} {d : Plane → ℝ} {p q : Plane} {R : ℝ}
    (he : p.2=q.2) (hR : |q.1-p.1|<R)
    (hE : ∀ t∈Icc 0 1, horizontal p (q.1-p.1) t ∈ E) :
    IntrinsicReach E d p q R := by
  let e := q.1-p.1
  let γ := horizontal p e
  have hder (t : ℝ) : HasDerivAt γ (e,0) t := by
    simpa [γ,horizontal] using
      (((hasDerivAt_id t).const_mul e).const_add p.1).prodMk (hasDerivAt_const t p.2)
  have hLip : LipschitzPath γ 1 := by
    refine ⟨⟨|e|,abs_nonneg e⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x _ y _
    simp only [γ,horizontal,Prod.dist_eq,dist_self,Real.dist_eq]
    rw [show p.1+e*x-(p.1+e*y)=e*(x-y) by ring,abs_mul,
      max_eq_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    rfl
  have hspeed (t : ℝ) : coframeSpeed d γ t=|e| := by simp [coframeSpeed,(hder t).deriv]
  refine ⟨1,zero_le_one,γ,lipschitz_acPath hLip,?_,?_,hE,?_⟩
  · simp [γ,horizontal]
  · ext <;> simp [γ,horizontal,e,he]
  · rw [show acLength d γ 1=ENNReal.ofReal |e| by
      simp [acLength,hspeed,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc]]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg e)).2 hR

theorem original_horizontal_bridge {a b : ℝ} {l r : ℝ → ℝ} {p : Plane} {d : Plane → ℝ} {R : ℝ}
    (hp : p ∈ graphCorridor a b l r) (hR : |corridorMid l r p.2-p.1|<R) :
    IntrinsicReach (graphCorridor a b l r) d p (corridorMid l r p.2,p.2) R := by
  apply actual_horizontal_path (p := p) (q := (corridorMid l r p.2,p.2)) rfl hR
  intro t ht
  have hm : corridorMid l r p.2 ∈ Ioo (l p.2) (r p.2) := by
    dsimp [corridorMid]
    exact ⟨by linarith [hp.2.1,hp.2.2],by linarith [hp.2.1,hp.2.2]⟩
  have hc := convex_Ioo (l p.2) (r p.2)
    (show p.1∈Ioo (l p.2) (r p.2) from hp.2) hm
    (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (show (1-t)+t = 1 by ring)
  refine ⟨hp.1,?_⟩
  convert hc using 1
  simp [horizontal,smul_eq_mul]
  ring

private theorem interval_path_of_speed {E : Set Plane} {d : Plane → ℝ}
    {lo hi u v C R : ℝ} {γ γ' : ℝ → Plane} (hu : u∈Ioo lo hi) (hv : v∈Ioo lo hi)
    (hmap : MapsTo γ (Ioo lo hi) E) (hγ : ∀ s∈Ioo lo hi, HasDerivAt γ (γ' s) s)
    (hγ' : ContinuousOn γ' (Ioo lo hi)) (hC : 0≤C) (hspeed : ∀ s∈Ioo lo hi, coframeSpeed d γ s≤C)
    (hR : C*|v-u|<R) : IntrinsicReach E d (γ u) (γ v) R := by
  have forward (x y : ℝ) (hx : x∈Ioo lo hi) (hy : y∈Ioo lo hi) (hxy : x≤y) (hr : C*(y-x)<R) :
      IntrinsicReach E d (γ x) (γ y) R := by
    let σ (t : ℝ) := γ (x+t)
    let T := y-x
    have hT : 0≤T := sub_nonneg.mpr hxy
    have hX (t : ℝ) (ht : t∈Icc 0 T) : x+t ∈ Ioo lo hi := by
      exact ⟨by dsimp [T] at ht; linarith [hx.1,ht.1],by dsimp [T] at ht; linarith [hy.2,ht.2]⟩
    have hd (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt σ (γ' (x+t)) t := by
      simpa only [σ,Function.comp_def,one_smul] using
        (hγ _ (hX t ht)).scomp t ((hasDerivAt_id t).const_add x)
    have hD : ContinuousOn (fun t => deriv σ t) (Icc 0 T) := by
      apply (hγ'.comp (continuous_const.add continuous_id).continuousOn hX).congr
      intro t ht
      exact (hd t ht).deriv
    let ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
    have hB₀ : 0≤max 0 B := le_max_left _ _
    have hLip : LipschitzPath σ T := by
      refine ⟨⟨max 0 B,hB₀⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
      intro s hs t ht
      exact Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hd t ht).differentiableAt)
        (fun y hy => (hB y hy).trans (le_max_right _ _)) (convex_Icc ..) ht hs
    have hSpeed (t : ℝ) (ht : t∈Icc 0 T) : coframeSpeed d σ t≤C := by
      rw [coframeSpeed,(hd t ht).deriv]
      have he := hspeed (x+t) (hX t ht)
      unfold coframeSpeed at he
      rw [(hγ _ (hX t ht)).deriv] at he
      exact he
    have hA : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T),
        ENNReal.ofReal (coframeSpeed d σ t) ≤ ENNReal.ofReal C := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ENNReal.ofReal_le_ofReal (hSpeed t ⟨ht.1.le,ht.2⟩)
    refine ⟨T,hT,σ,lipschitz_acPath hLip,?_,?_,fun t ht => hmap (hX t ht),?_⟩
    · simp [σ]
    · simp [σ,T,show x+(y-x)=y by ring]
    · unfold acLength
      apply (lintegral_mono_ae hA).trans_lt
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, ← ENNReal.ofReal_mul hC,sub_zero]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hC hT)).2 hr
  rcases le_total u v with h | h
  · exact forward u v hu hv h (by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hR)
  · exact (forward v u hv hu h (by rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hR)).symm

theorem transverse_seed_path {Γ : ℝ → ℝ} {d : Plane → ℝ} {a b : ℝ} {pos : Bool}
    (G : TransverseSeed Γ d a b pos) {E : Set Plane}
    (hmap : MapsTo G.point (Ioo 0 (flux (transverseResidual Γ d) a b)) E)
    (hΓ : ContDiffOn ℝ 1 Γ (Ioo a b))
    (hd : ContinuousOn (transverseResidual Γ d) (Ioo a b))
    (hsgn : ∀ z∈Ioo a b, residualSign (transverseResidual Γ d z) pos)
    {u v R : ℝ} (hu : u∈Ioo 0 (flux (transverseResidual Γ d) a b))
    (hv : v∈Ioo 0 (flux (transverseResidual Γ d) a b)) (hR : 2*|v-u|<R) :
    IntrinsicReach E d (G.point u) (G.point v) R := by
  let α := transverseResidual Γ d
  let e := G.clock.val
  let I := Ioo 0 (flux α a b)
  let γ' (t : ℝ) : Plane := (deriv Γ (e.symm t) / α (e.symm t),(α (e.symm t))⁻¹)
  have hZ : MapsTo e.symm I (Ioo a b) := by
    intro t ht
    have ht' : t∈e.target := by rw [show e.target = I from G.clock.property.2.1]; exact ht
    simpa only [e,G.clock.property.1] using e.map_target ht'
  have hrs : ContinuousOn e.symm I := by
    have h : ContinuousOn e.symm e.target := e.symm.continuousOn
    rwa [show e.target = I from G.clock.property.2.1] at h
  have hr := hd.comp hrs hZ
  have hn (t : ℝ) (ht : t∈I) : α (e.symm t) ≠ 0 := unit_flux_nonzero (hsgn _ (hZ ht))
  have hΓ' : ContinuousOn (deriv Γ) (Ioo a b) :=
    (hΓ.deriv_of_isOpen isOpen_Ioo (by norm_num : (0 : WithTop ℕ∞)+1≤1)).continuousOn
  have hγ' : ContinuousOn γ' I := ((hΓ'.comp hrs hZ).div hr hn).prodMk (hr.inv₀ hn)
  have hγ (t : ℝ) (ht : t∈I) : HasDerivAt G.point (γ' t) t := by
    simpa only [Prod.mk.eta] using (G.derivative t ht).1.prodMk (G.derivative t ht).2.1
  have hSpeed (t : ℝ) (ht : t∈I) : coframeSpeed d G.point t ≤ 2 := by
    rw [coframeSpeed,(hγ t ht).deriv]
    obtain ⟨_,_,he,hν⟩ := G.derivative t ht
    change (γ' t).1-d (G.point t)*(γ' t).2=1 at he
    rw [he,abs_one]
    change |(γ' t).2| ≤ 1 at hν
    linarith only [hν]
  exact interval_path_of_speed hu hv hmap hγ hγ' (by norm_num) hSpeed hR

/-- A vertical parameter line of the parabolic collar is an admitted path
of coframe length at most twice its transverse coordinate increment. -/
theorem collar_transverse_path {γ : ℝ → Plane} {d v : Plane → ℝ} {E : Set Plane}
    {s t w R : ℝ} (hw : 0 < w) (ht : |t| < w)
    (hin : ∀ t ∈ Ioo (-w) w, collarPoint γ d v ![s,t] ∈ E)
    (hdef : ∀ t ∈ Ioo (-w) w, |d (γ s)+v (γ s)*t-d (collarPoint γ d v ![s,t])| ≤ 1)
    (hR : 2*|t|<R) : IntrinsicReach E d (γ s) (collarPoint γ d v ![s,t]) R := by
  let σ (t : ℝ) := collarPoint γ d v ![s,t]
  let σ' (t : ℝ) : Plane := (d (γ s)+v (γ s)*t,1)
  have hd (r : ℝ) : HasDerivAt σ (σ' r) r := by
    have h1 := ((hasDerivAt_id r).const_mul (d (γ s))).const_add (γ s).1
    have h2 := (((hasDerivAt_id r).pow 2).const_mul (v (γ s))).div_const 2
    have h := (h1.add h2).prodMk ((hasDerivAt_id r).const_add (γ s).2)
    convert h using 1
    exact Prod.ext (by norm_num [σ',id]; ring) rfl
  have hC : Continuous σ' :=
    (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const
  have hspeed (r : ℝ) (hr : r∈Ioo (-w) w) : coframeSpeed d σ r ≤ 2 := by
    rw [coframeSpeed,(hd r).deriv]
    change |d (γ s)+v (γ s)*r-d (σ r)*1|+|(1:ℝ)|≤2
    rw [mul_one, abs_one]
    linarith only [hdef r hr]
  have hbase : σ 0 = γ s := by simp [σ,collarPoint,collarMap]
  rw [← hbase]
  exact interval_path_of_speed (show (0:ℝ)∈Ioo (-w) w from ⟨by linarith,hw⟩)
    (abs_lt.mp ht) hin (fun r _ => hd r) hC.continuousOn (by norm_num) hspeed (by simpa using hR)

/-- A uniform large flux scale absorbs the horizontal bridge, the full
actual seed, and the final parabolic transverse line. -/
theorem transverse_anchor_to_patch {Γ : ℝ → ℝ} {d v : Plane → ℝ} {a b : ℝ} {pos : Bool}
    (G : TransverseSeed Γ d a b pos) {E : Set Plane}
    (hmap : MapsTo G.point (Ioo 0 (flux (transverseResidual Γ d) a b)) E)
    (hΓ : ContDiffOn ℝ 1 Γ (Ioo a b)) (hd : ContinuousOn (transverseResidual Γ d) (Ioo a b))
    (hsgn : ∀ z∈Ioo a b, residualSign (transverseResidual Γ d z) pos)
    {L w t u s : ℝ} {p : Plane} (hL : 1≤L) (hw : 0<w) (hWL : w≤L)
    (hEll : flux (transverseResidual Γ d) a b ≤ L)
    (hu : u∈Ioo 0 (flux (transverseResidual Γ d) a b))
    (hs : s∈Ioo 0 (flux (transverseResidual Γ d) a b))
    (hBridge : IntrinsicReach E d p (G.point u) (3*L)) (ht : |t|<w)
    (hin : ∀ t ∈ Ioo (-w) w, collarPoint G.point d v ![s,t] ∈ E)
    (hdef : ∀ t ∈ Ioo (-w) w, |d (G.point s)+v (G.point s)*t-d (collarPoint G.point d v ![s,t])| ≤ 1) :
    IntrinsicReach E d p (collarPoint G.point d v ![s,t]) (9*L) := by
  have hLen : |s-u| ≤ L := (abs_le.mpr ⟨by linarith [hu.1,hu.2,hs.1,hs.2],
    by linarith [hu.1,hu.2,hs.1,hs.2]⟩)
  have hS := transverse_seed_path G hmap hΓ hd hsgn hu hs (show 2*|s-u|<3*L by linarith)
  have hT := collar_transverse_path hw ht hin hdef (show 2*|t|<3*L by linarith)
  have hn : 0 ≤ 3*L := by linarith
  have h := (hBridge.trans hn hn hS).trans (add_nonneg hn hn) hn hT
  convert h using 1
  ring

end

end PaperI.CommonNullAssignment
