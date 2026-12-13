import PaperILean.ShortProjectionCapsGeometry
import PaperILean.ShortProjectionCapsFlowBorel
import PaperILean.BoundedCharacteristicComparison

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace PaperI.ShortProjectionCaps

open BoundedCharacteristic CorridorBands

/-- The fixed certified box around a core point. The restrictions predicate
carries the full selected branch, coefficient and physical admissibility. -/
structure CertifiedBox (P δ M : ℝ) (C Cf : ℕ) (E : Set Plane)
    (d v : Plane → ℝ) (frame : Plane → Fin 6 → ℝ) (p : Plane) where
  carrier : Set Plane
  isOpen_carrier : IsOpen carrier
  carrier_subset : carrier ⊆ E
  mem_carrier : p ∈ carrier
  buffer : HasACBuffer carrier d p M
  small_rates : ∀ q ∈ carrier,
    ContDiffAt ℝ 1 d q ∧ DifferentiableAt ℝ v q ∧ fderiv ℝ d q (d q,1)=v q ∧
      |fderiv ℝ d q (1,0)| ≤ P^C*δ ∧ |fderiv ℝ v q (1,0)| ≤ P^C*δ ∧
      |fderiv ℝ v q (d q,1)| ≤ P^C*δ ∧ |v q| ≤ P^C
  frame_comparison : ∀ q ∈ carrier, ∀ q' ∈ carrier,
    relativeFrameNorm frame q q' ≤ P^Cf

/-- The union of the supplied open model boxes is used for uniqueness of
one actual branch. Each subsequent buffer argument still uses its own box. -/
structure CoreBoxes (P δ M : ℝ) (C Cf : ℕ) (E A : Set Plane)
    (d v : Plane → ℝ) (frame : Plane → Fin 6 → ℝ) where
  box : ∀ p ∈ A, CertifiedBox P δ M C Cf E d v frame p
  carrier : Set Plane
  carrier_eq : carrier = ⋃ p : A, (box p.val p.property).carrier
  isOpen_carrier : IsOpen carrier
  carrier_subset : carrier ⊆ E
  all_rates : ∀ p∈carrier,
    ContDiffAt ℝ 1 d p ∧ DifferentiableAt ℝ v p ∧ fderiv ℝ d p (d p,1)=v p ∧
      |fderiv ℝ d p (1,0)| ≤ P^C*δ ∧ |fderiv ℝ v p (1,0)| ≤ P^C*δ ∧
      |fderiv ℝ v p (d p,1)| ≤ P^C*δ ∧ |v p| ≤ P^C

def CoreBoxes.of_boxes {P δ M : ℝ} {C Cf : ℕ} {E A : Set Plane}
    {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ}
    (box : ∀ p ∈ A, CertifiedBox P δ M C Cf E d v frame p) :
    CoreBoxes P δ M C Cf E A d v frame :=
  ⟨box,⋃ p : A, (box p.val p.property).carrier,rfl,
    isOpen_iUnion (fun p => (box p.val p.property).isOpen_carrier),
    iUnion_subset (fun p => (box p.val p.property).carrier_subset),
    fun p hp => by
      obtain ⟨q,hq⟩ := mem_iUnion.mp hp
      exact (box q.val q.property).small_rates p hq⟩

theorem CoreBoxes.box_subset {P δ M : ℝ} {C Cf : ℕ} {E A : Set Plane}
    {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ}
    (B : CoreBoxes P δ M C Cf E A d v frame) {p : Plane} (hp : p∈A) :
    (B.box p hp).carrier ⊆ B.carrier := by
  rw [B.carrier_eq]
  exact subset_iUnion (fun q : A => (B.box q.val q.property).carrier) ⟨p,hp⟩

theorem solution_mono {D E : Set Plane} {d : Plane → ℝ} {z σ a b : ℝ} {y : ℝ → ℝ}
    (hDE : D ⊆ E) (hy : DirectedSolution D d z σ a b y) :
    DirectedSolution E d z σ a b y :=
  fun t ht => ⟨hDE (hy t ht).1,(hy t ht).2⟩

theorem constant_frame_comparison : ∃ K : ℕ, ∀ {P : ℝ}, 2≤P →
    ∀ p q : Plane, relativeFrameNorm (fun _ _ => 0) p q ≤ P^K := by
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt
    (relativeFrameNorm (fun _ _ => 0) (0,0) (0,0)) (by norm_num : (1:ℝ)<2)
  refine ⟨K,fun {P} hP p q => ?_⟩
  change relativeFrameNorm (fun _ _ => 0) (0,0) (0,0) ≤ P^K
  exact hK.le.trans (pow_le_pow_left₀ (by norm_num) hP _)

/-- Continuation for actual characteristics in the same supplied box, with
the sharper residual buffer at every signed time. -/
theorem CertifiedBox.signed_trajectory {P m δ M : ℝ} {C Cf : ℕ} {E : Set Plane}
    {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ} {p q : Plane} {m' : ℝ}
    (B : CertifiedBox P δ M C Cf E d v frame p)
    (hP : 2≤P) (hm : 1≤m) (hδ : 0≤δ) (hsmall : (P^C*δ)*(2*m)≤Real.log 2)
    (hq : q∈B.carrier) (hM : 4*m<m') (hbuf : HasACBuffer B.carrier d q m') :
    ∃ y : ℝ → ℝ, y 0=q.1 ∧ DirectedSolution B.carrier d q.2 1 (-(2*m)) (2*m) y ∧
      ∀ t ∈ window (2*m), HasACBuffer B.carrier d (point y q.2 t) (m'-|t|) := by
  have hc := (bounded_time_characteristic_comparison hP hm hδ C B.carrier B.isOpen_carrier
    d (fun p hp => (B.small_rates p hp).1) (fun _ => True) (fun _ _ => trivial)
    frame Cf B.frame_comparison hsmall (fun p hp => by
      obtain ⟨_,_,hv,hd,_,_,hV⟩ := B.small_rates p hp
      exact ⟨hd,by rwa [hv]⟩)).2
  obtain ⟨y,h₀,hy,hb⟩ := hc q.1 q.2 m' (by simpa only [Prod.mk.eta] using hq) hM
    (by simpa only [Prod.mk.eta] using hbuf)
  exact ⟨y,h₀,hy,fun t ht => (hb t ht).1⟩

private theorem directed_rebase {D : Set Plane} {d : Plane → ℝ}
    {T z q σ b : ℝ} {y : ℝ → ℝ}
    (hy : DirectedSolution D d z 1 (-T) T y)
    (hmap : MapsTo (fun t => q-z+σ*t) (Icc 0 b) (Icc (-T) T)) :
    DirectedSolution D d q σ 0 b (fun t => y (q-z+σ*t)) := by
  intro t ht
  have h := hy _ (hmap ht)
  have he : directedPoint z 1 y (q-z+σ*t) =
      directedPoint q σ (fun t => y (q-z+σ*t)) t := by
    simp [directedPoint]
    ring
  rw [← he]
  refine ⟨h.1, ?_⟩
  have hd : HasDerivAt (fun s => q-z+σ*s) σ t := by
    simpa using ((hasDerivAt_id t).const_mul σ).const_add (q-z)
  have hh := h.2.scomp t hd.hasDerivWithinAt hmap
  simpa [Function.comp_def] using hh

theorem rebase_agrees {D : Set Plane} {d : Plane → ℝ}
    (hreg : ∀ p ∈ D, ContDiffAt ℝ 1 d p)
    {T z z' q w : ℝ} {y y' : ℝ → ℝ}
    (hy : DirectedSolution D d z 1 (-T) T y)
    (hy' : DirectedSolution D d z' 1 (-T) T y')
    (hq : q-z ∈ window T) (hq' : q-z' ∈ window T)
    (hw : w-z ∈ window T) (hw' : w-z' ∈ window T)
    (hcontact : y (q-z) = y' (q-z')) :
    y (w-z) = y' (w-z') := by
  let b := |w-q|
  let σ := if q ≤ w then (1:ℝ) else -1
  have hend : σ*b = w-q := by
    by_cases h : q ≤ w
    · simp [σ,b,h,abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [σ,b,h,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
  have hmap {Z : ℝ} (ha : q-Z ∈ window T) (hb : w-Z ∈ window T) :
      MapsTo (fun t => q-Z+σ*t) (Icc 0 b) (Icc (-T) T) := by
    intro t ht
    change -T ≤ q-Z+σ*t ∧ q-Z+σ*t ≤ T
    have ha₁ := ha.1
    have ha₂ := ha.2
    have hb₁ := hb.1
    have hb₂ := hb.2
    have ht₁ := ht.1
    have ht₂ := ht.2
    by_cases h : q ≤ w
    · have hσ : σ=1 := if_pos h
      rw [hσ,one_mul] at hend ⊢
      constructor <;> linarith
    · have hσ : σ= -1 := if_neg h
      rw [hσ,neg_one_mul] at hend ⊢
      constructor <;> linarith
  have hs₁ := directed_rebase hy (hmap hq hw)
  have hs₂ := directed_rebase hy' (hmap hq' hw')
  have h₀ : (fun t => y (q-z+σ*t)) 0 = (fun t => y' (q-z'+σ*t)) 0 := by
    simpa using hcontact
  have hbb : 0 ≤ b := abs_nonneg _
  have he := directed_solution_unique hreg hbb hs₁ hs₂ h₀ (show b ∈ Icc 0 b from ⟨hbb,le_rfl⟩)
  change y (q-z+σ*b) = y' (q-z'+σ*b) at he
  rw [hend,show q-z+(w-q)=w-z by ring,show q-z'+(w-q)=w-z' by ring] at he
  exact he

private theorem directed_path_data {D : Set Plane} {d v : Plane → ℝ}
    (hd : ∀ p ∈ D, ContDiffAt ℝ 1 d p)
    (hv : ∀ p ∈ D, fderiv ℝ d p (d p,1)=v p)
    {V z σ b : ℝ} (hV : ∀ p ∈ D, |v p| ≤ V)
    (hσ : |σ|=1) (hb : 0 ≤ b) {y : ℝ → ℝ}
    (hy : DirectedSolution D d z σ 0 b y) :
    LipschitzPath (directedPoint z σ y) b ∧
      acLength d (directedPoint z σ y) b=ENNReal.ofReal b := by
  constructor
  · rcases eq_or_lt_of_le hb with hzero | hpos
    · subst b
      exact ⟨0,LipschitzOnWith.of_dist_le_mul (by
        intro s hs t ht
        have hs' : s=0 := le_antisymm hs.2 hs.1
        have ht' : t=0 := le_antisymm ht.2 ht.1
        simp [hs',ht'])⟩
    · have hV₀ := (abs_nonneg _).trans (hV _ (hy 0 ⟨le_rfl,hb⟩).1)
      let K : ℝ≥0 := ⟨|d (y 0,z)|+V*b,by positivity⟩
      apply directedPoint_lipschitz (K := K) hσ
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      rw [Real.dist_eq,Real.dist_eq]
      exact solution_value_lipschitz hd hv hV hσ hpos le_rfl rfl hy s hs t ht
  · have hh := directed_length_of_interior hb hσ (fun t ht =>
      (hy t (Ioo_subset_Icc_self ht)).2.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have hi : Integrable (coframeSpeed d (directedPoint z σ y))
        (volume.restrict (Ioc 0 b)) := by
      simpa [uIoc_of_le hb] using intervalIntegrable_iff.mp hh.1
    have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] coframeSpeed d (directedPoint z σ y) :=
      Filter.Eventually.of_forall (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
    have he := ofReal_integral_eq_lintegral_ofReal hi hn
    rw [coframeLength,intervalIntegral.integral_of_le hb] at hh
    exact he.symm.trans (congrArg ENNReal.ofReal hh.2)

/-- Signed actual subarcs, with intrinsic length equal to height difference. -/
theorem signed_flow_reach {D : Set Plane} {d v : Plane → ℝ}
    (hd : ∀ p∈D, ContDiffAt ℝ 1 d p)
    (hv : ∀ p∈D, fderiv ℝ d p (d p,1)=v p)
    {V T z : ℝ} (hV : ∀ p∈D, |v p|≤V)
    {y : ℝ → ℝ} (hy : DirectedSolution D d z 1 (-T) T y)
    {s t r : ℝ} (hs : s ∈ window T) (ht : t ∈ window T) (hr : |t-s| < r) :
    IntrinsicReach univ d (point y z s) (point y z t) r := by
  let b := |t-s|
  let σ := if s ≤ t then (1:ℝ) else -1
  have hσ : |σ| = 1 := by by_cases h : s ≤ t <;> simp [σ,h]
  have hend : σ*b = t-s := by
    by_cases h : s ≤ t
    · simp [σ,b,h,abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [σ,b,h,abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
  have hmap : MapsTo (fun u => (z+s)-z+σ*u) (Icc 0 b) (Icc (-T) T) := by
    intro u hu
    change -T ≤ z+s-z+σ*u ∧ z+s-z+σ*u ≤ T
    have hs₁ := hs.1
    have hs₂ := hs.2
    have ht₁ := ht.1
    have ht₂ := ht.2
    have hu₁ := hu.1
    have hu₂ := hu.2
    by_cases h : s ≤ t
    · have he : σ=1 := if_pos h
      rw [he,one_mul] at hend ⊢
      constructor <;> linarith
    · have he : σ= -1 := if_neg h
      rw [he,neg_one_mul] at hend ⊢
      constructor <;> linarith
  let g := fun u => y (z+s-z+σ*u)
  have hg := directed_rebase hy hmap
  have hb : 0 ≤ b := abs_nonneg _
  obtain ⟨hLip,hLen⟩ := directed_path_data hd hv hV hσ hb hg
  refine ⟨b,hb,directedPoint (z+s) σ g,lipschitz_acPath hLip,?_,?_,fun _ _ => mem_univ _,?_⟩
  · simp [directedPoint,point,g]
  · have he : z+s-z+σ*b=t := by rw [hend]; ring
    have he' : z+s+σ*b=z+t := by rw [hend]; ring
    exact Prod.ext (congrArg y he) he'
  · rw [hLen, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb]
    exact hr

theorem solution_motion_bound {D : Set Plane} {d v : Plane → ℝ}
    (hd : ∀ p ∈ D, ContDiffAt ℝ 1 d p)
    (hv : ∀ p ∈ D, fderiv ℝ d p (d p,1)=v p)
    {V T z x : ℝ} (hV : ∀ p ∈ D, |v p|≤V)
    {y : ℝ → ℝ} (hy : DirectedSolution D d z 1 (-T) T y)
    (hy₀ : y 0=x) {t : ℝ} (ht : t∈window T) :
    |y t-x| ≤ (|d (x,z)|+V*T)*|t| := by
  rcases eq_or_ne t 0 with rfl | hn
  · simp [hy₀]
  let b := |t|
  let σ := if 0 ≤ t then (1:ℝ) else -1
  have hb : 0 < b := abs_pos.mpr hn
  have hσ : |σ|=1 := by by_cases h : 0 ≤ t <;> simp [σ,h]
  have ht' : σ*b=t := by
    by_cases h : 0 ≤ t
    · simp [σ,b,h,abs_of_nonneg h]
    · simp [σ,b,h,abs_of_neg (lt_of_not_ge h)]
  have hbt := abs_le.mpr ht
  have hm : MapsTo (fun s => z-z+σ*s) (Icc 0 b) (Icc (-T) T) := by
    intro s hs
    change -T ≤ z-z+σ*s ∧ z-z+σ*s ≤ T
    rw [sub_self,zero_add,←abs_le]
    rw [abs_mul,hσ,one_mul,abs_of_nonneg hs.1]
    exact hs.2.trans hbt
  have hs := directed_rebase hy hm
  have hx : (fun s => y (z-z+σ*s)) 0=x := by simp [hy₀]
  have he := solution_value_lipschitz hd hv hV hσ hb hbt hx hs
    b ⟨hb.le,le_rfl⟩ 0 ⟨le_rfl,hb.le⟩
  simpa [ht',hy₀,abs_of_nonneg hb.le,b] using he

/-- For fixed coefficients, the actual characteristic projection is
continuous on all the corridor points to which the buffered input applies. -/
theorem projection_continuous {D C : Set Plane} {d v : Plane → ℝ}
    {P m δ z₀ : ℝ} {V K : ℕ} (hP : 2≤P) (hm : 1≤m) (hδ : 0≤δ)
    (hD : IsOpen D) (hreg : ∀ p∈D, ContDiffAt ℝ 1 d p)
    (hv : ∀ p∈D, fderiv ℝ d p (d p,1)=v p)
    (hV : ∀ p∈D, |v p|≤P^V)
    (hsmall : (P^V*δ)*(2*m)≤Real.log 2)
    (hrate : ∀ p∈D, |fderiv ℝ d p ((1,0):Plane)|≤P^V*δ)
    (frame : Plane → Fin 6 → ℝ) (hframe : ∀ p∈D, ∀ q∈D, relativeFrameNorm frame p q≤P^K)
    {F : Plane → ℝ → ℝ}
    (hF : ∀ p∈C, F p 0=p.1 ∧ DirectedSolution D d p.2 1 (-(2*m)) (2*m) (F p))
    (hz : ∀ p∈C, |z₀-p.2|<m) :
    ContinuousOn (fun p => F p (z₀-p.2)) C := by
  let T := 2*m
  have hT : 0<T := by dsimp [T]; linarith
  have h0 : (0:ℝ) ∈ window T := ⟨by linarith,hT.le⟩
  intro p hp
  obtain ⟨hp₀,hps⟩ := hF p hp
  have hpD : p∈D := by
    have hh := (hps 0 h0).1
    simpa [directedPoint,hp₀] using hh
  have hzp : z₀-p.2 ∈ window T := abs_le.mp ((hz p hp).le.trans (by dsimp [T]; linarith))
  obtain ⟨G, r, hr, hG, hGnear,hGder⟩ :=
    (bounded_time_characteristic_comparison hP hm hδ V D hD d hreg (fun _ => True)
      (fun _ _ => trivial) frame K hframe hsmall
      (fun u hu => ⟨hrate u hu,by rw [hv u hu]; exact hV u hu⟩)).1 p.2 (F p) hps
  let s := fun q : Plane => p.2-q.2
  let x := fun q : Plane => F q (s q)
  have hs : Tendsto s (𝓝[C] p) (𝓝 0) := by
    have hc : Continuous s := continuous_const.sub continuous_snd
    have hc' : ContinuousWithinAt s C p := hc.continuousAt.continuousWithinAt
    change Tendsto s (𝓝[C] p) (𝓝 (s p)) at hc'
    simpa only [s,sub_self] using hc'
  have hsw : ∀ᶠ q in 𝓝[C] p, s q ∈ window T := by
    apply hs.eventually
    exact Icc_mem_nhds (by linarith) hT
  have hdlim : Tendsto (fun q => |d q|+P^V*T) (𝓝[C] p) (𝓝 (|d p|+P^V*T)) :=
    (((hreg p hpD).continuousAt.abs).add continuousAt_const).continuousWithinAt
  have hxlim : Tendsto x (𝓝[C] p) (𝓝 p.1) := by
    have hsmallMotion : Tendsto (fun q => (|d q|+P^V*T)*|s q|)
        (𝓝[C] p) (𝓝 0) := by simpa using hdlim.mul hs.abs
    have hbound : ∀ᶠ q in 𝓝[C] p,
        |x q-q.1| ≤ (|d q|+P^V*T)*|s q| := by
      filter_upwards [hsw,self_mem_nhdsWithin] with q hq hqC
      obtain ⟨h₀,h₁⟩ := hF q hqC
      simpa [x,Prod.mk.eta] using
        solution_motion_bound hreg hv hV h₁ h₀ hq
    have hdiff : Tendsto (fun q => x q-q.1) (𝓝[C] p) (𝓝 0) := by
      apply squeeze_zero_norm' hbound
      exact hsmallMotion
    have hx := hdiff.add (continuous_fst.continuousAt.continuousWithinAt (s := C) (x := p))
    simpa using hx
  have hnear : ∀ᶠ q in 𝓝[C] p, |x q-p.1| < r := hxlim.eventually (by
    simpa [Real.dist_eq] using Metric.ball_mem_nhds p.1 hr)
  have hGcont : ContinuousAt (fun a => G a (z₀-p.2)) p.1 := by
    rw [←hp₀]
    exact ((hGder _ hzp).1).continuousAt
  have hyEq : (fun q => F q (z₀-q.2)) =ᶠ[𝓝[C] p] (fun q => G (x q) (z₀-p.2)) := by
    filter_upwards [hnear,hsw,self_mem_nhdsWithin] with q hq hqw hqC
    obtain ⟨h₀,h₁⟩ := hF q hqC
    obtain ⟨hg₀,hg⟩ := hGnear (x q) (by simpa [hp₀] using hq)
    have hzq : z₀-q.2 ∈ window T := abs_le.mp ((hz q hqC).le.trans (by dsimp [T]; linarith))
    apply rebase_agrees hreg (q := p.2) h₁ hg hqw
      (by simpa using h0) hzq hzp
    simpa [x,s] using hg₀.symm
  have ht := hGcont.tendsto.comp hxlim
  have hEq : G p.1 (z₀-p.2) = F p (z₀-p.2) := by rw [←hp₀,hG]
  rw [hEq] at ht
  exact ht.congr' hyEq.symm

/-- The actual fixed-height sections are uniformly Lipschitz in their
horizontal seed coordinate through the entire padded interval. -/
theorem horizontal_flow_lipschitz {D : Set Plane} {d v : Plane → ℝ}
    {P m δ z a b : ℝ} {V K : ℕ} (hP : 2≤P) (hm : 1≤m) (hδ : 0≤δ)
    (hD : IsOpen D) (hreg : ∀ p∈D, ContDiffAt ℝ 1 d p)
    (hv : ∀ p∈D, fderiv ℝ d p (d p,1)=v p)
    (hV : ∀ p∈D, |v p|≤P^V)
    (hsmall : (P^V*δ)*(2*m)≤Real.log 2)
    (hrate : ∀ p∈D, |fderiv ℝ d p ((1,0):Plane)|≤P^V*δ)
    (frame : Plane → Fin 6 → ℝ) (hframe : ∀ p∈D, ∀ q∈D, relativeFrameNorm frame p q≤P^K)
    {F : ℝ → ℝ → ℝ}
    (hF : ∀ u∈Icc a b, F u 0=u ∧ DirectedSolution D d z 1 (-(2*m)) (2*m) (F u))
    {t : ℝ} (ht : t ∈ window (2*m)) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |F x t-F y t|≤2*|x-y| := by
  let u (p : Plane) := fderiv ℝ d p ((1,0):Plane)
  let J (x : ℝ) := Real.exp (∫ s in (0:ℝ)..t, u (point (F x) z s))
  have hder (x : ℝ) (hx : x∈Icc a b) :
      HasDerivWithinAt (fun x => F x t) (J x) (Icc a b) x ∧ |J x|≤2 := by
    obtain ⟨G,r,hr,hG,hnear,hDerv⟩ :=
      (bounded_time_characteristic_comparison hP hm hδ V D hD d hreg (fun _ => True)
        (fun _ _ => trivial) frame K hframe hsmall
        (fun u hu => ⟨hrate u hu,by rw [hv u hu]; exact hV u hu⟩)).1 z (F x) (hF x hx).2
    rw [(hF x hx).1] at hG hnear hDerv
    obtain ⟨h₁,_,_,h₂,_,_,_,_⟩ := hDerv t ht
    have heq : (fun u => G u t) =ᶠ[𝓝[Icc a b] x] (fun u => F u t) := by
      have hb' : ball x r ∈ 𝓝[Icc a b] x := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)
      filter_upwards [hb',self_mem_nhdsWithin] with p hp hpab
      have hr' : |p-x|<r := by simpa [mem_ball,Real.dist_eq] using hp
      obtain ⟨hp₁,hp₂⟩ := hnear p hr'
      exact signed_solution_unique (by linarith) hreg hp₂ (hF p hpab).2
        (hp₁.trans (hF p hpab).1.symm) ht
    refine ⟨h₁.hasDerivWithinAt.congr_of_eventuallyEq heq.symm ?_,?_⟩
    · rw [hG]
    · simpa only [J,abs_of_pos (Real.exp_pos _)] using h₂
  intro x hx y hy
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p hp => (hder p hp).1) (fun p hp => by simpa [Real.norm_eq_abs] using (hder p hp).2) hy hx
  simpa only [Real.norm_eq_abs] using h

end PaperI.ShortProjectionCaps
