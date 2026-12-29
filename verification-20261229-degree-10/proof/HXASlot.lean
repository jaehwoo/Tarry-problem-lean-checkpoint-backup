import HXVSlotActual
import HXVSlotVelocity
import HXVMotion

/-! II1592–1633 and I1584–1592. Signed a levels on the same nonterminal
piece selected by the preparation, starting at its actual correction. -/
noncomputable section
open Set Metric RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularOriginalReadout PaperI.CorrectionMotion
open PaperI.RegularCorrectionDerivative PaperI.RegularCorrectionActualSlice
open PaperII.XVChart (correction_omits ScaledSlot)
open PaperII.DChart (signed_half_slot clock_inverse_derivative)

namespace PaperII.XAChart

structure ATrace (K H : ℝ) (J : CoefficientSpace 10) (σ : ℝ) (f : ℝ → Gp) : Prop where
  sign : σ*σ = 1
  initial : ‖f 0‖ ≤ 1/2
  level : ∀ t ∈ Icc 0 (H/2), f t 0 = σ*t
  fixed : ∀ α, |J α| ≤ 2*K
  window : ∀ t ∈ Icc 0 (H/2), ∀ α, |originalUpperCoefficientPullback J (f t) α| ≤ 2*K

/-- Records the common correction, owner, prepared gap and ordinary parameter
for all points of the trace. -/
def OnSlot {r B : ℕ} {K M U : ℝ} {b : Five 10}
    (F : Family b K M r B U) (l : F.Labels) (x : Base 10) (z : Gp)
    (e m : ℕ) (σ : ℝ) (f : ℝ → Gp) : Prop :=
  let i := l.1
  let j := l.2.1.1
  let h := l.2.1.2.1
  let I := Icc 0 (((2:ℝ)^e)/2)
  ∃ t d n u p w, ∃ (ψ : ℝ → ℝ), l.2.1.2.2 = .inr (t,d) ∧ l.2.2 = some (n,some e) ∧
    Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l.2 ∧
    GlobalChart.Sampled F i x z j h t e m u p w ∧ u 0 = 0 ∧ f 0 = u ∧
    ψ 0 = originalUpperAffineComp z u j ∧ (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) ∧
    ∀ y ∈ I, ψ y ∈ Icc (min p w) (max p w) ∧
      f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧ f y 0 = σ*y

theorem ATrace.u_level {K H σ : ℝ} {J : CoefficientSpace 10} {f : ℝ → Gp}
    (h : ATrace K H J σ f) (hH : 0 ≤ H) : f 0 0 = 0 := by
  simpa only [mul_zero] using h.level 0 ⟨le_rfl,by positivity⟩

#print axioms ATrace.u_level
variable {r B : ℕ} {K M U : ℝ} {b : Five 10} (F : Family b K M r B U)
    (i : F.Target) (x : Base 10) (j : Fin 6) (h : Fin ((F.A i).F j).C.count)
    (t : Fin (((F.A i).T j h).n+1))

theorem a_clock_deriv (hb : b.1.index = 0) :
    let arc := ((F.A i).F j).arc h ((F.A i).T j h) t
    ∀ s ∈ Ioo (arc.a x) (arc.b x),
      HasDerivAt (fun y => path ((F.A i).F j) h x y 0) (arc.v (x,s)) s := by
  intro arc s hs
  let C := (F.A i).F j
  let T := (F.A i).T j h
  let g := path C h x
  have hd := (diff_path C h T t x hs).hasDerivAt
  have hv : arc.v (x,s) = originalAffineBodyCoordinates (g s) (deriv g s) b.1.index :=
    bodyClock_on_arc b.1 (sheetValue C.C h) _
      (show (x,s) ∈ arcDomain (T.left t) (T.right t) from hs)
  rw [hv,hb]
  exact hasDerivAt_pi.mp hd 0

theorem trace_of_sampled (z u : Gp) (e m : ℕ) (p w : ℝ) (hb : b.1.index = 0)
    (hu : u 0 = 0) (hc : GlobalChart.Sampled F i x z j h t e m u p w)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x).1 z α| ≤ 2*K) :
    let I := Icc 0 (((2:ℝ)^e)/2)
    let J := originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x).1 z
    ∃ (σ : ℝ) (f : ℝ → Gp) (ψ : ℝ → ℝ), ATrace K ((2:ℝ)^e) J σ f ∧ f 0 = u ∧
      ψ 0 = originalUpperAffineComp z u j ∧ (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) ∧
      ∀ y ∈ I, ψ y ∈ Icc (min p w) (max p w) ∧
        f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧ f y 0 = σ*y := by
  intro I J
  let A := F.A i
  let arc := (A.F j).arc h (A.T j h) t
  let g := path (A.F j) h x
  let a := originalUpperAffineComp z u j
  have ha : originalUpperAffineComp z u = g a := hc.2.1
  have hgap := hc.2.2.2.2.1.gap
  obtain ⟨σ,ψ,hσ,hψ0,hord,hψ⟩ := signed_half_slot arc x (fun y => g y 0)
    (a_clock_deriv F i x j h t hb) hc.2.2.1 hgap hc.2.2.2.1
  let f := fun y => originalUpperRelativeFrame z (g (ψ y))
  have h0 : f 0 = u := by
    unfold f
    rw [hψ0,← ha,initial]
  have hlevel (y : ℝ) (hy : y ∈ I) : f y 0 = σ*y := by
    have h1 : z 0 + f y 0 = g (ψ y) 0 := congrFun (relative_comp z (g (ψ y))) 0
    have h2 : z 0 + u 0 = g a 0 := congrFun ha 0
    have h3 : g (ψ y) 0 - g a 0 = σ*y := (hψ y hy).2
    linarith only [h1,h2,h3,hu]
  refine ⟨σ,f,ψ,⟨hσ,h0 ▸ hc.1,hlevel,hf,?_⟩,h0,hψ0,hord,?_⟩
  · intro y hy α
    have hwin := slot_window A j h t x (fun _ : Fin (0+1) => ψ y)
      (fun _ => hgap (hψ y hy).1)
    exact relative_window z _ _ hwin 0 α
  · exact fun y hy => ⟨(hψ y hy).1,rfl,hlevel y hy⟩

#print axioms a_clock_deriv
#print axioms trace_of_sampled
variable {r B : ℕ} {K L M U : ℝ}

private theorem trace_of_owner {b : Five 10} (F : Family b K M r B U)
    (i : F.Target) (l : (F.A i).Label) (x : Base 10) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hb : b.1.index = 0) (hu : ‖u‖ ≤ 1/2) (hu' : u 0 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x).1 z α| ≤ 2*K) :
    ∃ σ f, ATrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x).1 z) σ f ∧
      f 0 = u ∧ OnSlot F ⟨i,l⟩ x z e m σ f := by
  rcases l with ⟨⟨j,h,c⟩,code⟩
  rcases code with _ | ⟨n,_|y⟩
  · contradiction
  · contradiction
  · have hy : y = e := Option.some.inj he
    subst y
    rcases c with l|⟨t,d⟩
    · have hn : (some (n,some e) : ShellAssembly.Code) = none := ho.2.2.2
      contradiction
    obtain ⟨p,w,hc⟩ := sample_gap F hK i x z u hu j h t d n e m ho
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := trace_of_sampled F i x j h t z u e m p w hb hu' hc hf
    exact ⟨σ,f,ht,h0,t,d,n,u,p,w,ψ,rfl,rfl,ho,hc,hu',h0,hψ⟩

variable {F : ∀ b : Five 10, Family b K M r B U}

theorem selected_a_slot (A : Universal F L) (S : AugmentedState 10) (z : Gp)
    (b : Five 10) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 0)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f, ATrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnSlot (F b) l (augmentedStateCoordinates 10 S) z e m σ f ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  let x := input S z
  have hd := A.legal _ x (A.valid_mode _ _ _ hx)
  have hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x.1).1 z α| ≤ 2*K := by
    intro α
    exact (coord_le (current x) (.inl α)).trans
      (((augmentedTranslationStopped_iff_orbit _ _).mp hd.2.1.1).1.trans (by linarith))
  obtain ⟨hu,ho⟩ := hx
  let u := correctionFrame b.1.index.succAbove ((A.Q b).u i ⟨x,hu⟩).val
  have hu' : u 0 = 0 := by
    have hz := correction_omits b.1.index ((A.Q b).u i ⟨x,hu⟩).val
    change u b.1.index = 0 at hz
    rw [hb] at hz
    exact hz
  have hub : ‖u‖ ≤ (2*K)⁻¹ := by
    have h0 : 0 < K := zero_lt_one.trans_le hK
    have h1 : ‖((A.Q b).u i ⟨x,hu⟩).val‖ ≤ radius K (F b).C :=
      mem_closedBall_zero_iff.mp ((A.Q b).u i ⟨x,hu⟩).property
    have h2 : 1 ≤ (F b).C*K+1 := le_add_of_nonneg_left (mul_nonneg (F b).good.1 h0.le)
    exact (correction_norm _ Fin.succAbove_right_injective).trans
      (h1.trans ((min_le_right _ _).trans (div_le_self (by positivity) h2)))
  have hun := hub.trans (inv_anti₀ (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ 2*K))
  rw [← one_div] at hun
  change Sum.elim (augmentedStateCoordinates 10 (GlobalChart.state x))
    (originalUpperAffineComp x.2 u) ∈ ((F b).A i).owner l at ho
  simp only [GlobalChart.state,LinearEquiv.apply_symm_apply] at ho
  obtain ⟨σ,f,ht,h0,hs⟩ := trace_of_owner (F b) i l x.1 z u e m hK hb hun hu' ho he hf
  refine ⟨σ,f,?_,hs,hu,h0,h0 ▸ hub⟩
  simpa only [x,input,LinearEquiv.symm_apply_apply] using ht

theorem actual_a_slot (A : Universal F L) (S : AugmentedState 10) (z : Gp)
    (b : Five 10) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 0)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f, ATrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnSlot (F b) l (augmentedStateCoordinates 10 S) z e m σ f := by
  obtain ⟨σ,f,ht,hs,_⟩ := selected_a_slot A S z b l e m hK hb hx he
  exact ⟨σ,f,ht,hs⟩

variable {r B : ℕ} {U : ℝ}

theorem rescale_signed (F : Family b K M r B U) (i : F.Target) (x : Base 10)
    (j : Fin 6) (h : Fin ((F.A i).F j).C.count) (t : Fin (((F.A i).T j h).n+1))
    (z u : Gp) (e m : ℕ) (p w σ δ : ℝ) (f : ℝ → Gp) (ψ : ℝ → ℝ)
    (hb : b.1.index = 0) (hδ : 0 < δ) (hlen : δ*4 ≤ ((2:ℝ)^e)/2)
    (hc : GlobalChart.Sampled F i x z j h t e m u p w)
    (hψ : ∀ y ∈ Icc 0 (((2:ℝ)^e)/2), ψ y ∈ Icc (min p w) (max p w) ∧
      f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧ f y 0 = σ*y) :
    ScaledSlot (F.A i) j h t x z (Icc (min p w) (max p w)) σ δ f ψ := by
  let A := F.A i
  let C := A.F j
  let T := A.T j h
  let arc := C.arc h T t
  let g := path C h x
  have hgap := hc.2.2.2.2.1.gap
  have hm (y : ℝ) (hy : y ∈ Icc 0 4) : δ*y ∈ Icc 0 (((2:ℝ)^e)/2) :=
    ⟨mul_nonneg hδ.le hy.1,(mul_le_mul_of_nonneg_left hy.2 hδ.le).trans hlen⟩
  refine ⟨hgap,fun y hy => (hψ _ (hm y hy)).1,?_,?_⟩
  · intro y hy
    have hp := (hψ _ (hm y hy)).2.1
    have hd := (T.range t C.hM x).2.2 _ (hgap (hψ _ (hm y hy)).1)
    rw [path,RegularSheetStop.sheetValue,indicator_of_mem hd] at hp
    exact hp
  · apply clock_inverse_derivative arc x (fun s => g s 0) (a_clock_deriv F i x j h t hb)
      (z:=z 0) (v:=σ*δ)
    intro y hy
    obtain ⟨hy',hf,hl⟩ := hψ _ (hm y hy)
    refine ⟨hgap hy',?_⟩
    have h1 : z 0 + f (δ*y) 0 = g (ψ (δ*y)) 0 := by
      rw [hf]
      exact congrFun (relative_comp z (g (ψ (δ*y)))) 0
    rw [← h1,hl,mul_assoc σ δ]

theorem OnSlot.velocity {b : Five 10} {K M : ℝ} {F : Family b K M r B U} {l : F.Labels} {x : Base 10}
    {z : Gp} {e m : ℕ} {σ : ℝ} {f : ℝ → Gp}
    (hs : OnSlot F l x z e m σ f) (hb : b.1.index = 0) {δ : ℝ} (hδ : 0 < δ)
    (hlen : δ*4 ≤ ((2:ℝ)^e)/2) :
    let i := l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    ∃ t d u p w, ∃ ψ : ℝ → ℝ, l.2.1.2.2 = .inr (t,d) ∧
      GlobalChart.Sampled F i x z j h t e m u p w ∧ f 0 = u ∧
      ψ 0 = originalUpperAffineComp z u j ∧
      ScaledSlot (F.A i) j h t x z (Icc (min p w) (max p w)) σ δ f ψ := by
  obtain ⟨t,d,_,u,p,w,ψ,ht,_,_,hc,_,h0,hψ0,_,hψ⟩ := hs
  exact ⟨t,d,u,p,w,ψ,ht,hc,h0,hψ0,rescale_signed F l.1 x _ _ t z u e m p w σ δ f ψ
    hb hδ hlen hc hψ⟩


#print axioms trace_of_owner
#print axioms selected_a_slot
#print axioms actual_a_slot
#print axioms rescale_signed
#print axioms OnSlot.velocity
end PaperII.XAChart
end

/-! I1596 and II1592–1633. The signed inverse clock uses the primitive of
the body coordinate de − d df on the selected gap. -/
noncomputable section
open Set Metric RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularOriginalReadout PaperI.CorrectionMotion
open PaperI.RegularCorrectionDerivative PaperI.RegularCorrectionActualSlice
open PaperII.XVChart (correction_omits ScaledSlot)
open PaperII.DChart (signed_half_slot clock_inverse_derivative)

namespace PaperII.XYChart

def bodyTime {K M : ℝ} {b : Five 10} {q : Fin 5 → ℝ}
    (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (t : Fin ((A.T j h).n+1)) (x : Base 10) :=
  let arc := (A.F j).arc h (A.T j h) t
  RegularIntrinsicPrimitive.primitive (arc.a x) (arc.b x) (fun s => arc.v (x,s))

structure YTrace (K H : ℝ) (J : CoefficientSpace 10) (σ : ℝ) (f : ℝ → Gp) : Prop where
  sign : σ*σ = 1
  initial : ‖f 0‖ ≤ 1/2
  fixed : ∀ α, |J α| ≤ 2*K
  window : ∀ t ∈ Icc 0 (H/2), ∀ α, |originalUpperCoefficientPullback J (f t) α| ≤ 2*K

/-- Records the common correction, owner, prepared gap and ordinary parameter
for all points of the trace. -/
def OnSlot {r B : ℕ} {K M U : ℝ} {b : Five 10}
    (F : Family b K M r B U) (l : F.Labels) (x : Base 10) (z : Gp)
    (e m : ℕ) (σ : ℝ) (f : ℝ → Gp) : Prop :=
  let i := l.1
  let j := l.2.1.1
  let h := l.2.1.2.1
  let I := Icc 0 (((2:ℝ)^e)/2)
  ∃ t d n u p w, ∃ (ψ : ℝ → ℝ), l.2.1.2.2 = .inr (t,d) ∧ l.2.2 = some (n,some e) ∧
    Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l.2 ∧
    GlobalChart.Sampled F i x z j h t e m u p w ∧ u 4 = 0 ∧ f 0 = u ∧
    ψ 0 = originalUpperAffineComp z u j ∧ (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) ∧
    ∀ y ∈ I, ψ y ∈ Icc (min p w) (max p w) ∧
      f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧
      bodyTime (F.A i) j h t x (ψ y) - bodyTime (F.A i) j h t x (ψ 0) = σ*y

variable {r B : ℕ} {K M U : ℝ} {b : Five 10} (F : Family b K M r B U)
    (i : F.Target) (x : Base 10) (j : Fin 6) (h : Fin ((F.A i).F j).C.count)
    (t : Fin (((F.A i).T j h).n+1))

theorem bodyTime_deriv :
    let arc := ((F.A i).F j).arc h ((F.A i).T j h) t
    ∀ s ∈ Ioo (arc.a x) (arc.b x),
      HasDerivAt (bodyTime (F.A i) j h t x) (arc.v (x,s)) s := by
  intro arc
  exact (RegularIntrinsicPrimitive.signed_primitive _ (arc.cont x) (arc.nz x) (arc.bound x)).2.2.1

theorem y_clock_deriv (hb : b.1.index = 4) :
    let arc := ((F.A i).F j).arc h ((F.A i).T j h) t
    let g := path ((F.A i).F j) h x
    ∀ s ∈ Ioo (arc.a x) (arc.b x),
      HasDerivAt (bodyTime (F.A i) j h t x) (deriv g s 4 - g s 3 * deriv g s 5) s := by
  intro arc g s hs
  have hd := bodyTime_deriv F i x j h t s hs
  let C := (F.A i).F j
  let T := (F.A i).T j h
  have hv : arc.v (x,s) = originalAffineBodyCoordinates (g s) (deriv g s) b.1.index :=
    bodyClock_on_arc b.1 (sheetValue C.C h) _
      (show (x,s) ∈ arcDomain (T.left t) (T.right t) from hs)
  change HasDerivAt _ (arc.v (x,s)) s at hd
  rw [hv,hb] at hd
  exact hd

theorem trace_of_sampled (z u : Gp) (e m : ℕ) (p w : ℝ)
    (hc : GlobalChart.Sampled F i x z j h t e m u p w)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x).1 z α| ≤ 2*K) :
    let I := Icc 0 (((2:ℝ)^e)/2)
    let J := originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x).1 z
    ∃ (σ : ℝ) (f : ℝ → Gp) (ψ : ℝ → ℝ), YTrace K ((2:ℝ)^e) J σ f ∧ f 0 = u ∧
      ψ 0 = originalUpperAffineComp z u j ∧ (StrictMonoOn ψ I ∨ StrictAntiOn ψ I) ∧
      ∀ y ∈ I, ψ y ∈ Icc (min p w) (max p w) ∧
        f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧
      bodyTime (F.A i) j h t x (ψ y) - bodyTime (F.A i) j h t x (ψ 0) = σ*y := by
  intro I J
  let A := F.A i
  let arc := (A.F j).arc h (A.T j h) t
  let g := path (A.F j) h x
  have hgap := hc.2.2.2.2.1.gap
  obtain ⟨σ,ψ,hσ,hψ0,hord,hψ⟩ := signed_half_slot arc x (bodyTime A j h t x)
    (bodyTime_deriv F i x j h t) hc.2.2.1 hgap hc.2.2.2.1
  let f := fun y => originalUpperRelativeFrame z (g (ψ y))
  have h0 : f 0 = u := by
    unfold f
    have ha : originalUpperAffineComp z u = g (originalUpperAffineComp z u j) := hc.2.1
    rw [hψ0,← ha,initial]
  refine ⟨σ,f,ψ,⟨hσ,h0 ▸ hc.1,hf,?_⟩,h0,hψ0,hord,?_⟩
  · intro y hy α
    have hwin := slot_window A j h t x (fun _ : Fin (0+1) => ψ y)
      (fun _ => hgap (hψ y hy).1)
    exact relative_window z _ _ hwin 0 α
  · exact fun y hy => ⟨(hψ y hy).1,rfl,by rw [hψ0]; exact (hψ y hy).2⟩

#print axioms bodyTime_deriv
#print axioms y_clock_deriv
#print axioms trace_of_sampled
variable {r B : ℕ} {K L M U : ℝ}

private theorem trace_of_owner {b : Five 10} (F : Family b K M r B U)
    (i : F.Target) (l : (F.A i).Label) (x : Base 10) (z u : Gp)
    (e m : ℕ) (hK : 1 ≤ K) (hu : ‖u‖ ≤ 1/2) (hu' : u 4 = 0)
    (ho : Sum.elim x (originalUpperAffineComp z u) ∈ (F.A i).owner l)
    (he : scale l.2 = some e)
    (hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x).1 z α| ≤ 2*K) :
    ∃ σ f, YTrace K ((2:ℝ)^e)
      (originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x).1 z) σ f ∧
      f 0 = u ∧ OnSlot F ⟨i,l⟩ x z e m σ f := by
  rcases l with ⟨⟨j,h,c⟩,code⟩
  rcases code with _ | ⟨n,_|y⟩
  · contradiction
  · contradiction
  · have hy : y = e := Option.some.inj he
    subst y
    rcases c with l|⟨t,d⟩
    · have hn : (some (n,some e) : ShellAssembly.Code) = none := ho.2.2.2
      contradiction
    obtain ⟨p,w,hc⟩ := sample_gap F hK i x z u hu j h t d n e m ho
    obtain ⟨σ,f,ψ,ht,h0,hψ⟩ := trace_of_sampled F i x j h t z u e m p w hc hf
    exact ⟨σ,f,ht,h0,t,d,n,u,p,w,ψ,rfl,rfl,ho,hc,hu',h0,hψ⟩

variable {F : ∀ b : Five 10, Family b K M r B U}

theorem selected_y_slot (A : Universal F L) (S : AugmentedState 10) (z : Gp)
    (b : Five 10) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 4)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f, YTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnSlot (F b) l (augmentedStateCoordinates 10 S) z e m σ f ∧
      ∃ hu : input S z ∈ (A.Q b).piece l.1,
        f 0 = correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨input S z,hu⟩).val ∧
        ‖f 0‖ ≤ (2*K)⁻¹ := by
  rcases l with ⟨i,l⟩
  let x := input S z
  have hd := A.legal _ x (A.valid_mode _ _ _ hx)
  have hf : ∀ α, |originalUpperCoefficientPullback ((augmentedStateCoordinates 10).symm x.1).1 z α| ≤ 2*K := by
    intro α
    exact (coord_le (current x) (.inl α)).trans
      (((augmentedTranslationStopped_iff_orbit _ _).mp hd.2.1.1).1.trans (by linarith))
  obtain ⟨hu,ho⟩ := hx
  let u := correctionFrame b.1.index.succAbove ((A.Q b).u i ⟨x,hu⟩).val
  have hu' : u 4 = 0 := by
    have hz := correction_omits b.1.index ((A.Q b).u i ⟨x,hu⟩).val
    change u b.1.index = 0 at hz
    rw [hb] at hz
    exact hz
  have hub : ‖u‖ ≤ (2*K)⁻¹ := by
    have h0 : 0 < K := zero_lt_one.trans_le hK
    have h1 : ‖((A.Q b).u i ⟨x,hu⟩).val‖ ≤ radius K (F b).C :=
      mem_closedBall_zero_iff.mp ((A.Q b).u i ⟨x,hu⟩).property
    have h2 : 1 ≤ (F b).C*K+1 := le_add_of_nonneg_left (mul_nonneg (F b).good.1 h0.le)
    exact (correction_norm _ Fin.succAbove_right_injective).trans
      (h1.trans ((min_le_right _ _).trans (div_le_self (by positivity) h2)))
  have hun := hub.trans (inv_anti₀ (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ 2*K))
  rw [← one_div] at hun
  change Sum.elim (augmentedStateCoordinates 10 (GlobalChart.state x))
    (originalUpperAffineComp x.2 u) ∈ ((F b).A i).owner l at ho
  simp only [GlobalChart.state,LinearEquiv.apply_symm_apply] at ho
  obtain ⟨σ,f,ht,h0,hs⟩ := trace_of_owner (F b) i l x.1 z u e m hK hun hu' ho he hf
  refine ⟨σ,f,?_,hs,hu,h0,h0 ▸ hub⟩
  simpa only [x,input,LinearEquiv.symm_apply_apply] using ht

theorem actual_y_slot (A : Universal F L) (S : AugmentedState 10) (z : Gp)
    (b : Five 10) (l : (F b).Labels) (e m : ℕ)
    (hK : 1 ≤ K) (hb : b.1.index = 4)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e) :
    ∃ σ f, YTrace K ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnSlot (F b) l (augmentedStateCoordinates 10 S) z e m σ f := by
  obtain ⟨σ,f,ht,hs,_⟩ := selected_y_slot A S z b l e m hK hb hx he
  exact ⟨σ,f,ht,hs⟩

variable {r B : ℕ} {U : ℝ}

theorem rescale_signed (F : Family b K M r B U) (i : F.Target) (x : Base 10)
    (j : Fin 6) (h : Fin ((F.A i).F j).C.count) (t : Fin (((F.A i).T j h).n+1))
    (z u : Gp) (e m : ℕ) (p w σ δ : ℝ) (f : ℝ → Gp) (ψ : ℝ → ℝ)
    (hδ : 0 < δ) (hlen : δ*4 ≤ ((2:ℝ)^e)/2)
    (hc : GlobalChart.Sampled F i x z j h t e m u p w)
    (hψ : ∀ y ∈ Icc 0 (((2:ℝ)^e)/2), ψ y ∈ Icc (min p w) (max p w) ∧
      f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧
      bodyTime (F.A i) j h t x (ψ y) - bodyTime (F.A i) j h t x (ψ 0) = σ*y) :
    ScaledSlot (F.A i) j h t x z (Icc (min p w) (max p w)) σ δ f ψ := by
  let A := F.A i
  let C := A.F j
  let T := A.T j h
  let arc := C.arc h T t
  have hgap := hc.2.2.2.2.1.gap
  have hm (y : ℝ) (hy : y ∈ Icc 0 4) : δ*y ∈ Icc 0 (((2:ℝ)^e)/2) :=
    ⟨mul_nonneg hδ.le hy.1,(mul_le_mul_of_nonneg_left hy.2 hδ.le).trans hlen⟩
  refine ⟨hgap,fun y hy => (hψ _ (hm y hy)).1,?_,?_⟩
  · intro y hy
    have hp := (hψ _ (hm y hy)).2.1
    have hd := (T.range t C.hM x).2.2 _ (hgap (hψ _ (hm y hy)).1)
    rw [path,RegularSheetStop.sheetValue,indicator_of_mem hd] at hp
    exact hp
  · let G := bodyTime A j h t x
    apply clock_inverse_derivative arc x G (bodyTime_deriv F i x j h t)
      (z:=G (ψ 0)) (v:=σ*δ)
    intro y hy
    obtain ⟨hy',_,hl⟩ := hψ _ (hm y hy)
    refine ⟨hgap hy',?_⟩
    exact (sub_eq_iff_eq_add'.mp hl).trans (by rw [mul_assoc σ δ])

theorem OnSlot.velocity {b : Five 10} {K M : ℝ} {F : Family b K M r B U} {l : F.Labels} {x : Base 10}
    {z : Gp} {e m : ℕ} {σ : ℝ} {f : ℝ → Gp}
    (hs : OnSlot F l x z e m σ f) {δ : ℝ} (hδ : 0 < δ)
    (hlen : δ*4 ≤ ((2:ℝ)^e)/2) :
    let i := l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    ∃ t d u p w, ∃ ψ : ℝ → ℝ, l.2.1.2.2 = .inr (t,d) ∧
      GlobalChart.Sampled F i x z j h t e m u p w ∧ f 0 = u ∧
      ψ 0 = originalUpperAffineComp z u j ∧
      ScaledSlot (F.A i) j h t x z (Icc (min p w) (max p w)) σ δ f ψ := by
  obtain ⟨t,d,_,u,p,w,ψ,ht,_,_,hc,_,h0,hψ0,_,hψ⟩ := hs
  exact ⟨t,d,u,p,w,ψ,ht,hc,h0,hψ0,rescale_signed F l.1 x _ _ t z u e m p w σ δ f ψ
    hδ hlen hc hψ⟩


#print axioms trace_of_owner
#print axioms selected_y_slot
#print axioms actual_y_slot
#print axioms rescale_signed
#print axioms OnSlot.velocity
end PaperII.XYChart
end
