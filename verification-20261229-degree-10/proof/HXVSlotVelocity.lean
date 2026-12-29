import HXVSlotRescaled

/-! The derivative on the assigned rescaled interval is the original
relative body velocity, with signed scaling factor σδ. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions

namespace PaperII.XVChart

private theorem body_scale (c : ℝ) (g v : Gp) :
    c • originalUpperBodyVelocity g v = originalUpperBodyVelocity g (c • v) := by
  funext i
  fin_cases i <;> simp [originalUpperBodyVelocity] <;> ring

variable {K M : ℝ} {b : Five 10}

theorem ScaledSlot.body {q : Fin 5 → ℝ} {A : Sheet b K M q}
    {j : Fin 6} {h : Fin (A.F j).C.count} {t : Fin ((A.T j h).n+1)}
    {x : Base 10} {z : Gp} {I : Set ℝ} {σ δ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}
    (H : ScaledSlot A j h t x z I σ δ f ψ) (y : ℝ) (hy : y ∈ Icc 0 4) :
    HasDerivWithinAt (fun s => f (δ*s))
      (originalUpperBodyVelocity (f (δ*y))
        (fun v => σ*δ * (A.F j).val h x (observed (.inl v)) (ψ (δ*y)))) (Icc 0 4) y := by
  let g := sheetPath A j h x
  let c := ((A.F j).arc h (A.T j h) t).v (x,ψ (δ*y))
  have hm := H.gap (H.member y hy)
  have hg : HasDerivAt g (deriv g (ψ (δ*y))) (ψ (δ*y)) :=
    ((A.F j).actual_germ h (A.T j h) t x _ hm).2.1.differentiableAt.hasDerivAt
  have hd := originalUpperRelativeFrame_body_derivative g z _ _ hg
  have hi := hd.scomp_hasDerivWithinAt y (H.inverse y hy)
  have he : (σ*δ/c) • originalAffineBodyCoordinates (g (ψ (δ*y))) (deriv g (ψ (δ*y))) =
      (fun v => σ*δ * (A.F j).val h x (observed (.inl v)) (ψ (δ*y))) := by
    funext v
    rw [Pi.smul_apply,smul_eq_mul,sheet_rate A j h t x _ hm]
    unfold c g
    ring
  rw [body_scale,he] at hi
  rw [H.relative y hy]
  exact hi.congr_of_mem H.relative hy

variable {r B : ℕ} {U : ℝ}

theorem rescale_signed (F : Family b K M r B U) (i : F.Target) (x : Base 10)
    (j : Fin 6) (h : Fin ((F.A i).F j).C.count) (t : Fin (((F.A i).T j h).n+1))
    (z u : Gp) (e m : ℕ) (p w σ δ : ℝ) (f : ℝ → Gp) (ψ : ℝ → ℝ)
    (hb : b.1.index = 3) (hδ : 0 < δ) (hlen : δ*4 ≤ ((2:ℝ)^e)/2)
    (hc : GlobalChart.Sampled F i x z j h t e m u p w)
    (hψ : ∀ y ∈ Icc 0 (((2:ℝ)^e)/2), ψ y ∈ Icc (min p w) (max p w) ∧
      f y = originalUpperRelativeFrame z (path ((F.A i).F j) h x (ψ y)) ∧ f y 3 = σ*y) :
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
  · apply PaperII.DChart.clock_inverse_derivative arc x (fun s => g s 3) (d_clock_deriv F i x j h t hb)
      (z:=z 3) (v:=σ*δ)
    intro y hy
    obtain ⟨hy',hf,hl⟩ := hψ _ (hm y hy)
    refine ⟨hgap hy',?_⟩
    have h1 : z 3 + f (δ*y) 3 = g (ψ (δ*y)) 3 := by
      rw [hf]
      exact congrFun (relative_comp z (g (ψ (δ*y)))) 3
    rw [← h1,hl,mul_assoc σ δ]

theorem OnSlot.velocity {F : Family b K M r B U} {l : F.Labels} {x : Base 10}
    {z : Gp} {e m : ℕ} {σ : ℝ} {f : ℝ → Gp}
    (hs : OnSlot F l x z e m σ f) (hb : b.1.index = 3) {δ : ℝ} (hδ : 0 < δ)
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

#print axioms ScaledSlot.body
#print axioms rescale_signed
#print axioms OnSlot.velocity
#print axioms body_scale
end PaperII.XVChart
