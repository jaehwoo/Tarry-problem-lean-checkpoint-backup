import DMotion
import HXASlot
import HXFBody
import HXTFrame
import DThreshold
import HXAJetSlot
import HXVSignificant
import HXYPhysicalBudget

/-! I1585–1588. Move by the inverse frame and base at the correction. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (left_deriv)
namespace PaperII.XAChart

def shearFrame (β τ : ℝ) : Gp := ![0,0,0,-β,-τ,0]

def move (x : Gp) (β τ : ℝ) := originalUpperAffineComp x (shearFrame β τ)

def based (x : ℝ → Gp) (β τ : ℝ → ℝ) (t : ℝ) :=
  originalUpperRelativeFrame (move (x 0) (β 0) (τ 0)) (move (x t) (β t) (τ t))

theorem change_bound {β τ B : ℝ} (ht : |β| ≤ B) (he : |τ| ≤ B) :
    ‖shearFrame β τ‖ ≤ B := by
  have hp := (abs_nonneg _).trans ht
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro i
  fin_cases i <;> simp [shearFrame,Real.norm_eq_abs,ht,he,hp]

theorem move_eq (x : Gp) (β τ : ℝ) :
    move x β τ = ![x 0, x 1-x 0*β, x 2-x 0*τ, x 3-β, x 4-τ, x 5] := by
  ext i
  fin_cases i <;> simp [move,shearFrame,originalUpperAffineComp,sub_eq_add_neg]

theorem based_zero (x : ℝ → Gp) (β τ : ℝ → ℝ) : based x β τ 0 = 0 :=
  originalUpperRelativeFrame_self _

theorem recover (x : ℝ → Gp) (β τ : ℝ → ℝ) (t : ℝ) :
    originalUpperAffineComp
      (originalUpperAffineComp (move (x 0) (β 0) (τ 0)) (based x β τ t))
      (shearFrame (-β t) (-τ t)) = x t := by
  rw [based,relative_comp,move_eq]
  ext i
  fin_cases i <;> simp [shearFrame,originalUpperAffineComp]

theorem level_eq (x : ℝ → Gp) (β τ : ℝ → ℝ) (t : ℝ) :
    based x β τ t 0 = x t 0 - x 0 0 := by
  have h := congrFun (recover x β τ t) 0
  change x 0 0 + 0 + based x β τ t 0 + 0 = x t 0 at h
  linarith only [h]

theorem move_deriv {x : ℝ → Gp} {β τ : ℝ → ℝ} {v : Gp} {dβ dτ t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt β dβ I t) (he : HasDerivWithinAt τ dτ I t)
    (hβ : v 1 = β t * v 0) (hτ : v 2 = τ t * v 0) :
    HasDerivWithinAt (fun y => move (x y) (β y) (τ y))
      (originalUpperBodyVelocity (move (x t) (β t) (τ t))
        ![v 0,0,0,v 3 - dβ,v 4 + β t*v 5 - dτ,v 5]) I t := by
  have h := hasDerivWithinAt_pi.mp hx
  simp only [move_eq]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact h 0
  · change HasDerivWithinAt (fun s => x s 1 - x s 0 * β s)
      (0 + x t 0 * (v 3-dβ)) I t
    convert (h 1).sub ((h 0).mul ht) using 1
    change _ = v 1 + x t 0 * v 3 - (v 0 * β t + x t 0 * dβ)
    rw [hβ]; ring
  · change HasDerivWithinAt (fun s => x s 2 - x s 0 * τ s)
      (0 + x t 0*(v 4 + β t*v 5 - dτ) + (x t 1 - x t 0*β t)*v 5) I t
    convert (h 2).sub ((h 0).mul he) using 1
    change _ = v 2 + x t 0 * v 4 + x t 1 * v 5 - (v 0 * τ t + x t 0 * dτ)
    rw [hτ]; ring
  · exact (h 3).sub ht
  · change HasDerivWithinAt (fun s => x s 4 - τ s)
      (v 4 + β t*v 5 - dτ + (x t 3 - β t)*v 5) I t
    convert (h 4).sub he using 1
    change _ = v 4 + x t 3 * v 5 - dτ
    ring
  · exact h 5

theorem based_deriv {x : ℝ → Gp} {β τ : ℝ → ℝ} {v : Gp} {dβ dτ t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt β dβ I t) (he : HasDerivWithinAt τ dτ I t)
    (hβ : v 1 = β t * v 0) (hτ : v 2 = τ t * v 0) :
    HasDerivWithinAt (based x β τ)
      (originalUpperBodyVelocity (based x β τ t)
        ![v 0,0,0,v 3 - dβ,v 4 + β t*v 5 - dτ,v 5]) I t :=
  left_deriv (originalUpperAffineInv (move (x 0) (β 0) (τ 0))) (move_deriv hx ht he hβ hτ)

#print axioms change_bound
#print axioms move_eq
#print axioms based_zero
#print axioms recover
#print axioms level_eq
#print axioms move_deriv
#print axioms based_deriv
end PaperII.XAChart
end

/-! I1585–1589 and II1592–1633. The signed a-clock has speed σδ. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperII.XVChart (ScaledSlot)
open PaperII.XFChart (firstRate)
namespace PaperII.XAChart

variable {K M : ℝ} {b : Five 10} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {i : Fin (A.F j).C.count}
    {t : Fin ((A.T j i).n+1)} {x : Base 10} {z : Gp} {I : Set ℝ}
    {σ δ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

theorem normal_clock (hb : b.1.index = 0) (s : ℝ)
    (hs : s ∈ Ioo ((A.T j i).left t x) ((A.T j i).right t x)) :
    slotRate A j i x s 0 = 1 := by
  obtain ⟨_,han,hvel⟩ := (A.F j).actual_germ i (A.T j i) t x s hs
  rw [bodyRate_eq _ _ _ _ han.differentiableAt.hasDerivAt] at hvel
  have hv : originalAffineBodyCoordinates (sheetPath A j i x s) (deriv (sheetPath A j i x) s)
      b.1.index = ((A.F j).arc i (A.T j i) t).v (x,s) := hvel
  rw [hb] at hv
  rw [slotRate,sheet_rate A j i t x s hs,hv,div_self (((A.F j).arc i (A.T j i) t).nz x s hs)]

def aRate (u du : Gp) : Gp := ![1,0,0,u 3 - du 1,u 4 + u 1*u 5 - du 2,u 5]

def aPath (A : Sheet b K M q) (j : Fin 6) (i : Fin (A.F j).C.count) (x : Base 10)
    (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ : ℝ) :=
  based (fun y => f (δ*y)) (fun y => slotRate A j i x (ψ (δ*y)) 1)
    (fun y => slotRate A j i x (ψ (δ*y)) 2)

theorem scaled_body (h : ScaledSlot A j i t x z I σ δ f ψ) (hb : b.1.index = 0)
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    let s := ψ (δ*y)
    let g := aPath A j i x f ψ δ
    HasDerivWithinAt g (originalUpperBodyVelocity (g y)
      ((σ*δ) • aRate (slotRate A j i x s) (firstRate A j i x s))) (Icc 0 4) y := by
  intro s g
  let u := slotRate A j i x s
  let du := firstRate A j i x s
  let v : Gp := fun l => σ*δ * u l
  have hu : u 0 = 1 := normal_clock hb _ (h.gap (h.member y hy))
  have hv (l : Fin 6) : v l = u l * v 0 := by simp only [v,hu,mul_one]; ring
  have hs (l : Fin 6) : HasDerivWithinAt (fun a => slotRate A j i x (ψ (δ*a)) l)
      (σ*δ*du l) (Icc 0 4) y := h.observed_step y hy (.inl l) 0
  have hx : HasDerivWithinAt (fun a => f (δ*a)) (originalUpperBodyVelocity (f (δ*y)) v)
      (Icc 0 4) y := h.body y hy
  have hd := based_deriv hx (hs 1) (hs 2) (hv 1) (hv 2)
  have he : ![v 0,0,0,v 3-σ*δ*du 1,v 4+u 1*v 5-σ*δ*du 2,v 5] =
      (σ*δ) • aRate u du := by
    ext l
    fin_cases l <;> simp [v,hu,aRate] <;> ring
  change HasDerivWithinAt g (originalUpperBodyVelocity (g y) ((σ*δ) • aRate u du)) (Icc 0 4) y
  rw [← he]
  exact hd

theorem aPath_level {J : CoefficientSpace 10} {H : ℝ}
    (A : Sheet b K M q) (j : Fin 6) (i : Fin (A.F j).C.count) (x : Base 10)
    (h : ATrace K H J σ f) (hδ : 0 < δ) (hl : δ*4 ≤ H/2)
    (ψ : ℝ → ℝ) (y : ℝ) (hy : y ∈ Icc 0 4) :
    aPath A j i x f ψ δ y 0 = σ*δ*y := by
  have hH : 0 ≤ H := by linarith
  have hm : δ*y ∈ Icc 0 (H/2) :=
    ⟨mul_nonneg hδ.le hy.1,(mul_le_mul_of_nonneg_left hy.2 hδ.le).trans hl⟩
  rw [aPath,level_eq,h.level _ hm,mul_zero,h.u_level hH,sub_zero,mul_assoc]

#print axioms normal_clock
#print axioms scaled_body
#print axioms aPath_level
end PaperII.XAChart
end

/-! The three varying body rates in the order D, Ty, Tz. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
namespace PaperII.XAChart

structure RefRates where
  d : ℝ
  e : ℝ
  f : ℝ

def RefRates.u (p : RefRates) (H : ℝ) := H * |p.d|
def RefRates.w (p : RefRates) (H : ℝ) := H * |p.f|
def RefRates.U (p : RefRates) (H : ℝ) := max 1 (p.u H)
def RefRates.W (p : RefRates) (H : ℝ) := max 1 (p.w H)
def Valid (B : ℝ) (p : RefRates) :=
  |p.d| ≤ B ∧ |p.e| ≤ B ∧ |p.f| ≤ B ∧ 1 ≤ B * |p.e|

def Portion (p : RefRates) (f : ℝ → Gp) (s w B ε : ℝ) : Prop :=
  ∃ (g : ℝ → Gp) (d e a : ℝ → ℝ) (l : Gp),
    g 0 = 0 ∧ ‖l‖ ≤ B ∧
    ∀ t ∈ Set.Icc (0:ℝ) 4,
      HasDerivWithinAt g (originalUpperBodyVelocity (g t) ![w,0,0,w*d t,w*e t,w*a t])
        (Set.Icc (0:ℝ) 4) t ∧
      Rel ε (d t) p.d ∧ Rel ε (e t) p.e ∧ Rel ε (a t) p.f ∧
      g t 0 = w*t ∧ ∃ u : Gp, ‖u‖ ≤ B ∧
        f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) u

def PathInput (H K B : ℝ) (p : RefRates) (σ : ℝ) (J : CoefficientSpace 10) : Prop :=
  ∃ f : ℝ → Gp, ATrace K H J σ f ∧
    ∀ s : ℝ, 0 < s → s*4 ≤ H/2 → 8*s*B^2 ≤ B⁻¹*H →
      Portion p f s (σ*s) B B⁻¹
end PaperII.XAChart
end


/-! Uniform control at the selected anchor in the signed a clock.
No division by a reference coefficient occurs. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout

open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.XVChart (ScaledSlot)
open PaperII.XFChart (firstRate)
namespace PaperII.XAChart
section Freeze
variable {r e : ℕ} {K M U : ℝ} {b : Five 10} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 10} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

/-- Freeze against the actual assigned anchor, with no lower bound on
the reference magnitude. -/
private theorem slot_rel (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e) (w : RosterExpr 10)
    (hw : ∀ s ∈ I, w.legal ((A.F j).C.sectionMap h) b.1.index (pack x s))
    (hj : ∀ y ∈ I, ∀ s ∈ I, |(A.F j).val h x (jet w 1) s| ≤
      (2*U/2^e)^1 * (U * |(A.F j).val h x w y|))
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    Rel ε ((A.F j).val h x w (ψ (δ*y))) ((A.F j).val h x w (ψ 0)) := by
  let g := fun s => (A.F j).val h x w (ψ (δ*s))
  let d := fun s => (A.F j).val h x (jet w 1) (ψ (δ*s))
  have hd (s : ℝ) (hs : s ∈ Icc 0 4) : HasDerivWithinAt g (σ*δ * d s) (Icc 0 4) s :=
    S.step s hs w (hw _ (S.member s hs)) 0
  have hb (s : ℝ) (hs : s ∈ Icc 0 4) : |d s| ≤ (2*U/2^e) * (U * |g 0|) := by
    simpa only [pow_one] using hj _ (S.member 0 ⟨le_rfl,by norm_num⟩) _ (S.member s hs)
  simpa only [g,mul_zero] using rel_of_jet hd hb hsmall (by positivity) y hy

theorem AllJets.joint_rel (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hr : 1 ≤ r) (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e)
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 7) :
    Rel ε ((A.F j).val h x (PaperII.XAChart.joint 10 v) (ψ (δ*y)))
      ((A.F j).val h x (PaperII.XAChart.joint 10 v) (ψ 0)) :=
  slot_rel S hsmall (PaperII.XAChart.joint 10 v)
    (fun s hs => joint_legal (A.F j) h (A.T j h) t x s (S.gap hs) v)
    (fun a ha => H.joint v a ha 1 hr) y hy


def gaugeRate (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 10)
    (s : ℝ) : Gp := aRate (slotRate A j h x s) (firstRate A j h x s)

theorem AllJets.freeze (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hr : 1 ≤ r)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e)
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 6) :
    Rel ε (gaugeRate A j h x (ψ (δ*y)) v) (gaugeRate A j h x (ψ 0) v) := by
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((by positivity : 0 ≤ 8*|σ*δ| * U^2).trans hsmall) (by positivity)
  fin_cases v
  · exact show Rel ε 1 1 from by simp [PaperII.DChart.Rel,he]
  · exact show Rel ε 0 0 from by simp [PaperII.DChart.Rel]
  · exact show Rel ε 0 0 from by simp [PaperII.DChart.Rel]
  · exact H.joint_rel S hr hsmall y hy 5
  · exact H.joint_rel S hr hsmall y hy 6
  · exact H.toD.rate_rel S hr hsmall y hy 5

theorem AllJets.freeze_scaled (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hr : 1 ≤ r)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e)
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 6) :
    Rel ε ((σ*δ) * gaugeRate A j h x (ψ (δ*y)) v) ((σ*δ) * gaugeRate A j h x (ψ 0) v) :=
  (H.freeze S hr hsmall y hy v).mul _

theorem AllJets.gauge_bound (H : AllJets A j h x r U e I)
    (s : ℝ) (hs : s ∈ I) (y : ℝ) (hy : y ∈ I) (v : Fin 6) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    |gaugeRate A j h x s v| ≤ U * |gaugeRate A j h x y v| := by
  rcases hv with rfl|rfl|rfl
  · simpa only [pow_zero,one_mul] using H.joint 5 y hy 0 (Nat.zero_le _) s hs
  · simpa only [pow_zero,one_mul] using H.joint 6 y hy 0 (Nat.zero_le _) s hs
  · simpa only [pow_zero,one_mul] using H.rates 5 y hy 0 (Nat.zero_le _) s hs

def gaugeSpan (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 10) (e : ℕ) (I : Set ℝ) (i : Fin 6) :=
  (2:ℝ)^e * sSup ((fun y => |gaugeRate A j h x y i|) '' I)

theorem AllJets.gauge_span (H : AllJets A j h x r U e I) {B : ℝ} (hU : U ≤ B)
    (y : ℝ) (hy : y ∈ I) (v : Fin 6) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    Span B ((2:ℝ)^e)
      (gaugeRate A j h x y v) (gaugeSpan A j h x e I v) := by
  let g := fun s => gaugeRate A j h x s v
  let S := (fun s => |g s|) '' I
  have hu : B*|g y| ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    exact (H.gauge_bound s hs y hy v hv).trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))
  have hm : |g y| ∈ S := ⟨y,hy,rfl⟩
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ hm) (by positivity),?_⟩
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (csSup_le ⟨_,hm⟩ hu) (by positivity)

end Freeze
#print axioms slot_rel
#print axioms AllJets.joint_rel
#print axioms AllJets.freeze
#print axioms AllJets.freeze_scaled
#print axioms AllJets.gauge_bound
#print axioms AllJets.gauge_span
end PaperII.XAChart
end

/-! Relative approximation on the actual selected a slot. Keep its
corrected anchor fixed while varying the spacing. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets
open PaperII.XVChart (signed_rate_bound)

open PaperII.XFChart (firstRate)
namespace PaperII.XAChart

variable {K M U V B : ℝ} {b : Five 10} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 10} {r e : ℕ} {I : Set ℝ}
    {C : Five 10 → ℝ}

def refRates (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 10) (s : ℝ) : RefRates :=
  let w := gaugeRate A j h x s
  ⟨w 3,w 4,w 5⟩

private theorem power_bound (hV : 2 ≤ V) (hB : V^5 ≤ B) : 4*V^3 ≤ B := by
  have h : 4 ≤ V^2 := by nlinarith
  calc
    _ ≤ V^2*V^3 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = V^5 := by ring
    _ ≤ _ := hB

private theorem initial_move_bound {u : Gp} {τ η : ℝ}
    (hV : 2 ≤ V) (hB : V^5 ≤ B) (hu : ‖u‖ ≤ 1/2)
    (ht : |τ| ≤ V) (he : |η| ≤ V) : ‖move u τ η‖ ≤ B := by
  have hp : V ≤ V^3 := by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ V) (show 1 ≤ 3 by decide)
  have h : 1+V+V ≤ B := by linarith only [power_bound hV hB,hp,hV]
  have h0 (k : Fin 6) : |u k| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm u k).trans (hu.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have hb (k : Fin 6) := (h0 k).trans (show 1 ≤ B by linarith only [h,hV])
  have h1 (z : ℝ) (hz : |z| ≤ V) : |u 0 * z| ≤ V := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h0 0)).trans hz
  rw [move_eq]
  apply (pi_norm_le_iff_of_nonneg (by linarith only [h,hV] : 0 ≤ B)).mpr
  intro k
  rw [Real.norm_eq_abs]
  fin_cases k
  · exact hb 0
  · exact (abs_sub _ _).trans ((add_le_add (h0 1) (h1 _ ht)).trans (by linarith only [h,hV]))
  · exact (abs_sub _ _).trans ((add_le_add (h0 2) (h1 _ he)).trans (by linarith only [h,hV]))
  · exact (abs_sub _ _).trans ((add_le_add (h0 3) ht).trans (by linarith only [h,hV]))
  · exact (abs_sub _ _).trans ((add_le_add (h0 4) he).trans (by linarith only [h,hV]))
  · exact hb 5

theorem AllJets.rate_bounds (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hc : ComparisonBound 10 r K U C V) (hB : V^5 ≤ B)
    (y : ℝ) (hy : y ∈ I) :
    let p := refRates A j h x y
    |p.d| ≤ B ∧ |p.e| ≤ B ∧ |p.f| ≤ B := by
  let a := slotRate A j h x y
  let d := firstRate A j h x y
  let H := (2:ℝ)^e
  have hV : 2 ≤ V := by linarith only [hc.pivot,hK]
  have hUV : U ≤ V := by linarith only [hU,hc.comparison]
  have h1 : 1 ≤ H := one_le_pow₀ (by norm_num)
  have h2 : 0 < H := zero_lt_one.trans_le h1
  have h3 : V ≤ V^3 := by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ V) (show 1 ≤ 3 by decide)
  have h4 := pow_le_pow_right₀ (by linarith : 1 ≤ V) (show 2 ≤ 3 by decide)
  have h5 := power_bound hV hB
  have haz (i : Fin 6) : |a i| ≤ V := (signed_rate_bound hest hK y hy i).trans (hc.speed b)
  have hp (i : Fin 6) : |d i| ≤ 2*V^3 := by
    have hpi := ha.rates i y hy 1 hr y hy
    rw [pow_one] at hpi
    have h6 : 2*U/H ≤ 2*V :=
      (div_le_self (by positivity) h1).trans (by linarith only [hUV])
    calc
      _ ≤ (2*U/H)*(U*|a i|) := hpi
      _ ≤ 2*V*(V*V) := mul_le_mul h6
        (mul_le_mul hUV (haz i) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hmul : |a 1*a 5| ≤ V^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (haz 1) (haz 5) (abs_nonneg _) (by positivity)
  change |a 3 - d 1| ≤ B ∧ |a 4 + a 1*a 5 - d 2| ≤ B ∧ |a 5| ≤ B
  refine ⟨?_,?_,(haz 5).trans (by linarith only [hV,h3,h5])⟩
  · exact (abs_sub _ _).trans ((add_le_add (haz 3) (hp 1)).trans
      (by linarith only [h3,h5,hV]))
  · exact (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (haz 4) hmul)) (hp 2)).trans (by linarith only [h3,h4,h5]))

#print axioms power_bound
#print axioms initial_move_bound
#print axioms AllJets.rate_bounds

variable {σ : ℝ} {N m : ℕ}
    {F : Family b K M r N U} {l : F.Labels} {z : Gp}
    {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 10}

theorem OnJetSlot.path_input (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : ATrace K ((2:ℝ)^e) J σ f) (hb : b.1.index = 0)
    (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hc : ComparisonBound 10 r K U C V) (hB : V^5 ≤ B) :
    let p := refRates (F.A l.1) l.2.1.1 l.2.1.2.1 x (ψ 0)
    PathInput ((2:ℝ)^e) K B p σ J ∧ |p.d| ≤ B ∧ |p.e| ≤ B ∧ |p.f| ≤ B := by
  refine ⟨⟨f,ht,?_⟩,?_⟩
  · intro s hδ hlen hsmall
    obtain ⟨t,_,u,p,q,_,hm,hj,_,_,hv⟩ := hs.velocity hb hδ hlen
    let A := F.A l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    let a := fun y => slotRate A j h x (ψ (s*y))
    let g := fun y => gaugeRate A j h x (ψ (s*y))
    let X := fun y => f (s*y)
    let τ := fun y => a y 1
    let η := fun y => a y 2
    have hV : 2 ≤ V := by linarith only [hc.pivot,hK]
    have hvb : V ≤ B := by
      have h' := pow_le_pow_right₀ (by linarith : 1 ≤ V) (show 1 ≤ 5 by decide)
      rw [pow_one] at h'
      exact h'.trans hB
    have hab (y : ℝ) (hy : y ∈ Icc 0 4) (i : Fin 6) : |a y i| ≤ V :=
      (signed_rate_bound hm.2.2.2.2.1 hK _ (hv.member y hy) i).trans (hc.speed b)
    have h0 : ‖X 0‖ ≤ 1/2 := by simpa only [X,mul_zero] using ht.initial
    have h00 := hab 0 ⟨le_rfl,by norm_num⟩
    refine ⟨aPath A j h x f ψ s,fun y => g y 3,fun y => g y 4,fun y => g y 5,
      move (X 0) (τ 0) (η 0),based_zero X τ η,
      initial_move_bound hV hB h0 (h00 1) (h00 2),?_⟩
    intro y hy
    have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,ht.sign,Real.sqrt_one]
    have hfreeze : 8*|σ*s| *U^2 ≤ B⁻¹*(2:ℝ)^e := by
      rw [abs_mul,hσ,one_mul,abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU
        (by linarith only [hU,hc.comparison,hvb] : U ≤ B) 2) (by positivity)).trans hsmall
    have hrel := hj.freeze hv hr hfreeze y hy
    refine ⟨?_,hrel 3,hrel 4,hrel 5,aPath_level A j h x ht hδ hlen ψ y hy,
      shearFrame (-τ y) (-η y),?_,(recover X τ η y).symm⟩
    · have he : ![σ*s,0,0,σ*s*g y 3,σ*s*g y 4,σ*s*g y 5] = (σ*s) • g y := by
        ext i
        fin_cases i <;> simp [g,gaugeRate,aRate]
      rw [he]
      exact scaled_body hv hb y hy
    · apply change_bound
      · rw [abs_neg]
        exact (hab y hy 1).trans hvb
      · rw [abs_neg]
        exact (hab y hy 2).trans hvb
  · obtain ⟨_,_,_,_,_,_,_,_,_,hm,hj,_,_,_,_,hψ⟩ := hs
    exact hj.rate_bounds hm.2.2.2.2.1 hr hK hU hc hB _ (hψ 0 ⟨le_rfl,by positivity⟩).1

#print axioms OnJetSlot.path_input
end PaperII.XAChart
end


/-! I1596–1609. The primitive clock fixes the Ty body rate, including
when the ordinary e coordinate is nonlinear. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperII.XVChart (ScaledSlot)
open PaperII.XFChart (firstRate)
namespace PaperII.XYChart

variable {K M : ℝ} {b : Five 10} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {i : Fin (A.F j).C.count}
    {t : Fin ((A.T j i).n+1)} {x : Base 10} {z : Gp} {I : Set ℝ}
    {σ δ : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

theorem normal_clock (hb : b.1.index = 4) (s : ℝ)
    (hs : s ∈ Ioo ((A.T j i).left t x) ((A.T j i).right t x)) :
    slotRate A j i x s 4 = 1 := by
  obtain ⟨_,han,hvel⟩ := (A.F j).actual_germ i (A.T j i) t x s hs
  rw [bodyRate_eq _ _ _ _ han.differentiableAt.hasDerivAt] at hvel
  have hv : originalAffineBodyCoordinates (sheetPath A j i x s) (deriv (sheetPath A j i x) s)
      b.1.index = ((A.F j).arc i (A.T j i) t).v (x,s) := hvel
  rw [hb] at hv
  rw [slotRate,sheet_rate A j i t x s hs,hv,div_self (((A.F j).arc i (A.T j i) t).nz x s hs)]

def yRate (u du : Gp) : Gp := ![u 0+du 2,u 1-u 2*u 3,0,u 3,1,u 5]

def yPath (A : Sheet b K M q) (j : Fin 6) (i : Fin (A.F j).C.count) (x : Base 10)
    (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ : ℝ) :=
  based (fun y => f (δ*y)) (fun y => slotRate A j i x (ψ (δ*y)) 2)

theorem scaled_body (h : ScaledSlot A j i t x z I σ δ f ψ) (hb : b.1.index = 4)
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    let s := ψ (δ*y)
    let g := yPath A j i x f ψ δ
    HasDerivWithinAt g (originalUpperBodyVelocity (g y)
      ((σ*δ) • yRate (slotRate A j i x s) (firstRate A j i x s))) (Icc 0 4) y := by
  intro s g
  let u := slotRate A j i x s
  let du := firstRate A j i x s
  let v : Gp := fun l => σ*δ * u l
  have hu : u 4 = 1 := normal_clock hb _ (h.gap (h.member y hy))
  have hv (l : Fin 6) : v l = u l * v 4 := by simp only [v,hu,mul_one]; ring
  have hs (l : Fin 6) : HasDerivWithinAt (fun a => slotRate A j i x (ψ (δ*a)) l)
      (σ*δ*du l) (Icc 0 4) y := h.observed_step y hy (.inl l) 0
  have hx : HasDerivWithinAt (fun a => f (δ*a)) (originalUpperBodyVelocity (f (δ*y)) v)
      (Icc 0 4) y := h.body y hy
  have hd := based_deriv hx (hs 2) (hv 2)
  have he : ![v 0+σ*δ*du 2,v 1-u 2*v 3,0,v 3,v 4,v 5] =
      (σ*δ) • yRate u du := by
    ext l
    fin_cases l <;> simp [v,hu,yRate] <;> ring
  change HasDerivWithinAt g (originalUpperBodyVelocity (g y) ((σ*δ) • yRate u du)) (Icc 0 4) y
  rw [← he]
  exact hd

#print axioms normal_clock
#print axioms scaled_body
end PaperII.XYChart
end


/-! Uniform control at the selected anchor in the signed Ty clock.
No division by a reference coefficient occurs. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout

open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.XVChart (ScaledSlot)
open PaperII.XFChart (firstRate)
namespace PaperII.XYChart
section Freeze
variable {r e : ℕ} {K M U : ℝ} {b : Five 10} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 10} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

/-- Freeze against the actual assigned anchor, with no lower bound on
the reference magnitude. -/
private theorem slot_rel (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e) (w : RosterExpr 10)
    (hw : ∀ s ∈ I, w.legal ((A.F j).C.sectionMap h) b.1.index (pack x s))
    (hj : ∀ y ∈ I, ∀ s ∈ I, |(A.F j).val h x (jet w 1) s| ≤
      (2*U/2^e)^1 * (U * |(A.F j).val h x w y|))
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    Rel ε ((A.F j).val h x w (ψ (δ*y))) ((A.F j).val h x w (ψ 0)) := by
  let g := fun s => (A.F j).val h x w (ψ (δ*s))
  let d := fun s => (A.F j).val h x (jet w 1) (ψ (δ*s))
  have hd (s : ℝ) (hs : s ∈ Icc 0 4) : HasDerivWithinAt g (σ*δ * d s) (Icc 0 4) s :=
    S.step s hs w (hw _ (S.member s hs)) 0
  have hb (s : ℝ) (hs : s ∈ Icc 0 4) : |d s| ≤ (2*U/2^e) * (U * |g 0|) := by
    simpa only [pow_one] using hj _ (S.member 0 ⟨le_rfl,by norm_num⟩) _ (S.member s hs)
  simpa only [g,mul_zero] using rel_of_jet hd hb hsmall (by positivity) y hy

theorem AllJets.joint_rel (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hr : 1 ≤ r) (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e)
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 9) :
    Rel ε ((A.F j).val h x (PaperII.XYChart.joint 10 v) (ψ (δ*y)))
      ((A.F j).val h x (PaperII.XYChart.joint 10 v) (ψ 0)) :=
  slot_rel S hsmall (PaperII.XYChart.joint 10 v)
    (fun s hs => joint_legal (A.F j) h (A.T j h) t x s (S.gap hs) v)
    (fun a ha => H.joint v a ha 1 hr) y hy


def gaugeRate (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 10)
    (s : ℝ) : Gp := yRate (slotRate A j h x s) (firstRate A j h x s)

theorem AllJets.freeze (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hr : 1 ≤ r)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e)
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 6) :
    Rel ε (gaugeRate A j h x (ψ (δ*y)) v) (gaugeRate A j h x (ψ 0) v) := by
  have he : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((by positivity : 0 ≤ 8*|σ*δ| * U^2).trans hsmall) (by positivity)
  fin_cases v
  · exact H.joint_rel S hr hsmall y hy 7
  · exact H.joint_rel S hr hsmall y hy 8
  · exact show Rel ε 0 0 from by simp [PaperII.DChart.Rel]
  · exact H.toA.toD.rate_rel S hr hsmall y hy 3
  · exact show Rel ε 1 1 from by simp [PaperII.DChart.Rel,he]
  · exact H.toA.toD.rate_rel S hr hsmall y hy 5

theorem AllJets.freeze_scaled (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hr : 1 ≤ r)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e)
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 6) :
    Rel ε ((σ*δ) * gaugeRate A j h x (ψ (δ*y)) v) ((σ*δ) * gaugeRate A j h x (ψ 0) v) :=
  (H.freeze S hr hsmall y hy v).mul _

theorem AllJets.gauge_bound (H : AllJets A j h x r U e I)
    (s : ℝ) (hs : s ∈ I) (y : ℝ) (hy : y ∈ I) (v : Fin 6) (hv : v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 5) :
    |gaugeRate A j h x s v| ≤ U * |gaugeRate A j h x y v| := by
  rcases hv with rfl|rfl|rfl|rfl
  · simpa only [pow_zero,one_mul] using H.joint 7 y hy 0 (Nat.zero_le _) s hs
  · simpa only [pow_zero,one_mul] using H.joint 8 y hy 0 (Nat.zero_le _) s hs
  · simpa only [pow_zero,one_mul] using H.rates 3 y hy 0 (Nat.zero_le _) s hs
  · simpa only [pow_zero,one_mul] using H.rates 5 y hy 0 (Nat.zero_le _) s hs

def gaugeSpan (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 10) (e : ℕ) (I : Set ℝ) (i : Fin 6) :=
  (2:ℝ)^e * sSup ((fun y => |gaugeRate A j h x y i|) '' I)

theorem AllJets.gauge_span (H : AllJets A j h x r U e I) {B : ℝ} (hU : U ≤ B)
    (y : ℝ) (hy : y ∈ I) (v : Fin 6) (hv : v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 5) :
    Span B ((2:ℝ)^e)
      (gaugeRate A j h x y v) (gaugeSpan A j h x e I v) := by
  let g := fun s => gaugeRate A j h x s v
  let S := (fun s => |g s|) '' I
  have hu : B*|g y| ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    exact (H.gauge_bound s hs y hy v hv).trans (mul_le_mul_of_nonneg_right hU (abs_nonneg _))
  have hm : |g y| ∈ S := ⟨y,hy,rfl⟩
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ hm) (by positivity),?_⟩
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (csSup_le ⟨_,hm⟩ hu) (by positivity)

end Freeze
#print axioms slot_rel
#print axioms AllJets.joint_rel
#print axioms AllJets.freeze
#print axioms AllJets.freeze_scaled
#print axioms AllJets.gauge_bound
#print axioms AllJets.gauge_span
end PaperII.XYChart
end

/-! Relative approximation on the actual selected Ty slot. Keep its
corrected anchor fixed while varying the spacing. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets
open PaperII.XVChart (signed_rate_bound)

open PaperII.XFChart (firstRate)
namespace PaperII.XYChart

variable {K M U V B : ℝ} {b : Five 10} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 10} {r e : ℕ} {I : Set ℝ}
    {C : Five 10 → ℝ}

def Portion (p : Gp) (f : ℝ → Gp) (s w B ε : ℝ) : Prop :=
  ∃ (g r : ℝ → Gp) (τ : ℝ → ℝ) (l : Gp),
    g 0 = 0 ∧ ‖l‖ ≤ B ∧ l = move (f 0) (τ 0) ∧
    ∀ t ∈ Icc (0:ℝ) 4,
      HasDerivWithinAt g (originalUpperBodyVelocity (g t) (w • r t)) (Icc (0:ℝ) 4) t ∧
      r t 2 = 0 ∧ r t 4 = 1 ∧ (∀ i, PaperII.DChart.Rel ε (r t i) (p i)) ∧
      |τ t| ≤ B ∧ ‖shearFrame (-τ t)‖ ≤ B ∧
      f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) (shearFrame (-τ t))

def PathInput (H K B : ℝ) (p : Gp) (σ : ℝ) (J : CoefficientSpace 10) : Prop :=
  ∃ f : ℝ → Gp, YTrace K H J σ f ∧
    ∀ s : ℝ, 0 < s → s*4 ≤ H/2 → 8*s*B^2 ≤ B⁻¹*H →
      Portion p f s (σ*s) B B⁻¹

private theorem power_bound (hV : 2 ≤ V) (hB : V^5 ≤ B) : 4*V^3 ≤ B := by
  have h : 4 ≤ V^2 := by nlinarith
  calc
    _ ≤ V^2*V^3 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = V^5 := by ring
    _ ≤ _ := hB

private theorem initial_move_bound {u : Gp} {τ : ℝ}
    (hV : 2 ≤ V) (hB : V^5 ≤ B) (hu : ‖u‖ ≤ 1/2)
    (ht : |τ| ≤ V) : ‖move u τ‖ ≤ B := by
  have hp : V ≤ V^3 := by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ V) (show 1 ≤ 3 by decide)
  have h : 1+V+V ≤ B := by linarith only [power_bound hV hB,hp,hV]
  have h0 (k : Fin 6) : |u k| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm u k).trans (hu.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have hb (k : Fin 6) := (h0 k).trans (show 1 ≤ B by linarith only [h,hV])
  rw [move_eq]
  apply (pi_norm_le_iff_of_nonneg (by linarith only [h,hV] : 0 ≤ B)).mpr
  intro k
  rw [Real.norm_eq_abs]
  fin_cases k
  · exact (abs_add_le _ _).trans ((add_le_add (h0 0) ht).trans (by linarith only [h,hV]))
  · exact hb 1
  · exact hb 2
  · exact hb 3
  · exact hb 4
  · exact hb 5

theorem AllJets.rate_bounds (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hc : ComparisonBound 10 r K U C V) (hB : V^5 ≤ B)
    (y : ℝ) (hy : y ∈ I) :
    let p := gaugeRate A j h x y
    (∀ i, |p i| ≤ B) := by
  let a := slotRate A j h x y
  let d := firstRate A j h x y
  let H := (2:ℝ)^e
  have hV : 2 ≤ V := by linarith only [hc.pivot,hK]
  have hUV : U ≤ V := by linarith only [hU,hc.comparison]
  have h1 : 1 ≤ H := one_le_pow₀ (by norm_num)
  have h2 : 0 < H := zero_lt_one.trans_le h1
  have h3 : V ≤ V^3 := by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ V) (show 1 ≤ 3 by decide)
  have h4 := pow_le_pow_right₀ (by linarith : 1 ≤ V) (show 2 ≤ 3 by decide)
  have h5 := power_bound hV hB
  have haz (i : Fin 6) : |a i| ≤ V := (signed_rate_bound hest hK y hy i).trans (hc.speed b)
  have hp (i : Fin 6) : |d i| ≤ 2*V^3 := by
    have hpi := ha.rates i y hy 1 hr y hy
    rw [pow_one] at hpi
    have h6 : 2*U/H ≤ 2*V :=
      (div_le_self (by positivity) h1).trans (by linarith only [hUV])
    calc
      _ ≤ (2*U/H)*(U*|a i|) := hpi
      _ ≤ 2*V*(V*V) := mul_le_mul h6
        (mul_le_mul hUV (haz i) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hmul : |a 2*a 3| ≤ V^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (haz 2) (haz 3) (abs_nonneg _) (by positivity)
  have hv : V ≤ B := by linarith only [h3,h5,hV]
  intro p i
  fin_cases i
  · exact (abs_add_le (a 0) (d 2)).trans ((add_le_add (haz 0) (hp 2)).trans
      (by linarith only [h3,h5,hV]))
  · exact (abs_sub (a 1) (a 2*a 3)).trans ((add_le_add (haz 1) hmul).trans
      (by linarith only [h3,h4,h5,hV]))
  · exact show |(0:ℝ)| ≤ B from by rw [abs_zero]; linarith only [hV,hv]
  · exact (haz 3).trans hv
  · exact show |(1:ℝ)| ≤ B from by rw [abs_one]; linarith only [hV,hv]
  · exact (haz 5).trans hv

#print axioms power_bound
#print axioms initial_move_bound
#print axioms AllJets.rate_bounds

variable {σ : ℝ} {N m : ℕ}
    {F : Family b K M r N U} {l : F.Labels} {z : Gp}
    {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 10}

theorem OnJetSlot.path_input (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hb : b.1.index = 4)
    (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hc : ComparisonBound 10 r K U C V) (hB : V^5 ≤ B) :
    let p := gaugeRate (F.A l.1) l.2.1.1 l.2.1.2.1 x (ψ 0)
    PathInput ((2:ℝ)^e) K B p σ J ∧ (∀ i, |p i| ≤ B) := by
  refine ⟨⟨f,ht,?_⟩,?_⟩
  · intro s hδ hlen hsmall
    obtain ⟨t,_,u,p,q,_,hm,hj,_,_,hv⟩ := hs.velocity hδ hlen
    let A := F.A l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    let a := fun y => slotRate A j h x (ψ (s*y))
    let g := fun y => gaugeRate A j h x (ψ (s*y))
    let X := fun y => f (s*y)
    let τ := fun y => a y 2
    have hV : 2 ≤ V := by linarith only [hc.pivot,hK]
    have hvb : V ≤ B := by
      have h' := pow_le_pow_right₀ (by linarith : 1 ≤ V) (show 1 ≤ 5 by decide)
      rw [pow_one] at h'
      exact h'.trans hB
    have hab (y : ℝ) (hy : y ∈ Icc 0 4) (i : Fin 6) : |a y i| ≤ V :=
      (signed_rate_bound hm.2.2.2.2.1 hK _ (hv.member y hy) i).trans (hc.speed b)
    have h0 : ‖X 0‖ ≤ 1/2 := by simpa only [X,mul_zero] using ht.initial
    have h00 := hab 0 ⟨le_rfl,by norm_num⟩
    refine ⟨yPath A j h x f ψ s,g,τ,move (X 0) (τ 0),based_zero X τ,
      initial_move_bound hV hB h0 (h00 2),by simp only [X,mul_zero],?_⟩
    intro y hy
    have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,ht.sign,Real.sqrt_one]
    have hfreeze : 8*|σ*s| *U^2 ≤ B⁻¹*(2:ℝ)^e := by
      rw [abs_mul,hσ,one_mul,abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU
        (by linarith only [hU,hc.comparison,hvb] : U ≤ B) 2) (by positivity)).trans hsmall
    have hrel := hj.freeze hv hr hfreeze y hy
    refine ⟨scaled_body hv hb y hy,rfl,rfl,hrel,
      (hab y hy 2).trans hvb,?_,(recover X τ y).symm⟩
    apply change_bound
    rw [abs_neg]
    exact (hab y hy 2).trans hvb
  · obtain ⟨_,_,_,_,_,_,_,_,_,hm,hj,_,_,_,_,hψ⟩ := hs
    exact hj.rate_bounds hm.2.2.2.2.1 hr hK hU hc hB _ (hψ 0 ⟨le_rfl,by positivity⟩).1

#print axioms OnJetSlot.path_input
end PaperII.XYChart
end

/-! The numerator loses all dependence on τ and τ′. This equality
must precede the relative comparison, including when it vanishes. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.XVChart (ScaledSlot)
open PaperII.XFChart (firstRate)
namespace PaperII.XYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 10} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 10} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

def numerator (u v : Gp) : ℝ :=
  v 3*u 1-u 3*v 1-u 3*u 3*u 0

def betaPrime (u v : Gp) : ℝ :=
  v 1 - (v 2*u 3+u 2*v 3)

def slope (u v : Gp) : ℝ :=
  (v 3 * yRate u v 1 - u 3 * betaPrime u v)/(yRate u v 1)^2

theorem quotient_identity (u v : Gp) (hb : yRate u v 1 ≠ 0) :
    (slope u v - (u 3/yRate u v 1)^2 * yRate u v 0) / yRate u v 1 =
      numerator u v/(yRate u v 1)^3 := by
  have he : v 3 * yRate u v 1 - u 3 * betaPrime u v - u 3^2*yRate u v 0 =
      numerator u v := by
    simp [yRate,numerator,betaPrime]
    ring
  unfold slope
  rw [← he]
  field_simp
  ring_nf
  simp

theorem slope_deriv (S : ScaledSlot A j h t x z I σ δ f ψ)
    (y : ℝ) (hy : y ∈ Icc 0 4)
    (hb : gaugeRate A j h x (ψ (δ*y)) 1 ≠ 0) :
    let u := slotRate A j h x (ψ (δ*y))
    let v := firstRate A j h x (ψ (δ*y))
    let w := fun a => gaugeRate A j h x (ψ (δ*a))
    HasDerivWithinAt (fun a => w a 3 / w a 1) (σ*δ*slope u v) (Icc 0 4) y := by
  intro u v w
  have hs (i : Fin 6) :
      HasDerivWithinAt (fun a => slotRate A j h x (ψ (δ*a)) i)
        (σ*δ*v i) (Icc (0:ℝ) 4) y := S.observed_step y hy (.inl i) 0
  have hd : HasDerivWithinAt (fun a => w a 1) (σ*δ*betaPrime u v) (Icc 0 4) y := by
    convert (hs 1).sub ((hs 2).mul (hs 3)) using 1
    unfold betaPrime u
    ring
  have he : HasDerivWithinAt (fun a => w a 3) (σ*δ*v 3) (Icc 0 4) y := hs 3
  convert he.div hd hb using 1
  change _ = (σ*δ*v 3*yRate u v 1-u 3*(σ*δ*betaPrime u v))/(yRate u v 1)^2
  unfold slope
  ring

theorem y_system (S : ScaledSlot A j h t x z I σ δ f ψ) (hb : b.1.index = 4) :
    let w := fun a => gaugeRate A j h x (ψ (δ*a))
    let g := yPath A j h x f ψ δ
    System g (fun a => σ*δ*w a 0) (fun a => σ*δ*w a 1)
      (fun a => σ*δ*w a 3) (fun a => σ*δ*w a 5) (σ*δ) := by
  intro w g a ha
  have he : ![σ*δ*w a 0,σ*δ*w a 1,0,σ*δ*w a 3,σ*δ,σ*δ*w a 5] = (σ*δ) • w a := by
    ext i
    fin_cases i <;> simp [w,gaugeRate,yRate]
  rw [he]
  exact scaled_body S hb a ha

#print axioms quotient_identity
#print axioms slope_deriv
#print axioms y_system
end PaperII.XYChart.Swap
end
