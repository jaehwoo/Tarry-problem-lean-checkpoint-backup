import DMotion
import SXAYClock
import SXFBody
import DThreshold
import SXAYJetSlot
import SXVSignificant

/-! I1596–1609. Right multiplication by the inverse frame changes
the first two body rates to α+τ′ and β−τδ. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.DChart (left_deriv)
namespace PaperII.SYChart

def shearFrame (τ : ℝ) : Gp := ![τ,0,0,0,0,0]
def move (x : Gp) (τ : ℝ) := originalUpperAffineComp x (shearFrame τ)
def based (x : ℝ → Gp) (τ : ℝ → ℝ) (t : ℝ) :=
  originalUpperRelativeFrame (move (x 0) (τ 0)) (move (x t) (τ t))

theorem change_bound {τ B : ℝ} (ht : |τ| ≤ B) : ‖shearFrame τ‖ ≤ B := by
  have hp := (abs_nonneg _).trans ht
  apply (pi_norm_le_iff_of_nonneg hp).mpr
  intro i
  fin_cases i <;> simp [shearFrame,Real.norm_eq_abs,ht,hp]

theorem move_eq (x : Gp) (τ : ℝ) :
    move x τ = ![x 0+τ,x 1,x 2,x 3,x 4,x 5] := by
  ext i
  fin_cases i <;> simp [move,shearFrame,originalUpperAffineComp]

theorem based_zero (x : ℝ → Gp) (τ : ℝ → ℝ) : based x τ 0 = 0 :=
  originalUpperRelativeFrame_self _

theorem recover (x : ℝ → Gp) (τ : ℝ → ℝ) (t : ℝ) :
    originalUpperAffineComp
      (originalUpperAffineComp (move (x 0) (τ 0)) (based x τ t))
      (shearFrame (-τ t)) = x t := by
  rw [based,relative_comp,move_eq]
  ext i
  fin_cases i <;> simp [shearFrame,originalUpperAffineComp]

theorem move_deriv {x : ℝ → Gp} {τ : ℝ → ℝ} {v : Gp} {dτ t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt τ dτ I t) (hτ : v 2 = τ t * v 4) :
    HasDerivWithinAt (fun y => move (x y) (τ y))
      (originalUpperBodyVelocity (move (x t) (τ t))
        ![v 0+dτ,v 1-τ t*v 3,0,v 3,v 4,v 5]) I t := by
  have h := hasDerivWithinAt_pi.mp hx
  simp only [move_eq]
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · exact (h 0).add ht
  · change HasDerivWithinAt (fun s => x s 1)
      (v 1-τ t*v 3 + (x t 0+τ t)*v 3) I t
    rw [show v 1-τ t*v 3 + (x t 0+τ t)*v 3 = v 1 + x t 0 * v 3 by ring]
    exact h 1
  · change HasDerivWithinAt (fun s => x s 2)
      (0+(x t 0+τ t)*v 4+x t 1*v 5) I t
    rw [show 0+(x t 0+τ t)*v 4+x t 1*v 5 = v 2+x t 0*v 4+x t 1*v 5 by rw [hτ]; ring]
    exact h 2
  · exact h 3
  · exact h 4
  · exact h 5

theorem based_deriv {x : ℝ → Gp} {τ : ℝ → ℝ} {v : Gp} {dτ t : ℝ} {I : Set ℝ}
    (hx : HasDerivWithinAt x (originalUpperBodyVelocity (x t) v) I t)
    (ht : HasDerivWithinAt τ dτ I t) (hτ : v 2 = τ t * v 4) :
    HasDerivWithinAt (based x τ)
      (originalUpperBodyVelocity (based x τ t)
        ![v 0+dτ,v 1-τ t*v 3,0,v 3,v 4,v 5]) I t :=
  left_deriv (originalUpperAffineInv (move (x 0) (τ 0))) (move_deriv hx ht hτ)

#print axioms change_bound
#print axioms move_eq
#print axioms based_zero
#print axioms recover
#print axioms move_deriv
#print axioms based_deriv
end PaperII.SYChart
end

/-! I1596–1609. The primitive clock fixes the Ty body rate, including
when the ordinary e coordinate is nonlinear. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart

variable {K M : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {i : Fin (A.F j).C.count}
    {t : Fin ((A.T j i).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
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

def yPath (A : Sheet b K M q) (j : Fin 6) (i : Fin (A.F j).C.count) (x : Base 6)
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
end PaperII.SYChart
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
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart
section Freeze
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

/-- Freeze against the actual assigned anchor, with no lower bound on
the reference magnitude. -/
private theorem slot_rel (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e) (w : RosterExpr 6)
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
    Rel ε ((A.F j).val h x (PaperII.SYChart.joint 6 v) (ψ (δ*y)))
      ((A.F j).val h x (PaperII.SYChart.joint 6 v) (ψ 0)) :=
  slot_rel S hsmall (PaperII.SYChart.joint 6 v)
    (fun s hs => joint_legal (A.F j) h (A.T j h) t x s (S.gap hs) v)
    (fun a ha => H.joint v a ha 1 hr) y hy


def gaugeRate (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 6)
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
    (x : Base 6) (e : ℕ) (I : Set ℝ) (i : Fin 6) :=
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
end PaperII.SYChart
end

/-! Relative approximation on the actual selected Ty slot. Keep its
corrected anchor fixed while varying the spacing. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets
open PaperII.SVChart (signed_rate_bound)

open PaperII.SFChart (firstRate)
namespace PaperII.SYChart

variable {K M U V B : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {r e : ℕ} {I : Set ℝ}
    {C : Five 6 → ℝ}

def Portion (p : Gp) (f : ℝ → Gp) (s w B ε : ℝ) : Prop :=
  ∃ (g r : ℝ → Gp) (τ : ℝ → ℝ) (l : Gp),
    g 0 = 0 ∧ ‖l‖ ≤ B ∧ l = move (f 0) (τ 0) ∧
    ∀ t ∈ Icc (0:ℝ) 4,
      HasDerivWithinAt g (originalUpperBodyVelocity (g t) (w • r t)) (Icc (0:ℝ) 4) t ∧
      r t 2 = 0 ∧ r t 4 = 1 ∧ (∀ i, PaperII.DChart.Rel ε (r t i) (p i)) ∧
      |τ t| ≤ B ∧ ‖shearFrame (-τ t)‖ ≤ B ∧
      f (s*t) = originalUpperAffineComp (originalUpperAffineComp l (g t)) (shearFrame (-τ t))

def PathInput (H K B : ℝ) (p : Gp) (σ : ℝ) (J : CoefficientSpace 6) : Prop :=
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
    (hU : 0 ≤ U) (hc : ComparisonBound 6 r K U C V) (hB : V^5 ≤ B)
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
    {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 6}

theorem OnJetSlot.path_input (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hb : b.1.index = 4)
    (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hc : ComparisonBound 6 r K U C V) (hB : V^5 ≤ B) :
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
end PaperII.SYChart
end
