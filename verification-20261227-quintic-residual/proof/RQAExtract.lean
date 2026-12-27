import DThreshold
import RQAJetSlot
import RQAFrame
import VSignificant

/-! Uniform control at the selected anchor in the signed a clock.
No division by a reference coefficient occurs. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout

open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RAChart
section Freeze
variable {r e : ℕ} {K M U : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 5} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

/-- Freeze against the actual assigned anchor, with no lower bound on
the reference magnitude. -/
private theorem slot_rel (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e) (w : RosterExpr 5)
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
    Rel ε ((A.F j).val h x (PaperII.RAChart.joint 5 v) (ψ (δ*y)))
      ((A.F j).val h x (PaperII.RAChart.joint 5 v) (ψ 0)) :=
  slot_rel S hsmall (PaperII.RAChart.joint 5 v)
    (fun s hs => joint_legal (A.F j) h (A.T j h) t x s (S.gap hs) v)
    (fun a ha => H.joint v a ha 1 hr) y hy


def gaugeRate (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 5)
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
    (x : Base 5) (e : ℕ) (I : Set ℝ) (i : Fin 6) :=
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
end PaperII.RAChart
end

/-! Relative approximation on the actual selected a slot. Keep its
corrected anchor fixed while varying the spacing. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets
open PaperII.VChart (signed_rate_bound)

open PaperII.RFChart (firstRate)
namespace PaperII.RAChart

variable {K M U V B : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 5} {r e : ℕ} {I : Set ℝ}
    {C : Five 5 → ℝ}

def refRates (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 5) (s : ℝ) : RefRates :=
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
    (hU : 0 ≤ U) (hc : ComparisonBound 5 r K U C V) (hB : V^5 ≤ B)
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
    {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 5}

theorem OnJetSlot.path_input (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : ATrace K ((2:ℝ)^e) J σ f) (hb : b.1.index = 0)
    (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hc : ComparisonBound 5 r K U C V) (hB : V^5 ≤ B) :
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
end PaperII.RAChart
end
