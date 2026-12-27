import SXTFreeze
import SXTFrame

/-! Relative approximation on the actual selected f slot. Keep its
corrected anchor fixed while varying the spacing. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets
open PaperII.SVChart (signed_rate_bound)

namespace PaperII.SFChart
open PaperII.FChart

variable {K M U V B : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {r e : ℕ} {I : Set ℝ}
    {C : Five 6 → ℝ}

def refRates (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 6) (s : ℝ) : RefRates :=
  let w := gaugeRate A j h x s
  ⟨w 0,w 1,w 3⟩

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
  have h1 : |u 0 * η| ≤ V := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h0 0)).trans he
  rw [move_eq]
  apply (pi_norm_le_iff_of_nonneg (by linarith only [h,hV] : 0 ≤ B)).mpr
  intro k
  rw [Real.norm_eq_abs]
  fin_cases k
  · exact hb 0
  · exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (h0 1) ht)) h1).trans h)
  · exact hb 2
  · exact (abs_add_le _ _).trans ((add_le_add (h0 3) he).trans (by linarith only [h,hV]))
  · exact hb 4
  · exact hb 5

theorem AllJets.rate_bounds (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hc : ComparisonBound 6 r K U C V) (hB : V^5 ≤ B)
    (y : ℝ) (hy : y ∈ I) :
    let p := refRates A j h x y
    |p.a| ≤ B ∧ |p.c| ≤ B ∧ |p.d| ≤ B := by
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
  have hmul : |a 0*a 4| ≤ V^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (haz 0) (haz 4) (abs_nonneg _) (by positivity)
  change |a 0| ≤ B ∧ |a 1 + a 0*a 4 + d 2| ≤ B ∧ |a 3 + d 4| ≤ B
  refine ⟨(haz 0).trans (by linarith only [hV,h3,h5]),?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add (haz 1) hmul)) (hp 2)).trans (by linarith only [h3,h4,h5]))
  · exact (abs_add_le _ _).trans ((add_le_add (haz 3) (hp 4)).trans
      (by linarith only [h3,h5,hV]))

#print axioms power_bound
#print axioms initial_move_bound
#print axioms AllJets.rate_bounds

variable {σ : ℝ} {N m : ℕ}
    {F : Family b K M r N U} {l : F.Labels} {z : Gp}
    {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 6}

theorem OnJetSlot.path_input (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : FTrace K ((2:ℝ)^e) J σ f) (hb : b.1.index = 5)
    (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (hc : ComparisonBound 6 r K U C V) (hB : V^5 ≤ B) :
    let p := refRates (F.A l.1) l.2.1.1 l.2.1.2.1 x (ψ 0)
    PathInput ((2:ℝ)^e) K B p σ J ∧ |p.a| ≤ B ∧ |p.c| ≤ B ∧ |p.d| ≤ B := by
  refine ⟨⟨f,ht,?_⟩,?_⟩
  · intro s hδ hlen hsmall
    obtain ⟨t,_,u,p,q,_,hm,hj,_,_,hv⟩ := hs.velocity hb hδ hlen
    let A := F.A l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    let a := fun y => slotRate A j h x (ψ (s*y))
    let g := fun y => gaugeRate A j h x (ψ (s*y))
    let X := fun y => f (s*y)
    let τ := fun y => a y 2
    let η := fun y => a y 4
    have hV : 2 ≤ V := by linarith only [hc.pivot,hK]
    have hvb : V ≤ B := by
      have h' := pow_le_pow_right₀ (by linarith : 1 ≤ V) (show 1 ≤ 5 by decide)
      rw [pow_one] at h'
      exact h'.trans hB
    have hab (y : ℝ) (hy : y ∈ Icc 0 4) (i : Fin 6) : |a y i| ≤ V :=
      (signed_rate_bound hm.2.2.2.2.1 hK _ (hv.member y hy) i).trans (hc.speed b)
    have h0 : ‖X 0‖ ≤ 1/2 := by simpa only [X,mul_zero] using ht.initial
    have h00 := hab 0 ⟨le_rfl,by norm_num⟩
    refine ⟨fPath A j h x f ψ s,fun y => g y 0,fun y => g y 1,fun y => g y 3,
      move (X 0) (τ 0) (η 0),based_zero X τ η,
      initial_move_bound hV hB h0 (h00 2) (h00 4),?_⟩
    intro y hy
    have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,ht.sign,Real.sqrt_one]
    have hfreeze : 8*|σ*s| *U^2 ≤ B⁻¹*(2:ℝ)^e := by
      rw [abs_mul,hσ,one_mul,abs_of_pos hδ]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU
        (by linarith only [hU,hc.comparison,hvb] : U ≤ B) 2) (by positivity)).trans hsmall
    have hrel := hj.freeze hv hr hfreeze y hy
    refine ⟨?_,hrel 0,hrel 1,hrel 3,fPath_level A j h x ht hδ hlen ψ y hy,
      shearFrame (-τ y) (-η y),?_,(recover X τ η y).symm⟩
    · have he : ![σ*s*g y 0,σ*s*g y 1,0,σ*s*g y 3,0,σ*s] = (σ*s) • g y := by
        ext i
        fin_cases i <;> simp [g,gaugeRate,fRate]
      rw [he]
      exact scaled_body hv hb y hy
    · apply change_bound
      · rw [abs_neg]
        exact (hab y hy 2).trans hvb
      · rw [abs_neg]
        exact (hab y hy 4).trans hvb
  · obtain ⟨_,_,_,_,_,_,_,_,_,hm,hj,_,_,_,_,hψ⟩ := hs
    exact hj.rate_bounds hm.2.2.2.2.1 hr hK hU hc hB _ (hψ 0 ⟨le_rfl,by positivity⟩).1

#print axioms OnJetSlot.path_input
end PaperII.SFChart

