import SXACut
import SXAYExtract
import SXTSignificant
import SXYPhysicalBudget
import SXYSJets

/-! I1596–1598 and II1368–1405. At the assigned anchor, the central rate survives
the τδ correction. The constants use the same rank and terminal cutoff. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.SFChart (firstRate firstRate_small)
namespace PaperII.SYChart

open PaperII.SAChart (terminal_accuracy)

private theorem central_size {u b β τ δ : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1/4) (hb : 0 < b) (hcut : b ≤ u^4/4096)
    (hβ : u/2 ≤ |β|+b) (hτ : |τ| ≤ 1/u+2*b) (hδ : |δ| ≤ 2*b) :
    u/4 ≤ |β-τ*δ| := by
  obtain ⟨_,hm,hm',hb',_⟩ := terminal_accuracy hu hu' hb hcut
  have hbu : b ≤ u/8 := hb'.trans hm
  have hbu' : 32*b ≤ u^2 := by
    have h2 := pow_le_pow_left₀ (show 0 ≤ u^2/8 by positivity) hm 2
    nlinarith only [hm',h2,hb]
  have ht : |τ| * u ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hτ hu.le
    rw [add_mul,one_div,inv_mul_cancel₀ hu.ne'] at h
    nlinarith only [h,hbu,hu',hu,mul_le_mul_of_nonneg_right hbu hu.le]
  have hp : |τ*δ| ≤ u/8 := by
    apply le_of_mul_le_mul_right _ hu
    rw [abs_mul]
    nlinarith only [mul_le_mul ht hδ (abs_nonneg δ) (by norm_num),hbu']
  have h := abs_add_le (β-τ*δ) (τ*δ)
  rw [sub_add_cancel] at h
  linarith only [h,hp,hβ,hbu]

theorem central_at_anchor {K b : ℝ} {S : AugmentedState 6} {w j : Gp}
    (hK : 1 ≤ K) (hb : 0 < b) (hb' : b ≤ 1) (hcut : b ≤ (margin 6 K)^4/4096)
    (hstop : AugmentedTranslationStopped K S)
    (hn : K⁻¹ ≤ normalOrbitSingularValues 6 S 2)
    (h5 : K⁻¹ ≤ augmentedOrbitSingularValues 6 S 4)
    (ht : tyTests K b S) (ha : |fittedRates 4 S 0| < margin 6 K/4)
    (hβ : margin 6 K/2 ≤ |fittedRates 4 S 1|)
    (hw : coordinateL2Norm (otherBodyRates 4 w - fittedRates 4 S) ≤ b)
    (hj : |j 2| ≤ b) :
    let u := margin 6 K
    let r := yRate w j
    b ≤ |r 1| ∧ u/4 ≤ |r 1| ∧ |r 0| ≤ u/2 ∧ |r 3| ≤ 2*b ∧ |r 5| ≤ 2*b := by
  intro u r
  have hc := fixed_thresholds 6 hK hb hb'
  have h6 := ht.1.1
  have hk := zero_lt_one.trans_le hK
  have hg : augmentedOrbitSingularValues 6 S 5 < augmentedOrbitSingularValues 6 S 4 :=
    ((h6.trans_le hc.eps_small).trans (by linarith only [inv_pos.mpr hk] :
      K⁻¹/4 < K⁻¹)).trans_le h5
  have hd := (inv_mul_lt_iff₀ hk).mp ((pivot_deletion S 3 h5).trans_lt ht.1.2)
  rcases near_cases S hK hstop hn h5 hc h6 hd with h|h
  · exact False.elim (ht.2.1 ((witness_iff hg).mpr h.1))
  have hu := margin_pos 6 hK
  have hm := margin_small 6 hK
  have hclose (i : Fin 5) : |otherBodyRates 4 w i - fittedRates 4 S i| ≤ b :=
    (SampleMinorVolume.abs_le_coordinateL2Norm
      (otherBodyRates 4 w - fittedRates 4 S) i).trans hw
  have up (i : Fin 5) : |otherBodyRates 4 w i| ≤ |fittedRates 4 S i| + b := by
    linarith only [abs_sub_abs_le_abs_sub (otherBodyRates 4 w i) (fittedRates 4 S i),hclose i]
  have hδ : |w 3| ≤ 2*b := (up 3).trans (by linarith only [ht.2.2.2.1])
  have hγ : |w 5| ≤ 2*b := (up 4).trans (by linarith only [ht.2.2.2.2.1])
  have hβ' : u/2 ≤ |otherBodyRates 4 w 1| + b := by
    have h1 := abs_sub_abs_le_abs_sub (fittedRates 4 S 1) (otherBodyRates 4 w 1)
    rw [abs_sub_comm] at h1
    linarith only [hβ,h1,hclose 1]
  have ht' : |otherBodyRates 4 w 2| ≤ 1/u+2*b := by
    have h2 : |weakest S 2 / weakest S 4 - fittedRates 4 S 2| ≤ b/2 :=
      (h.2.2.2.1 2).trans hc.err_tol
    have h3 := abs_sub_abs_le_abs_sub (fittedRates 4 S 2) (weakest S 2 / weakest S 4)
    rw [abs_sub_comm,abs_div] at h3
    have h4 : |weakest S 2| / |weakest S 4| ≤ 1/u :=
      div_le_div₀ (by norm_num) (weakest_bound S 2) hu h.2.1
    linarith only [up 2,h2,h3,h4,hb]
  have hgood : u/4 ≤ |r 1| := central_size hu hm hb hcut hβ' ht' hδ
  have hbu : b ≤ u/8 := by
    obtain ⟨_,h₁,_,h₂,_⟩ := terminal_accuracy hu hm hb hcut
    exact h₂.trans h₁
  have hα : |w 0| ≤ u/4+b := (up 0).trans (add_le_add ha.le le_rfl)
  exact ⟨(by linarith only [hbu,hgood,hb]),hgood,
    (abs_add_le (w 0) (j 2)).trans (by linarith only [hα,hj,hbu]),hδ,hγ⟩

variable {P δ τ β : ℝ} {T : Parameters 6} {Z : Agenda 6} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem original_significant
    (hres : Result T Z r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 6, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 6 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 6 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 6) (hb : b.1 = .Ty) (l : (F b).Labels) (x : Input 6)
    (hx : x ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hu : x ∈ (A.Q b).piece l.1) {s : ℝ}
    (hs : s = originalUpperAffineComp x.2
      (correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val) l.2.1.1) :
    let w := yRate (slotRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
      (firstRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
    1 ≤ P^n * |w 1| ∧ margin 6 (P^T.rank)/4 ≤ |w 1| ∧
      |w 0| ≤ margin 6 (P^T.rank)/2 ∧ |w 3| ≤ 2*(P^d)⁻¹ ∧ |w 5| ≤ 2*(P^d)⁻¹ := by
  subst s
  intro w
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hlegal := A.legal _ x (A.valid_mode _ _ _ hx)
  have hel := hlegal.2.2.1
  rw [hres.chart] at hel
  change modeEligible (P^T.rank) ((P^d)⁻¹) (current x) (.inr b) at hel
  rw [show b = (.Ty,b.2) from Prod.ext hb rfl] at hel
  obtain ⟨hstop,hn',h5⟩ := hnrm _ hlegal.1.2.1 hlegal.1.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hslot,hfit⟩ := hres.anchor b l x hx e he
  have hest := hslot.2.2.2.2.1
  have hy := hslot.2.2.1
  have hj := firstRate_small hres.compare hest hK hP hr hjet _ hy 2
  specialize hfit hH
  let j := l.2.1.1
  let i := l.2.1.2.1
  let u := correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val
  let y := originalUpperAffineComp x.2 u j
  let R := slotRate ((F b).A l.1) j i x.1 y
  let R' := firstRate ((F b).A l.1) j i x.1 y
  change coordinateL2Norm (otherBodyRates b.1.index R - fittedRates b.1.index (current x)) ≤
    (P^v)⁻¹ at hfit
  rw [show b.1.index = 4 by rw [hb]; rfl] at hfit
  have hsmall := inv_anti₀ (show 0 < P^d by positivity) (pow_le_pow_right₀ hp hv)
  obtain ⟨hgood,hsizes⟩ := central_at_anchor (w:=R) (j:=R') (one_le_pow₀ hp)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hp)) hcut hstop hn' h5
    hel.1 hel.2.1 hel.2.2 (hfit.trans hsmall) (hj.trans hsmall)
  have hle := (inv_anti₀ (show 0 < P^v by positivity) (pow_le_pow_right₀ hp hn)).trans
    (hsmall.trans hgood)
  rw [← one_div,div_le_iff₀ (by positivity),mul_comm] at hle
  exact ⟨hle,hsizes⟩

#print axioms central_size
#print axioms central_at_anchor
#print axioms original_significant
end PaperII.SYChart
end


/-! I1633–1637 on the actual central path. Retain the signed factor
β in ds/dt. The quotient uRate is the signed A component before
multiplication by the signed speed. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

def uRate (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 6) (y : ℝ) :=
  (A.F j).val h x (joint 6 9) y/(gaugeRate A j h x y 1)^3

def swPath (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 6) (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ : ℝ) (p : Row) (y : ℝ) :=
  let r := fun a => gaugeRate A j h x (ψ (δ*a)) 3 / gaugeRate A j h x (ψ (δ*a)) 1
  full (r 0) (r y) (yPath A j h x f ψ δ y) p

def signedField (w α β γ R m : ℝ) :=
  field (w*(R*α/β)) (w*m) (w*(α/β)) w (w*(γ/β)) (w*(1/β))

theorem swPath_zero (p : Row) : swPath A j h x f ψ δ p 0 = p := by
  simp only [swPath,yPath,based_zero,initial]

theorem actual_field (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hc : b.1.index = 4) (y : ℝ) (hy : y ∈ Icc 0 4)
    (hb : gaugeRate A j h x (ψ (δ*y)) 1 ≠ 0) (p : Row) :
    let W := gaugeRate A j h x (ψ (δ*y))
    let G := swPath A j h x f ψ δ p
    let V := signedField (σ*δ*W 1) (W 0) (W 1) (W 5) (W 3/W 1) (uRate A j h x (ψ (δ*y)))
    HasDerivWithinAt G (V (G y)) (Icc (0:ℝ) 4) y := by
  intro W G V
  let u := slotRate A j h x (ψ (δ*y))
  let v := firstRate A j h x (ψ (δ*y))
  let R := fun a => gaugeRate A j h x (ψ (δ*a)) 3 / gaugeRate A j h x (ψ (δ*a)) 1
  have hW : W 1 ≠ 0 := hb
  have hden : σ*δ*W 3 = R y*(σ*δ*W 1) := by
    change _ = W 3/W 1*_
    field_simp
    ring
  have hd := swapped_field (y_system S hc) hy (slope_deriv S y hy hb) hden p (R 0)
  have hm : uRate A j h x (ψ (δ*y)) =
      (slope u v - R y^2*W 0)/W 1 := (quotient_identity u v hW).symm
  have he : V = field (R y*(σ*δ*W 0)) (σ*δ*slope u v - R y^2*(σ*δ*W 0))
      (σ*δ*W 0) (σ*δ*W 1) (σ*δ*W 5) (σ*δ) := by
    unfold V signedField
    rw [hm]
    change field (σ*δ*W 1*(R y*W 0/W 1)) _ _ _ _ _ = _
    have compress (a : ℝ) : σ*δ*W 1*(a/W 1) = σ*δ*a := by field_simp; ring
    rw [compress,compress,compress,compress,compress]
    ring_nf
  rw [he]
  exact hd

#print axioms swPath_zero
#print axioms actual_field
end PaperII.SYChart.Swap
end

/-! I1641. The bound uses the tenth prepared expression, including
its exact cancellations. No comparison with a nonzero u_* is needed. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.SYChart.Swap

theorem coefficient_bound {H B U V : ℝ} {u v : Gp}
    (hH : 0 < H) (hB : 1 ≤ B) (hU : 1 ≤ U)
    (hb : 1 ≤ B*|yRate u v 1|)
    (ha : H*|yRate u v 0| ≤ U) (hd : H*|u 3| ≤ V)
    (hu : ∀ i, |u i| ≤ B)
    (hv : ∀ i, H*|v i| ≤ 2*B^2*|u i|) :
    H * |numerator u v / (yRate u v 1)^3| ≤
      4*B^6*(V/H)*(1+U*V/H) := by
  have b := zero_lt_one.trans_le hB
  have h₃ := (le_div_iff₀ hH).mpr ((mul_comm _ _).le.trans hd : |u 3| *H ≤ V)
  have hv0 := (abs_nonneg _).trans h₃
  have v0 := (show 0 ≤ H*|u 3| by positivity).trans hd
  have hvi (i) : H*|v i| ≤ 2*B^3 :=
    (hv i).trans ((mul_le_mul_of_nonneg_left (hu i) (by positivity : 0 ≤ 2*B^2)).trans_eq (by ring))
  have hraw : H*|u 0| ≤ 3*B^3*U := by
    have h := abs_sub (yRate u v 0) (v 2)
    have e : yRate u v 0 - v 2 = u 0 := add_sub_cancel_right _ _
    rw [e] at h
    have h1 := mul_le_mul_of_nonneg_left h hH.le
    have h2 := le_mul_of_one_le_left (by positivity : 0 ≤ U) (one_le_pow₀ (n:=3) hB)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ B^3) hU
    linarith only [h1,h2,h3,hvi 2,ha]
  have hL : H*|v 3*u 1| ≤ 2*B^3*(V/H) := by
    rw [abs_mul,← mul_assoc]
    refine (mul_le_mul (hv 3) (hu 1) (abs_nonneg _) (by positivity)).trans ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*B^2)) b.le).trans_eq (by ring)
  have hM : H*|u 3*v 1| ≤ 2*B^3*(V/H) := by
    rw [abs_mul,mul_left_comm H,mul_comm |u 3|]
    exact mul_le_mul (hvi 1) h₃ (abs_nonneg _) (by positivity)
  have hR : H*|u 3*u 3*u 0| ≤ 3*B^3*(V/H)*(U*V/H) := by
    rw [abs_mul,abs_mul,mul_left_comm H]
    refine (mul_le_mul (mul_le_mul h₃ h₃ (abs_nonneg _) hv0) hraw (by positivity)
      (by positivity)).trans_eq ?_
    ring
  have main : H*|numerator u v| ≤ 4*B^3*(V/H)*(1+U*V/H) := by
    have hl := mul_le_mul_of_nonneg_left
      ((abs_sub (v 3*u 1-u 3*v 1) (u 3*u 3*u 0)).trans
        (add_le_add (abs_sub _ _) le_rfl)) hH.le
    unfold numerator
    linarith only [hl,hL,hM,hR,show 0 ≤ B^3*(V/H)*(U*V/H) by positivity]
  have hy : 0 < |yRate u v 1| :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hb) b.le
  rw [abs_div,abs_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine main.trans ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n:=3) hb)).trans_eq ?_)
  ring

#print axioms coefficient_bound
end PaperII.SYChart.Swap
end

/-! The estimate for the exact displacement u_* on one prepared
interval. H is its dyadic length, U and V are the two original
gauge displacements with the unit lower cutoff. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperII.SVChart (signed_rate_bound)

def exactSize (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 6) (e : ℕ) (I : Set ℝ) :=
  (2:ℝ)^e * sSup ((fun s => |uRate A j h x s|) '' I)

theorem sup_u {H C : ℝ} (hH : 0 < H) (hg : I.Nonempty)
    {m : ℝ → ℝ} (h : ∀ y ∈ I, H*|m y| ≤ C) :
    H*sSup ((fun s => |m s|) '' I) ≤ C := by
  rw [mul_comm,← le_div_iff₀ hH]
  apply csSup_le (hg.image _)
  rintro _ ⟨s,hs,rfl⟩
  rw [le_div_iff₀ hH,mul_comm]
  exact h _ hs

theorem AllJets.displacement (ha : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (hr : 1 ≤ r)
    {B : ℝ} (hB : 1 ≤ B) (hU : 0 ≤ U) (hu : U ≤ B) (hg : I.Nonempty)
    (hK : 1 ≤ K) (hs : 1+5*(Wbound 6 b.1 K)^2 ≤ B)
    (hb : ∀ y ∈ I, 1 ≤ B*|gaugeRate A j h x y 1|) :
    let H := (2:ℝ)^e
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    exactSize A j h x e I ≤ 4*B^6*(V/H)*(1+R*V/H) := by
  intro H R V
  have hH : 0 < H := by unfold H; positivity
  apply sup_u hH hg
  intro y hy
  let u := slotRate A j h x y
  let v := firstRate A j h x y
  apply coefficient_bound (u:=u) (v:=v) hH hB (le_max_left _ _) (hb y hy)
  · exact (ha.toY.gauge_span hu _ hy 0 (.inl rfl)).1.trans (le_max_right _ _)
  · exact (ha.toY.gauge_span hu _ hy 3 (.inr (.inr (.inl rfl)))).1.trans (le_max_right _ _)
  · exact fun i => (signed_rate_bound hest hK y hy i).trans hs
  intro i
  have hq : |v i| ≤ 2*U/H*(U*|u i|) := by
    simpa only [pow_one] using ha.rates i y hy 1 hr y hy
  calc
    _ ≤ H*(2*U/H*(U*|u i|)) := mul_le_mul_of_nonneg_left hq hH.le
    _ = 2*U^2*|u i| := by field_simp; ring
    _ ≤ _ := by gcongr

#print axioms sup_u
#print axioms AllJets.displacement
end PaperII.SYChart.Swap
end

/-! I1635–1638. Relative freezing of the full quotient. The numerator
may vanish. Only the significant signed β occurs in the denominator. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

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
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 10) :
    Rel ε ((A.F j).val h x (PaperII.SYChart.Swap.joint 6 v) (ψ (δ*y)))
      ((A.F j).val h x (PaperII.SYChart.Swap.joint 6 v) (ψ 0)) :=
  slot_rel S hsmall (PaperII.SYChart.Swap.joint 6 v)
    (fun s hs => joint_legal (A.F j) h (A.T j h) t x s (S.gap hs) v)
    (fun a ha => H.joint v a ha 1 hr) y hy



theorem cube_error {a b : ℝ} (ha : Rel ε a b) (hε : 0 ≤ ε) (he : ε ≤ 1/2) :
    |a^3-b^3| ≤ 7*ε*|b|^3 := by
  have h := ha.bound (by linarith)
  have hh : |a^2+a*b+b^2| ≤ 7*|b|^2 := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_pow,abs_mul,abs_pow]
    have hh := pow_le_pow_left₀ (abs_nonneg a) h 2
    nlinarith only [hh,mul_le_mul_of_nonneg_right h (abs_nonneg b)]
  rw [show a^3-b^3 = (a-b)*(a^2+a*b+b^2) by ring,abs_mul]
  exact (mul_le_mul ha hh (abs_nonneg _) (by positivity : 0 ≤ ε*|b|)).trans_eq (by ring)

theorem quotient_error {a b u v : ℝ} (ha : Rel ε a b) (hu : Rel ε u v)
    (hε : 0 ≤ ε) (he : ε ≤ 1/2) (hb : b ≠ 0) :
    Rel (64*ε) (u/a^3) (v/b^3) := by
  have hl : |b| ≤ 2*|a| := by
    have h' := (abs_sub_abs_le_abs_sub b a).trans
      ((abs_sub_comm b a).le.trans (show |a-b| ≤ ε*|b| from ha))
    linarith only [h',mul_le_mul_of_nonneg_right he (abs_nonneg b)]
  have hp := abs_pos.mpr hb
  have hq : 0 < |a| := by linarith
  have hne := abs_pos.mp hq
  let y := v/b^3
  have ve : v = y*b^3 := (div_mul_cancel₀ _ (pow_ne_zero _ hb)).symm
  have ye : |v| = |y| * |b|^3 := by rw [ve,abs_mul,abs_pow]
  change |u/a^3-y| ≤ 64*ε*|y|
  apply le_of_mul_le_mul_right _ (pow_pos hq 3)
  calc
    _ = |(u-v)-y*(a^3-b^3)| := by
      rw [← abs_pow,← abs_mul,sub_mul,div_mul_cancel₀ _ (pow_ne_zero _ hne),ve]
      ring_nf
    _ ≤ |u-v| + |y| * |a^3-b^3| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ ε*|v| + |y| * (7*ε*|b|^3) :=
      add_le_add hu (mul_le_mul_of_nonneg_left (cube_error ha hε he) (abs_nonneg _))
    _ = 8*ε*|y| * |b|^3 := by rw [ye];ring
    _ ≤ 8*ε*|y| * (2*|a|)^3 := by gcongr
    _ = _ := by ring

theorem AllJets.frozen_u (H : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hr : 1 ≤ r)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e) (he : ε ≤ 1/2)
    (hb : gaugeRate A j h x (ψ 0) 1 ≠ 0)
    (y : ℝ) (hy : y ∈ Icc 0 4) :
    Rel (64*ε) (uRate A j h x (ψ (δ*y))) (uRate A j h x (ψ 0)) := by
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((by positivity : 0 ≤ 8*|σ*δ| * U^2).trans hsmall) (by positivity)
  exact quotient_error (H.toY.freeze S hr hsmall y hy 1)
    (H.joint_rel S hr hsmall y hy 9) hε he hb

#print axioms slot_rel
#print axioms AllJets.joint_rel
#print axioms cube_error
#print axioms quotient_error
#print axioms AllJets.frozen_u
end PaperII.SYChart.Swap
end


/-! I1641 and II1368–1405. Propagate the central lower bound from the actual
anchor to its entire selected slot and compare all three suprema there. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.SYChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 6} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_u (hres : Result T (jointAgenda 6) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 6, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 6 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 6 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 6) (hb : b.1 = .Ty) (l : (F b).Labels) (S : AugmentedState 6) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n) (hU₀ : 0 ≤ T.width) :
    let x := augmentedStateCoordinates 6 S
    let G := (F b).A l.1
    let j := l.2.1.1
    let i := l.2.1.2.1
    ∃ σ f ψ, YTrace (P^T.grid) ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnJetSlot (F b) l x z e m σ f ψ ∧
      ∃ t p w, GlobalChart.Sampled (F b) l.1 x z j i t e m (f 0) p w ∧
      let I := Icc (min p w) (max p w)
      let H := (2:ℝ)^e
      let R := max 1 (gaugeSpan G j i x e I 0)
      let V := max 1 (gaugeSpan G j i x e I 3)
      let B := P^(n+T.chartPower)
      ψ 0 ∈ I ∧ (∀ y ∈ Icc 0 (((2:ℝ)^e)/2), ψ y ∈ I) ∧
      (∀ y ∈ I, (P^(n+T.chartPower))⁻¹ ≤ |gaugeRate G j i x y 1|) ∧
      AllJets G j i x r T.width e I ∧
      exactSize G j i x e I ≤ 4*B^6*(V/H)*(1+R*V/H) ∧
      ∀ v : Fin 6, v = 0 ∨ v = 3 ∨ v = 5 →
        PaperII.DChart.Span (P^T.chartPower) ((2:ℝ)^e) (gaugeRate G j i x (ψ 0) v)
          (gaugeSpan G j i x e I v) := by
  intro x G j i
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb4 : b.1.index = 4 := by rw [hb]; rfl
  have hU : T.width ≤ P^T.chartPower := by
    linarith only [hres.compare.comparison,show 1 ≤ P^T.chartPower from one_le_pow₀ hp]
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_y_jet_slot A S z b l e m hK hb4
    (hres.roster b).1 hx he
  refine ⟨σ,f,ψ,ht,hs,?_⟩
  obtain ⟨t,_,_,u,p,w,_,_,_,hm,hj,_,h0,hψ0,_,hψ⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  have hlo : 1 ≤ P^n * |gaugeRate G j i x (ψ 0) 1| :=
    (original_significant hres hP hnrm hcut hv b hb l (input S z) hx e he hH hr hjet hn hu hs0).1
  have hy := (hψ 0 ⟨le_rfl,by positivity⟩).1
  have hβ (y : ℝ) (h : y ∈ Icc (min p w) (max p w)) :
      (P^(n+T.chartPower))⁻¹ ≤ |gaugeRate G j i x y 1| := by
    rw [← one_div,div_le_iff₀ (by positivity),mul_comm,pow_add,mul_assoc]
    exact hlo.trans (mul_le_mul_of_nonneg_left
      ((hj.toY.gauge_bound _ hy _ h 1 (Or.inr (Or.inl rfl))).trans
      (mul_le_mul_of_nonneg_right hU (abs_nonneg _))) (by positivity))
  refine ⟨t,p,w,h0.symm ▸ hm,hy,fun y h => (hψ y h).1,hβ,hj,?_,?_⟩
  · have hpow : P^T.chartPower ≤ P^(n+T.chartPower) := pow_le_pow_right₀ hp (by omega)
    apply hj.displacement hm.2.2.2.2.1 hr (one_le_pow₀ hp) hU₀
      (hU.trans hpow) ⟨_,hy⟩ hK ((hres.compare.speed b).trans hpow)
    intro y h
    have h1 := hβ y h
    rw [← one_div,div_le_iff₀ (by positivity),mul_comm] at h1
    exact h1
  · intro v hv'
    exact hj.toY.gauge_span hU _ hy v (hv'.imp_right Or.inr)

#print axioms assigned_u
end PaperII.SYChart.Swap
end


/-! I1631–1641, II1368–1405. The initial shear affects both the gauged β and
the left translation. Their contributions cancel in the original b slope. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.SFChart (firstRate firstRate_small)
namespace PaperII.SYChart

open PaperII.SAChart (terminal_accuracy)

private theorem slope_size {u b β τ δ z : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1/4) (hb : 0 < b) (hcut : b ≤ u^4/4096)
    (hβ : u/2 ≤ |β|+b) (hτ : |τ| ≤ 1/u+2*b) (hδ : |δ| ≤ 2*b) (hz : |z| ≤ 1/2) :
    b ≤ |β+z*δ| ∧ u/4 ≤ |β+z*δ| ∧ |(z+τ)*δ| ≤ |β+z*δ|/2 := by
  obtain ⟨_,hm,hm',hb',_⟩ := terminal_accuracy hu hu' hb hcut
  have hbu : b ≤ u/8 := hb'.trans hm
  have hbu' : 32*b ≤ u^2 := by
    have h2 := pow_le_pow_left₀ (show 0 ≤ u^2/8 by positivity) hm 2
    nlinarith only [hm',h2,hb]
  have ht : |z+τ| * u ≤ 2 := by
    have h := mul_le_mul_of_nonneg_right hτ hu.le
    rw [add_mul,one_div,inv_mul_cancel₀ hu.ne'] at h
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hu.le).trans ?_
    nlinarith only [h,hbu,hu',hu,mul_le_mul_of_nonneg_right hbu hu.le,
      mul_le_mul_of_nonneg_right hz hu.le]
  have hp : |(z+τ)*δ| ≤ u/8 := by
    apply le_of_mul_le_mul_right _ hu
    rw [abs_mul]
    nlinarith only [mul_le_mul ht hδ (abs_nonneg δ) (by norm_num),hbu']
  have h := abs_sub (β+z*δ) (z*δ)
  rw [add_sub_cancel_right,abs_mul] at h
  have hQ : u/4 ≤ |β+z*δ| := by
    linarith only [h,hβ,hbu,mul_le_mul hz hδ (abs_nonneg _) (by norm_num)]
  exact ⟨by linarith only [hQ,hbu,hb],hQ,by linarith only [hp,hQ]⟩

private theorem slope_at_anchor {K b : ℝ} {S : AugmentedState 6} {w : Gp} {z : ℝ}
    (hK : 1 ≤ K) (hb : 0 < b) (hb' : b ≤ 1) (hcut : b ≤ (margin 6 K)^4/4096)
    (hstop : AugmentedTranslationStopped K S)
    (hn : K⁻¹ ≤ normalOrbitSingularValues 6 S 2)
    (h5 : K⁻¹ ≤ augmentedOrbitSingularValues 6 S 4)
    (ht : tyTests K b S)
    (hβ : margin 6 K/2 ≤ |fittedRates 4 S 1|)
    (hw : coordinateL2Norm (otherBodyRates 4 w - fittedRates 4 S) ≤ b)
    (hz : |z| ≤ 1/2) :
    let u := margin 6 K
    b ≤ |w 1+z*w 3| ∧ u/4 ≤ |w 1+z*w 3| ∧ |(z+w 2)*w 3| ≤ |w 1+z*w 3|/2 := by
  intro u
  have hc := fixed_thresholds 6 hK hb hb'
  have h6 := ht.1.1
  have hk := zero_lt_one.trans_le hK
  have hg : augmentedOrbitSingularValues 6 S 5 < augmentedOrbitSingularValues 6 S 4 :=
    ((h6.trans_le hc.eps_small).trans (by linarith only [inv_pos.mpr hk] :
      K⁻¹/4 < K⁻¹)).trans_le h5
  have hd := (inv_mul_lt_iff₀ hk).mp ((pivot_deletion S 3 h5).trans_lt ht.1.2)
  rcases near_cases S hK hstop hn h5 hc h6 hd with h|h
  · exact False.elim (ht.2.1 ((witness_iff hg).mpr h.1))
  have hu := margin_pos 6 hK
  have hm := margin_small 6 hK
  have hclose (i : Fin 5) : |otherBodyRates 4 w i - fittedRates 4 S i| ≤ b :=
    (SampleMinorVolume.abs_le_coordinateL2Norm
      (otherBodyRates 4 w - fittedRates 4 S) i).trans hw
  have up (i : Fin 5) : |otherBodyRates 4 w i| ≤ |fittedRates 4 S i| + b := by
    linarith only [abs_sub_abs_le_abs_sub (otherBodyRates 4 w i) (fittedRates 4 S i),hclose i]
  have hδ : |w 3| ≤ 2*b := (up 3).trans (by linarith only [ht.2.2.2.1])
  have hβ' : u/2 ≤ |otherBodyRates 4 w 1| + b := by
    have h1 := abs_sub_abs_le_abs_sub (fittedRates 4 S 1) (otherBodyRates 4 w 1)
    rw [abs_sub_comm] at h1
    linarith only [hβ,h1,hclose 1]
  have ht' : |otherBodyRates 4 w 2| ≤ 1/u+2*b := by
    have h2 : |weakest S 2 / weakest S 4 - fittedRates 4 S 2| ≤ b/2 :=
      (h.2.2.2.1 2).trans hc.err_tol
    have h3 := abs_sub_abs_le_abs_sub (fittedRates 4 S 2) (weakest S 2 / weakest S 4)
    rw [abs_sub_comm,abs_div] at h3
    have h4 : |weakest S 2| / |weakest S 4| ≤ 1/u :=
      div_le_div₀ (by norm_num) (weakest_bound S 2) hu h.2.1
    linarith only [up 2,h2,h3,h4,hb]
  exact slope_size hu hm hb hcut hβ' ht' hδ hz

variable {P δ τ β : ℝ} {T : Parameters 6} {Z : Agenda 6} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem primary_slope {z : ℝ} (hz : |z| ≤ 1/2)
    (hres : Result T Z r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 6, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 6 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 6 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 6) (hb : b.1 = .Ty) (l : (F b).Labels) (x : Input 6)
    (hx : x ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hu : x ∈ (A.Q b).piece l.1) {s : ℝ}
    (hs : s = originalUpperAffineComp x.2
      (correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val) l.2.1.1) :
    let R := slotRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s
    let p := gaugeRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s
    let B := p 1+(z+R 2)*p 3
    1 ≤ P^n * |B| ∧ margin 6 (P^T.rank)/4 ≤ |B| ∧ |(z+R 2)*p 3| ≤ |B|/2 := by
  subst s
  intro R p B
  have hp : 1 ≤ P := by linarith
  have hlegal := A.legal _ x (A.valid_mode _ _ _ hx)
  have hel := hlegal.2.2.1
  rw [hres.chart] at hel
  change modeEligible (P^T.rank) ((P^d)⁻¹) (current x) (.inr b) at hel
  rw [show b = (.Ty,b.2) from Prod.ext hb rfl] at hel
  obtain ⟨hstop,hn',h5⟩ := hnrm _ hlegal.1.2.1 hlegal.1.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hfit⟩ := hres.anchor b l x hx e he
  specialize hfit hH
  change coordinateL2Norm (otherBodyRates b.1.index R - fittedRates b.1.index (current x)) ≤
    (P^v)⁻¹ at hfit
  rw [show b.1.index = 4 by rw [hb]; rfl] at hfit
  have hsmall := inv_anti₀ (show 0 < P^d by positivity) (pow_le_pow_right₀ hp hv)
  obtain ⟨hgood,hsizes⟩ := slope_at_anchor (w:=R) (one_le_pow₀ hp)
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hp)) hcut hstop hn' h5
    hel.1 hel.2.2 (hfit.trans hsmall) hz
  have hle := (inv_anti₀ (show 0 < P^v by positivity) (pow_le_pow_right₀ hp hn)).trans
    (hsmall.trans hgood)
  rw [← one_div,div_le_iff₀ (by positivity),mul_comm] at hle
  have hB : B = R 1+z*R 3 := by
    change R 1-R 2*R 3+(z+R 2)*R 3 = _
    ring
  rw [hB]
  exact ⟨hle,hsizes⟩

#print axioms slope_size
#print axioms slope_at_anchor
#print axioms primary_slope
end PaperII.SYChart
end

/-! I1631–1641. The original b slope and all three signed suprema
are based on a single actual correction and its selected slot. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.SYChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 6} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_b (hres : Result T (jointAgenda 6) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 6, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 6 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 6 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 6 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 6) (hb : b.1 = .Ty) (l : (F b).Labels) (S : AugmentedState 6) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n) (hU₀ : 0 ≤ T.width) :
    let x := augmentedStateCoordinates 6 S
    let G := (F b).A l.1
    let j := l.2.1.1
    let i := l.2.1.2.1
    ∃ σ f ψ, YTrace (P^T.grid) ((2:ℝ)^e) (originalUpperCoefficientPullback S.1 z) σ f ∧
      OnJetSlot (F b) l x z e m σ f ψ ∧
      ∃ t p w, GlobalChart.Sampled (F b) l.1 x z j i t e m (f 0) p w ∧
      let a := f 0 0+slotRate G j i x (ψ 0) 2
      let Q := gaugeRate G j i x (ψ 0) 1+a*gaugeRate G j i x (ψ 0) 3
      let I := Icc (min p w) (max p w)
      let H := (2:ℝ)^e
      let R := max 1 (gaugeSpan G j i x e I 0)
      let V := max 1 (gaugeSpan G j i x e I 3)
      let B := P^(n+T.chartPower)
      (1 ≤ P^n*|Q| ∧ margin 6 (P^T.rank)/4 ≤ |Q| ∧
        |a*gaugeRate G j i x (ψ 0) 3| ≤ |Q|/2) ∧
      ψ 0 ∈ I ∧ (∀ y ∈ Icc 0 (((2:ℝ)^e)/2), ψ y ∈ I) ∧
      (∀ y ∈ I, (P^(n+T.chartPower))⁻¹ ≤ |gaugeRate G j i x y 1|) ∧
      AllJets G j i x r T.width e I ∧
      exactSize G j i x e I ≤ 4*B^6*(V/H)*(1+R*V/H) ∧
      ∀ v : Fin 6, v = 0 ∨ v = 3 ∨ v = 5 →
        PaperII.DChart.Span (P^T.chartPower) ((2:ℝ)^e) (gaugeRate G j i x (ψ 0) v)
          (gaugeSpan G j i x e I v) := by
  intro x G j i
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb4 : b.1.index = 4 := by rw [hb]; rfl
  have hU : T.width ≤ P^T.chartPower := by
    linarith only [hres.compare.comparison,show 1 ≤ P^T.chartPower from one_le_pow₀ hp]
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_y_jet_slot A S z b l e m hK hb4
    (hres.roster b).1 hx he
  refine ⟨σ,f,ψ,ht,hs,?_⟩
  obtain ⟨t,_,_,u,p,w,_,_,_,hm,hj,_,h0,hψ0,_,hψ⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  have hz : |f 0 0| ≤ 1/2 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (f 0) 0).trans ht.initial
  have hQ := primary_slope hz hres hP hnrm hcut hv b hb l (input S z) hx e he hH hn hu hs0
  have hlo : 1 ≤ P^n * |gaugeRate G j i x (ψ 0) 1| :=
    (original_significant hres hP hnrm hcut hv b hb l (input S z) hx e he hH hr hjet hn hu hs0).1
  have hy := (hψ 0 ⟨le_rfl,by positivity⟩).1
  have hβ (y : ℝ) (h : y ∈ Icc (min p w) (max p w)) :
      (P^(n+T.chartPower))⁻¹ ≤ |gaugeRate G j i x y 1| := by
    rw [← one_div,div_le_iff₀ (by positivity),mul_comm,pow_add,mul_assoc]
    exact hlo.trans (mul_le_mul_of_nonneg_left
      ((hj.toY.gauge_bound _ hy _ h 1 (Or.inr (Or.inl rfl))).trans
      (mul_le_mul_of_nonneg_right hU (abs_nonneg _))) (by positivity))
  refine ⟨t,p,w,h0.symm ▸ hm,hQ,hy,fun y h => (hψ y h).1,hβ,hj,?_,?_⟩
  · have hpow : P^T.chartPower ≤ P^(n+T.chartPower) := pow_le_pow_right₀ hp (by omega)
    apply hj.displacement hm.2.2.2.2.1 hr (one_le_pow₀ hp) hU₀
      (hU.trans hpow) ⟨_,hy⟩ hK ((hres.compare.speed b).trans hpow)
    intro y h
    have h1 := hβ y h
    rw [← one_div,div_le_iff₀ (by positivity),mul_comm] at h1
    exact h1
  · intro v hv'
    exact hj.toY.gauge_span hU _ hy v (hv'.imp_right Or.inr)

#print axioms assigned_b
end PaperII.SYChart.Swap
end
