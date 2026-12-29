import HLACut
import HLAYExtract
import HLTSignificant
import HLYPhysicalBudget
import HLAJetSlot
import HLYRank

/-! I1596–1598 and II1592–1633. At the assigned anchor, the central rate survives
the τδ correction. The constants use the same rank and terminal cutoff. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LFChart (firstRate firstRate_small)
namespace PaperII.LYChart

open PaperII.LAChart (terminal_accuracy)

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

theorem central_at_anchor {K b : ℝ} {S : AugmentedState 11} {w j : Gp}
    (hK : 1 ≤ K) (hb : 0 < b) (hb' : b ≤ 1) (hcut : b ≤ (margin 11 K)^4/4096)
    (hstop : AugmentedTranslationStopped K S)
    (hn : K⁻¹ ≤ normalOrbitSingularValues 11 S 2)
    (h5 : K⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (ht : tyTests K b S) (ha : |fittedRates 4 S 0| < margin 11 K/4)
    (hβ : margin 11 K/2 ≤ |fittedRates 4 S 1|)
    (hw : coordinateL2Norm (otherBodyRates 4 w - fittedRates 4 S) ≤ b)
    (hj : |j 2| ≤ b) :
    let u := margin 11 K
    let r := yRate w j
    b ≤ |r 1| ∧ u/4 ≤ |r 1| ∧ |r 0| ≤ u/2 ∧ |r 3| ≤ 2*b ∧ |r 5| ≤ 2*b := by
  intro u r
  have hc := fixed_thresholds 11 hK hb hb'
  have h6 := ht.1.1
  have hk := zero_lt_one.trans_le hK
  have hg : augmentedOrbitSingularValues 11 S 5 < augmentedOrbitSingularValues 11 S 4 :=
    ((h6.trans_le hc.eps_small).trans (by linarith only [inv_pos.mpr hk] :
      K⁻¹/4 < K⁻¹)).trans_le h5
  have hd := (inv_mul_lt_iff₀ hk).mp ((pivot_deletion S 3 h5).trans_lt ht.1.2)
  rcases near_cases S hK hstop hn h5 hc h6 hd with h|h
  · exact False.elim (ht.2.1 ((witness_iff hg).mpr h.1))
  have hu := margin_pos 11 hK
  have hm := margin_small 11 hK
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

variable {P δ τ β : ℝ} {T : Parameters 11} {Z : Agenda 11} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem original_significant
    (hres : Result T Z r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 11, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 11 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 11) (hb : b.1 = .Ty) (l : (F b).Labels) (x : Input 11)
    (hx : x ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hu : x ∈ (A.Q b).piece l.1) {s : ℝ}
    (hs : s = originalUpperAffineComp x.2
      (correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val) l.2.1.1) :
    let w := yRate (slotRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
      (firstRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s)
    1 ≤ P^n * |w 1| ∧ margin 11 (P^T.rank)/4 ≤ |w 1| ∧
      |w 0| ≤ margin 11 (P^T.rank)/2 ∧ |w 3| ≤ 2*(P^d)⁻¹ ∧ |w 5| ≤ 2*(P^d)⁻¹ := by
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
end PaperII.LYChart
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
open PaperII.LVChart (ScaledSlot)
open PaperII.LFChart (firstRate)
namespace PaperII.LYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 11} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

def uRate (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 11) (y : ℝ) :=
  (A.F j).val h x (joint 11 9) y/(gaugeRate A j h x y 1)^3

def swPath (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 11) (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ : ℝ) (p : Row) (y : ℝ) :=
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
end PaperII.LYChart.Swap
end

/-! I1641. The bound uses the tenth prepared expression, including
its exact cancellations. No comparison with a nonzero u_* is needed. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.LYChart.Swap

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
end PaperII.LYChart.Swap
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
open PaperII.LVChart (ScaledSlot)
open PaperII.LFChart (firstRate)
namespace PaperII.LYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 11} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperII.LVChart (signed_rate_bound)

def exactSize (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 11) (e : ℕ) (I : Set ℝ) :=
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
    (hK : 1 ≤ K) (hs : 1+5*(Wbound 11 b.1 K)^2 ≤ B)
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
end PaperII.LYChart.Swap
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
open PaperII.LVChart (ScaledSlot)
open PaperII.LFChart (firstRate)
namespace PaperII.LYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 11} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

private theorem slot_rel (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hsmall : 8*|σ*δ| * U^2 ≤ ε*(2:ℝ)^e) (w : RosterExpr 11)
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
    Rel ε ((A.F j).val h x (PaperII.LYChart.Swap.joint 11 v) (ψ (δ*y)))
      ((A.F j).val h x (PaperII.LYChart.Swap.joint 11 v) (ψ 0)) :=
  slot_rel S hsmall (PaperII.LYChart.Swap.joint 11 v)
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
end PaperII.LYChart.Swap
end


/-! I1641 and II1592–1633. Propagate the central lower bound from the actual
anchor to its entire selected slot and compare all three suprema there. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.LYChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 11} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_u (hres : Result T (jointAgenda 11) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 11, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 11 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 11) (hb : b.1 = .Ty) (l : (F b).Labels) (S : AugmentedState 11) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n) (hU₀ : 0 ≤ T.width) :
    let x := augmentedStateCoordinates 11 S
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
end PaperII.LYChart.Swap
end


/-! I1631–1641, II1592–1633. The initial shear affects both the gauged β and
the left translation. Their contributions cancel in the original b slope. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LFChart (firstRate firstRate_small)
namespace PaperII.LYChart

open PaperII.LAChart (terminal_accuracy)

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

private theorem slope_at_anchor {K b : ℝ} {S : AugmentedState 11} {w : Gp} {z : ℝ}
    (hK : 1 ≤ K) (hb : 0 < b) (hb' : b ≤ 1) (hcut : b ≤ (margin 11 K)^4/4096)
    (hstop : AugmentedTranslationStopped K S)
    (hn : K⁻¹ ≤ normalOrbitSingularValues 11 S 2)
    (h5 : K⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (ht : tyTests K b S)
    (hβ : margin 11 K/2 ≤ |fittedRates 4 S 1|)
    (hw : coordinateL2Norm (otherBodyRates 4 w - fittedRates 4 S) ≤ b)
    (hz : |z| ≤ 1/2) :
    let u := margin 11 K
    b ≤ |w 1+z*w 3| ∧ u/4 ≤ |w 1+z*w 3| ∧ |(z+w 2)*w 3| ≤ |w 1+z*w 3|/2 := by
  intro u
  have hc := fixed_thresholds 11 hK hb hb'
  have h6 := ht.1.1
  have hk := zero_lt_one.trans_le hK
  have hg : augmentedOrbitSingularValues 11 S 5 < augmentedOrbitSingularValues 11 S 4 :=
    ((h6.trans_le hc.eps_small).trans (by linarith only [inv_pos.mpr hk] :
      K⁻¹/4 < K⁻¹)).trans_le h5
  have hd := (inv_mul_lt_iff₀ hk).mp ((pivot_deletion S 3 h5).trans_lt ht.1.2)
  rcases near_cases S hK hstop hn h5 hc h6 hd with h|h
  · exact False.elim (ht.2.1 ((witness_iff hg).mpr h.1))
  have hu := margin_pos 11 hK
  have hm := margin_small 11 hK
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

variable {P δ τ β : ℝ} {T : Parameters 11} {Z : Agenda 11} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem primary_slope {z : ℝ} (hz : |z| ≤ 1/2)
    (hres : Result T Z r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 11, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 11 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 11) (hb : b.1 = .Ty) (l : (F b).Labels) (x : Input 11)
    (hx : x ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hu : x ∈ (A.Q b).piece l.1) {s : ℝ}
    (hs : s = originalUpperAffineComp x.2
      (correctionFrame b.1.index.succAbove ((A.Q b).u l.1 ⟨x,hu⟩).val) l.2.1.1) :
    let R := slotRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s
    let p := gaugeRate ((F b).A l.1) l.2.1.1 l.2.1.2.1 x.1 s
    let B := p 1+(z+R 2)*p 3
    1 ≤ P^n * |B| ∧ margin 11 (P^T.rank)/4 ≤ |B| ∧ |(z+R 2)*p 3| ≤ |B|/2 := by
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
end PaperII.LYChart
end

/-! I1631–1641. The original b slope and all three signed suprema
are based on a single actual correction and its selected slot. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.LYChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 11} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

theorem assigned_b (hres : Result T (jointAgenda 11) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 11, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 11 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 11) (hb : b.1 = .Ty) (l : (F b).Labels) (S : AugmentedState 11) (z : Gp)
    (hx : input S z ∈ A.receive ⟨.inr b,l⟩) (e : ℕ)
    (he : GlobalChart.level (F:=F) ⟨.inr b,l⟩ = some e)
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hr : 1 ≤ r)
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n) (hU₀ : 0 ≤ T.width) :
    let x := augmentedStateCoordinates 11 S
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
      (1 ≤ P^n*|Q| ∧ margin 11 (P^T.rank)/4 ≤ |Q| ∧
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
end PaperII.LYChart.Swap
end

/-! I1645, I1660–1665. Signed diagonal conjugation for the actual
row path. No component of its generator is discarded. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.LVChart (ScaledSlot)
open PaperII.LFChart (firstRate)
namespace PaperII.LYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 11} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

def scale (X Y Z : ℝ) (p : Row) : Row := ![X*p 0,Y*p 1,Z*p 2,p 3]

theorem scaled_zero {X Y Z : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (p : Row) : scale X Y Z (scale X⁻¹ Y⁻¹ Z⁻¹ p) = p := by
  ext i
  fin_cases i <;> simp [scale,← mul_assoc,hX,hY,hZ]

theorem scaled_deriv {X Y Z p q u d g k y : ℝ} {F : ℝ → Row}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (h : HasDerivWithinAt F (field p q u d g k (F y)) (Icc (0:ℝ) 4) y) :
    HasDerivWithinAt (fun a => scale X Y Z (F a))
      (field p (q*Y/X) (u*X/Y) (d*Z/Y) (g/Z) (k/X) (scale X Y Z (F y)))
        (Icc (0:ℝ) 4) y := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  fin_cases i
  · convert ((hasDerivWithinAt_pi.mp h 0).const_mul X) using 1
    simp [scale,field]
    field_simp
    ring
  · convert ((hasDerivWithinAt_pi.mp h 1).const_mul Y) using 1
    simp [scale,field]
    field_simp
    ring
  · convert ((hasDerivWithinAt_pi.mp h 2).const_mul Z) using 1
    simp [scale,field]
    field_simp
    ring
  · convert (hasDerivWithinAt_pi.mp h 3) using 1
    simp [scale,field]
    field_simp
    ring

def normalized (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 11) (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ X Y Z : ℝ) (p : Row) (s : ℝ) :=
  scale X Y Z (swPath A j h x f ψ δ (scale X⁻¹ Y⁻¹ Z⁻¹ p) s)

def localError (a ε X Y Z w α β γ D m : ℝ) : Prop :=
  Errors ε (w*(D/β)*α) (w*β*m*Y/X-a) (w*α*X/Y)
    (w*β*Z/Y-1) (w*γ/Z-1) (w/X-(1-a))

theorem compared_actual {X Y Z a : ℝ}
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hc : b.1.index = 4)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (ha : a = 0 ∨ a = 1) (he : 0 ≤ ε) (hle : 65536*ε ≤ 1)
    (hb : ∀ y ∈ Icc (0:ℝ) 4,
      let W := gaugeRate A j h x (ψ (δ*y))
      W 1 ≠ 0 ∧ localError a ε X Y Z (σ*δ) (W 0) (W 1) (W 5) (W 3)
        (uRate A j h x (ψ (δ*y))))
    (p : Row) (s : ℝ) (hs : s ∈ Icc 0 4) :
    ‖normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*ε*‖p‖ := by
  refine propagator ha he hle (g := normalized A j h x f ψ δ X Y Z p)
    ?_ ?_ s hs
  · intro y hy
    obtain ⟨hn,hu⟩ := hb y hy
    refine ⟨_,_,_,_,_,_,scaled_deriv hX hY hZ
      (actual_field S hc y hy hn (scale X⁻¹ Y⁻¹ Z⁻¹ p)),?_⟩
    let W := gaugeRate A j h x (ψ (δ*y))
    have hn' : W 1 ≠ 0 := hn
    have compress (u : ℝ) : σ*δ*W 1*(u/W 1) = σ*δ*u := by field_simp;ring
    have hp : σ*δ*W 1*(W 3/W 1*W 0/W 1) = σ*δ*(W 3/W 1)*W 0 := by
      rw [compress,mul_assoc (σ*δ) (W 3/W 1)]
    change Errors ε (σ*δ*W 1*(W 3/W 1*W 0/W 1)) _ (σ*δ*W 1*(W 0/W 1)*X/Y) _
      (σ*δ*W 1*(W 5/W 1)/Z-1) (σ*δ*W 1*(1/W 1)/X-(1-a))
    simp only [hp,compress,mul_one]
    exact hu
  · simp only [normalized,swPath_zero,scaled_zero hX hY hZ]

#print axioms scaled_zero
#print axioms scaled_deriv
#print axioms compared_actual
end PaperII.LYChart.Swap
end

/-! Normalization at the anchor and variation of all core entries.
The mixed branch can have zero A coefficient throughout. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Rel)
namespace PaperII.LYChart.Swap

variable {B H U V W w θ α D β X Y Z m γ b g u a ε E : ℝ}

theorem ratio {a b : ℝ} (h : Rel ε a b) (hb : b ≠ 0) :
    |a/b-1| ≤ ε := by
  rw [div_sub_one hb,abs_div,div_le_iff₀ (abs_pos.mpr hb)]
  exact h

theorem jointly (hs : Rel ε β b) (hu : Rel (64*ε) m u) (he' : ε ≤ 1) :
    Rel (129*ε) (β*m) (b*u) := by
  change |β*m-b*u| ≤ _
  rw [show β*m-b*u = β*(m-u)+(β-b)*u by ring,abs_mul b]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add (pairs (hs.bound he') hu)
    (pairs hs (le_refl |u|))).trans_eq (by ring)

theorem core (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (hY' : Y = w*b*Z) (hZ' : Z = w*g)
    (hs : Rel ε β b) (hu : Rel (64*ε) m u) (hg : Rel ε γ g)
    (ha : a = 0 ∨ a = 1) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (herr : 259*ε ≤ E)
    (hA : |w*b*u*Y/X-a| ≤ ε)
    (hT : |w/X-(1-a)| ≤ E)
    (hlo : |w*(D/β)*α| + |w*α*X/Y| ≤ E) :
    localError a E X Y Z w α β γ D m := by
  have hF : |w*γ/Z-1| ≤ ε := ratio (show Rel ε (w*γ) Z by rw [hZ']; exact hg.mul w) hZ
  have hD : |w*β*Z/Y-1| ≤ ε := by
    have hh := (hs.mul w).mul Z
    rw [mul_comm Z, mul_comm Z,← hY'] at hh
    exact ratio hh hY
  have hma : |a| ≤ 1 := by rcases ha with rfl|rfl <;> norm_num
  have h0 : |w*b*u*Y/X| ≤ 2 := by
    have ht := (abs_sub_abs_le_abs_sub _ _).trans hA
    linarith
  have hr : Rel (129*ε) (w*β*m*Y/X) (w*b*u*Y/X) := by
    have h1 := (jointly hs hu he').mul (w*Y/X)
    rw [show w*Y/X*(β*m) = w*β*m*Y/X by ring,
      show w*Y/X*(b*u) = w*b*u*Y/X by ring] at h1
    exact h1
  have hv : |w*β*m*Y/X-a| ≤ E := by
    refine (abs_sub_le _ (w*b*u*Y/X) _).trans ?_
    exact (add_le_add (show |w*β*m*Y/X-w*b*u*Y/X| ≤ 129*ε*2 from
      le_trans hr (mul_le_mul_of_nonneg_left h0 (by positivity))) hA).trans (by linarith)
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hlo,hv,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hlo,hD.trans (by linarith),
    hF.trans (by linarith),hT⟩

#print axioms ratio
#print axioms jointly
#print axioms core
end PaperII.LYChart.Swap
end


/-! The exact supremum, including the zero case, is comparable to
its anchor value without any significance assumption on the numerator. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.LVChart (ScaledSlot)
open PaperII.LFChart (firstRate)
namespace PaperII.LYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 11} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

theorem span_ratio {C v β a b : ℝ} (hC : 0 ≤ C)
    (hb : b ≠ 0) (hβ : β ≠ 0)
    (h1 : |a| ≤ C*|v|) (h2 : |b| ≤ C*|β|) :
    |a/β^3| ≤ C^4*|v/b^3| := by
  rw [abs_div,abs_div,abs_pow,abs_pow,← mul_div_assoc,
    div_le_div_iff₀ (pow_pos (abs_pos.mpr hβ) _) (pow_pos (abs_pos.mpr hb) _)]
  exact (mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) h2 _) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem AllJets.exact_span (hj : AllJets A j h x r U e I)
    {C : ℝ} (hU : 0 ≤ U) (hc : U^4 ≤ C)
    (hb : ∀ y ∈ I, gaugeRate A j h x y 1 ≠ 0) (p : ℝ) (hp : p ∈ I) :
    Span C ((2:ℝ)^e) (uRate A j h x p) (exactSize A j h x e I) := by
  let g := fun s => uRate A j h x s
  let S := (fun s => |g s|) '' I
  have hu : C*|g p| ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    apply span_ratio hU (hb _ hp) (hb _ hs) _ (hj.toY.gauge_bound _ hp _ hs 1 (.inr (.inl rfl)))
    simpa only [pow_zero,one_mul] using hj.joint 9 p hp 0 (Nat.zero_le _) s hs
  have hm : |g p| ∈ S := ⟨p,hp,rfl⟩
  refine ⟨mul_le_mul_of_nonneg_left (le_csSup ⟨_,hu⟩ hm) (by positivity),?_⟩
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (csSup_le ⟨_,hm⟩ hu) (by positivity)

#print axioms span_ratio
#print axioms AllJets.exact_span
end PaperII.LYChart.Swap
end

/-! I1658. Signed coordinate choices for Q and R at the anchor. The
quantities scaled here are w β₀ γ₀ and w β₀ m₀ where m₀ is the exact
signed quotient. The bounds compare their sizes to θW and θu_*. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Span)
namespace PaperII.LYChart.Swap

variable {B C H U V W m w θ b g u Y Z X a : ℝ}

theorem anchored (hC : 1 ≤ C) (hc : C^3 ≤ B) (hH : 0 < H) (ht : 0 < θ)
    (hw : |w| ≤ θ*H) (hw' : θ*H ≤ C*|w|)
    (hb : |b| ≤ C) (hb' : 1 ≤ C*|b|) (hg : Span C H g W) :
    |w*b*g| ≤ B*(θ*W) ∧ θ*W ≤ B*|w*b*g| := by
  have hp : 0 < C := by linarith
  have hCB : C ≤ B := (le_self_pow₀ hC (by norm_num)).trans hc
  have hn : 0 ≤ W := (by positivity : 0 ≤ H*|g|).trans hg.lo
  constructor
  · calc
      _ ≤ θ*H*B*|g| := pairs (pairs hw (hb.trans hCB)) le_rfl
      _ = B*(θ*(H*|g|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hg.lo ht.le) (by linarith)
  calc
    _ ≤ θ*(C*(H*|g|)) := by have := hg.hi;gcongr
    _ = C*(θ*H)*1*|g| := by ring
    _ ≤ C*(C*|w|)*(C*|b|)*|g| := by gcongr
    _ = C^3*|w*b*g| := by rw [abs_mul,abs_mul];ring
    _ ≤ _ := by gcongr

structure Axes (B θ W m w b g u a X Y Z : ℝ) : Prop where
  nonzero : X ≠ 0 ∧ Y ≠ 0 ∧ Z ≠ 0
  yz : Y = w*b*Z ∧ Z = w*g
  model : a = 0 ∨ a = 1
  ratio : |X/Y| ≤ B*localX θ (m*W)/(θ*W)
  drift : |w/X-(1-a)| ≤ 1/B^7
  shear : |w*b*u*Y/X-a| ≤ 1/B^7

theorem build_axes (hB : 8 ≤ B) (hW : 0 < W) (ht : 0 < θ) (hw : w ≠ 0)
    (hg : |w*b*g| ≤ B*(θ*W) ∧ θ*W ≤ B*|w*b*g|)
    (hu : |w*b*u| ≤ B*(θ*m) ∧ θ*m ≤ B*|w*b*u|)
    (ha : (a = 1 ∧ θ = thetaQ B ∧ cutoff B ≤ m*W) ∨
          (a = 0 ∧ θ = thetaR B ∧ m*W ≤ cutoff B)) :
    ∃ X, Axes B θ W m w b g u a X (w*b*(w*g)) (w*g) := by
  have h : 0 < B := by linarith
  let l := w*b*g
  let k := w*b*u
  let Y := w*b*(w*g)
  have hl : l ≠ 0 := abs_pos.mp (pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity : 0 < θ*W) hg.2) h.le)
  have ey : Y = w*l := by unfold Y l;ring
  have hY : Y ≠ 0 := ey.symm ▸ mul_ne_zero hw hl
  have hZ : w*g ≠ 0 := right_ne_zero_of_mul hY
  have hh : B^2*(1/B^9) = 1/B^7 := by field_simp;ring
  have hpos : 0 < |l| := abs_pos.mpr hl
  rcases ha with ⟨rfl,rfl,hq⟩|⟨rfl,rfl,hr⟩
  · obtain ⟨_,hx,hx'⟩ := order_Q hB hq
    have hm : 0 < m*W := lt_of_lt_of_le (by unfold cutoff; positivity) hq
    have hk : k ≠ 0 := abs_pos.mp (pos_of_mul_pos_right (lt_of_lt_of_le
      (mul_pos ht (pos_of_mul_pos_left hm hW.le)) hu.2) h.le)
    have he : k*Y = w*(k*l) := by rw [ey];ring
    refine ⟨k*Y,⟨mul_ne_zero hk hY,hY,hZ⟩,⟨rfl,rfl⟩,.inr rfl,?_,?_,?_⟩
    · change |k*Y/Y| ≤ _
      rw [mul_div_cancel_right₀ _ hY,hx]
      exact hu.1.trans_eq (by field_simp;ring)
    · change |w/(k*Y)-(1-1)| ≤ _
      rw [sub_self,sub_zero,he,← div_div,div_self hw,abs_div,abs_one]
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hx' (sq_nonneg B)).trans_eq hh)
      rw [← mul_div_assoc,div_le_div_iff₀ (abs_pos.mpr (mul_ne_zero hk hl))
        (by positivity),one_mul,mul_one,abs_mul]
      exact (show (thetaQ B)^2*(m*W) = (thetaQ B*m)*(thetaQ B*W) by ring).le.trans
        ((mul_le_mul hu.2 hg.2 (by positivity) (by positivity)).trans_eq (by unfold k l; ring))
    · change |k*Y/(k*Y)-1| ≤ _
      rw [div_self (mul_ne_zero hk hY),sub_self,abs_zero]
      positivity
  · obtain ⟨_,_,hx,hx'⟩ := order_R hB hr
    refine ⟨w,⟨hw,hY,hZ⟩,⟨rfl,rfl⟩,.inl rfl,?_,?_,?_⟩
    · change |w/Y| ≤ _
      rw [ey,← div_div,div_self hw,abs_div,abs_one,hx,mul_one,
        div_le_div_iff₀ hpos (by positivity),one_mul]
      exact hg.2
    · rw [div_self hw,sub_zero,sub_self,abs_zero]
      positivity
    · change |k*Y/w-0| ≤ _
      rw [sub_zero,ey,← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ hw]
      refine (pairs hu.1 hg.1).trans ?_
      exact (show B*(thetaR B*m)*(B*(thetaR B*W)) = B^2*((thetaR B)^2*(m*W))
        by ring).le.trans ((mul_le_mul_of_nonneg_left hx' (sq_nonneg B)).trans_eq hh)

#print axioms anchored
#print axioms build_axes
end PaperII.LYChart.Swap
end

/-! I1653–1665. One uniform perturbation bound on all six components,
with the choice of branch made only from the exact displacement. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Rel)
namespace PaperII.LYChart.Swap

variable {B H U V W m w θ b g u Y Z X a α β γ D v : ℝ}

theorem small (hB : 256 ≤ B) :
    1/B^7 ≤ 1/2 ∧ 259*(1/B^7) ≤ 1/B^4 ∧ 65536*(1/B^4) ≤ 1 := by
  have h1 : 1 ≤ B := by linarith
  have h : 0 < B := by linarith
  have h2 : 2 ≤ B^7 := (by linarith : 2 ≤ B).trans (le_self_pow₀ h1 (by norm_num))
  have h3 : 259 ≤ B^3 := by
    calc
      _ ≤ (256:ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr
  have h4 : 65536 ≤ B^4 := by
    calc
      _ ≤ (256:ℝ)^4 := by norm_num
      _ ≤ _ := by gcongr
  refine ⟨one_div_le_one_div_of_le (by norm_num) h2,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1/B^7)).trans_eq
      (by field_simp;ring)
  · exact (mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 1/B^4)).trans_eq
      (by field_simp)

theorem Axes.error (axes : Axes B θ W m w b g u a X Y Z)
    (hB : 256 ≤ B) (hH : 0 < H) (hU : 0 ≤ U) (hV : 0 < V) (hW : 0 < W)
    (ht : 0 < θ) (ht' : θ ≤ thetaQ B)
    (hw : |w| ≤ θ*H) (ha : H*|α| ≤ U) (hd : H*|D| ≤ V) (hb : 1 ≤ B*|β|)
    (hm0 : 0 ≤ m) (hm : m ≤ B*(V/H)*(1+U*V/H))
    (hr : U*V/H ≤ B) (hs : B^9 ≤ V*W/H)
    (hβ : Rel (1/B^7) β b) (hγ : Rel (1/B^7) γ g) (hu : Rel (64*(1/B^7)) v u) :
    localError a (1/B^4) X Y Z w α β γ D v := by
  have h : 0 < B := by linarith
  obtain ⟨he,he',_⟩ := small hB
  have hh : 1/B^7 ≤ 1/B^4 := by linarith [show 0 ≤ 1/B^7 by positivity]
  refine core axes.nonzero.2.1 axes.nonzero.2.2 axes.yz.1 axes.yz.2
    hβ hu hγ axes.model (by positivity) (by linarith) he' axes.shear
    (axes.drift.trans hh) ?_
  have h1 := nontriangular hH hU hV hW (by linarith : 1 ≤ B) ht hw ha hd hb hm0 hm axes.ratio
  have he'' := order_budget (by linarith : 8 ≤ B) (by positivity) hr hs ht.le ht'
  have h2 : budget (U*V/H) (V*W/H) θ ≤ 1/B^6 := by
    linarith only [he'',ht,show 0 ≤ 1/B^9 by positivity]
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq (by field_simp;ring))

#print axioms small
#print axioms Axes.error
end PaperII.LYChart.Swap
end

/-! I1641–1665, II1592–1633. Apply the comparison to the actual swap
path on the same prepared slot. The rate, jet and axis bounds enter
before the path estimate and no propagator estimate is a hypothesis. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.LVChart (ScaledSlot)
open PaperII.LFChart (firstRate)
namespace PaperII.LYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 11} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

variable {B C θ a : ℝ}

theorem freeze_cost (hB : 256 ≤ B) (hu : 8*U^2 ≤ B^2)
    (ht : θ ≤ thetaQ B) (hw : |σ*δ| ≤ θ*(2:ℝ)^e) :
    8*|σ*δ| *U^2 ≤ 1/B^7*(2:ℝ)^e := by
  have hb : 0 < B := by linarith
  have hw' := hw.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  calc
    _ = |σ*δ| *(8*U^2) := by ring
    _ ≤ thetaQ B*(2:ℝ)^e*B^2 := mul_le_mul hw' hu (by positivity)
      (by unfold thetaQ; positivity)
    _ = _ := by unfold thetaQ;field_simp;ring

theorem beta_upper (hest : SlotEstimate A j h t x r U e I)
    (hK : 1 ≤ K) (y : ℝ) (hy : y ∈ I) :
    let D := 1+5*(Wbound 11 b.1 K)^2
    |gaugeRate A j h x y 1| ≤ D+D^2 := by
  intro D
  let s := slotRate A j h x y
  have hs : ∀ i, |s i| ≤ D := PaperII.LVChart.signed_rate_bound hest hK y hy
  change |s 1-s 2*s 3| ≤ _
  exact (abs_sub _ _).trans (add_le_add (hs 1) ((pairs (hs 2) (hs 3)).trans_eq (by ring)))

theorem AllJets.normalized (hj : AllJets A j h x r U e I)
    (S : ScaledSlot A j h t x z I σ δ f ψ) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (hC : 1 ≤ C) (hB : 256 ≤ B) (hCB : C ≤ B) (hU : U ≤ C) (hu : 8*U^2 ≤ B^2)
    (ht : 0 < θ) (ht' : θ ≤ thetaQ B)
    (hw : |σ*δ| ≤ θ*(2:ℝ)^e)
    (hb : ∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) :
    let H := (2:ℝ)^e
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    let W := gaugeSpan A j h x e I 5
    let m := exactSize A j h x e I
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    0 < W → R*V/H ≤ B → B^9 ≤ V*W/H → 0 ≤ m → m ≤ B*(V/H)*(1+R*V/H) →
    ∀ X Y Z, Axes B θ W m (σ*δ) (G 1) (G 5) v a X Y Z →
    ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
      ‖Swap.normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*(1/B^4)*‖p‖ := by
  intro H R V W m G v hW hR hσ hm0 hm X Y Z axes p s hs
  have hp : 0 < B := by linarith
  have h0 : ψ 0 ∈ I := by
    simpa using S.member 0 ⟨le_rfl,by norm_num⟩
  have hn (y : ℝ) (hy : y ∈ I) : gaugeRate A j h x y 1 ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le (hb y hy)) (by linarith))
  have hsmall := freeze_cost hB hu ht' hw
  refine compared_actual S hc axes.nonzero.1 axes.nonzero.2.1 axes.nonzero.2.2
    axes.model (by positivity) (small hB).2.2 ?_ p s hs
  intro y hy
  have hmem := S.member y hy
  refine ⟨hn _ hmem,axes.error hB (by positivity)
    (zero_le_one.trans (le_max_left _ _)) (zero_lt_one.trans_le (le_max_left _ _))
    hW ht ht' hw ?_ ?_ ?_ hm0 hm hR hσ (hj.toY.freeze S hr hsmall y hy 1)
    (hj.toY.freeze S hr hsmall y hy 5) (hj.frozen_u S hr hsmall (small hB).1 (hn _ h0) y hy)⟩
  · exact (hj.toY.gauge_span hU _ hmem 0 (.inl rfl)).lo.trans (le_max_right _ _)
  · exact (hj.toY.gauge_span hU _ hmem 3 (.inr (.inr (.inl rfl)))).lo.trans (le_max_right _ _)
  · exact (hb _ hmem).trans (mul_le_mul_of_nonneg_right hCB (abs_nonneg _))

#print axioms freeze_cost
#print axioms beta_upper
#print axioms AllJets.normalized
end PaperII.LYChart.Swap
end

/-! II1592–1633. Compare every row of the complete transformed path
with its model on a scaled portion of the actual prepared interval.
The assumptions are the stopped data, conditioning inequalities, the
two product tests and the prescribed comparison fraction. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.LVChart (ScaledSlot)
open PaperII.LFChart (firstRate)
namespace PaperII.LYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 11} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

variable {B C θ a : ℝ}

def Branch (B x a θ : ℝ) :=
  (a = 1 ∧ θ = thetaQ B ∧ cutoff B ≤ x) ∨ (a = 0 ∧ θ = thetaR B ∧ x ≤ cutoff B)

theorem branch_exists (B x : ℝ) : ∃ a θ, Branch B x a θ := by
  rcases le_total (cutoff B) x with h|h
  · exact ⟨1,thetaQ B,.inl ⟨rfl,rfl,h⟩⟩
  · exact ⟨0,thetaR B,.inr ⟨rfl,rfl,h⟩⟩

theorem Branch.step {u : ℝ} (ha : Branch B u a θ) (hB : 256 ≤ B) :
    0 < θ ∧ θ ≤ thetaQ B := by
  have h : 8 ≤ B := by linarith
  rcases ha with ⟨_,rfl,hx⟩|⟨_,rfl,hx⟩
  · exact ⟨(order_Q h hx).1,le_rfl⟩
  · exact ⟨(order_R h hx).1,(order_R h hx).2.1⟩

structure Conditioning (b : Five 11) (K U C B : ℝ) : Prop where
  speed : 1 ≤ K
  width : 0 ≤ U
  size : 1 ≤ C
  lower : U ≤ C
  fourth : U^4 ≤ C
  anchor : let D := 1+5*(Wbound 11 b.1 K)^2
           D+D^2 ≤ C
  step : 8*U^2 ≤ B^2
  compare : C^3 ≤ B
  coefficient : 4*C^6 ≤ B
  enough : 256 ≤ B

theorem AllJets.full_comparison (hj : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (S : ScaledSlot A j h t x z I σ δ f ψ)
    (hc : b.1.index = 4) (hr : 1 ≤ r) (k : Conditioning b K U C B)
    (hb : ∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) :
    let H := (2:ℝ)^e
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    let W := gaugeSpan A j h x e I 5
    let m := exactSize A j h x e I
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    let w := σ*δ
    R*V/H ≤ B → B^9 ≤ V*W/H → Branch B (m*W) a θ → |w| ≤ θ*H → θ*H ≤ C*|w| →
    ∃ X Y Z, Axes B θ W m w (G 1) (G 5) v a X Y Z ∧
      ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
        ‖Swap.normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*(1/B^4)*‖p‖ := by
  intro H R V W m G v w hR hσ ha hw hw'
  have hH : 0 < H := by unfold H;positivity
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  have hR0 : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) k.enough
  have hC : 0 < C := zero_lt_one.trans_le k.size
  have hVW := (le_div_iff₀ hH).mp hσ
  have hW : 0 < W := pos_of_mul_pos_right
    ((by positivity : 0 < B^9*H).trans_le hVW) hV.le
  have h0 : ψ 0 ∈ I := by simpa using S.member 0 ⟨le_rfl,by norm_num⟩
  have hn (y : ℝ) (hy : y ∈ I) : gaugeRate A j h x y 1 ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le (hb y hy)) hC.le)
  obtain ⟨ht,ht'⟩ := ha.step k.enough
  have hw0 := abs_pos.mp (pos_of_mul_pos_right ((mul_pos ht hH).trans_le hw') hC.le)
  have hb0 : |G 1| ≤ C := (beta_upper hest k.speed _ h0).trans k.anchor
  have hg := hj.toY.gauge_span k.lower _ h0 5 (.inr (.inr (.inr rfl)))
  have hv := hj.exact_span k.width k.fourth hn _ h0
  have hm0 : 0 ≤ m := (by positivity : 0 ≤ H*|v|).trans hv.lo
  have hs : 1+5*(Wbound 11 b.1 K)^2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans k.anchor
  have hm : m ≤ B*(V/H)*(1+R*V/H) := by
    have h1 := hj.displacement hest hr k.size k.width k.lower ⟨_,h0⟩ k.speed hs hb
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      k.coefficient (by positivity)) (by positivity))
  have hCB : C ≤ B := (le_self_pow₀ k.size (by norm_num)).trans k.compare
  obtain ⟨X,axes⟩ := build_axes (by linarith [k.enough] : 8 ≤ B) hW ht hw0
    (anchored k.size k.compare hH ht hw hw' hb0 (hb _ h0) hg)
    (anchored k.size k.compare hH ht hw hw' hb0 (hb _ h0) hv) ha
  exact ⟨X,_,_,axes,hj.normalized S hc hr k.size k.enough hCB k.lower k.step ht ht'
    hw hb hW hR hσ hm0 hm _ _ _ axes⟩

#print axioms branch_exists
#print axioms Branch.step
#print axioms AllJets.full_comparison
end PaperII.LYChart.Swap
end


/-! Uniform conditioning before the two comparison fractions are chosen.
The matrix-entry tolerance is independent of the final size parameter. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
namespace PaperII.LYChart.Swap

structure Powers (K U N C B L ε : ℝ) : Prop where
  n8 : 8 ≤ N
  nc : N^10 ≤ C
  nb : N^100 ≤ B
  cond : ∀ b, Conditioning b K U C B
  bl : B^12 ≤ L
  pos : 0 < ε
  unit : ε ≤ 1
  small : 8388608*(1/B^4) ≤ ε
  cb : C+1 ≤ B
  b8 : 8 ≤ B
  nl : N^60 ≤ L

variable {N C B K U : ℝ}

private theorem cond_scalars (hn : 8 ≤ N) (hb : N^100 ≤ B) (hc : C = N^10) :
    1 ≤ C ∧ N ≤ C ∧ N^4 ≤ C ∧ N+N^2 ≤ C ∧ 8*N^2 ≤ B^2 ∧
    C^3 ≤ B ∧ 4*C^6 ≤ B ∧ 256 ≤ B ∧ C+1 ≤ B := by
  subst C
  have h1 : 1 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have hg (i : ℕ) (hi : i ≤ 100) : N^i ≤ B := (pow_le_pow_right₀ h1 hi).trans hb
  have h10 : N ≤ N^10 := by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 10 by decide)
  have h3 : 256 ≤ B := ((by norm_num : (256:ℝ) ≤ 8^3).trans
    (pow_le_pow_left₀ (by norm_num) hn 3)).trans (hg 3 (by decide))
  refine ⟨one_le_pow₀ h1,h10,pow_le_pow_right₀ h1 (by decide),?_,?_,?_,?_,h3,?_⟩
  · refine le_trans ?_ (pow_le_pow_right₀ h1 (show 3 ≤ 10 by decide))
    nlinarith only [hn,mul_le_mul_of_nonneg_right hn hp.le,
      mul_le_mul_of_nonneg_right hn (sq_nonneg N)]
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (hg 2 (by decide)) 2)
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 8 ≤ N^2 by nlinarith) (sq_nonneg N)]
  · rw [← pow_mul]
    exact hg _ (by decide)
  · rw [← pow_mul]
    refine le_trans ?_ (hg 61 (by decide))
    rw [pow_succ' N 60]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · refine le_trans ?_ (hg 11 (by decide))
    rw [pow_succ']
    linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ N^10 by positivity),h10,hn]

theorem condition_model {r : ℕ} {D : Five 11 → ℝ} {M : ℝ}
    (hK : 1 ≤ K) (hU : 0 ≤ U) (hM : 1 ≤ M)
    (hc : ComparisonBound 11 r K U D M) (hN : M ≤ N)
    (hn : 8 ≤ N) (hb : N^100 ≤ B) (hC : C = N^10) :
    (∀ b, Conditioning b K U C B) ∧ C+1 ≤ B ∧ 8 ≤ B := by
  obtain ⟨h1,h₂,h4,h₃,hs,hc3,hc6,hb',hcb⟩ := cond_scalars hn hb hC
  have hu : U ≤ N := (show U ≤ M by linarith only [hc.comparison,hM]).trans hN
  refine ⟨?_,hcb,by linarith only [hb']⟩
  intro b
  refine ⟨hK,hU,h1,hu.trans h₂,(pow_le_pow_left₀ hU hu 4).trans h4,?_,?_,hc3,hc6,hb'⟩
  · have hbound := (hc.speed b).trans hN
    exact (add_le_add hbound (pow_le_pow_left₀ (by positivity) hbound 2)).trans h₃
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU hu 2) (by norm_num)).trans hs

#print axioms cond_scalars
#print axioms condition_model
end PaperII.LYChart.Swap
end

/-! Choose a single pair of powers for all slots, before the final
short-scale exponent. Include a freely imposed lower bound on b. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
namespace PaperII.LYChart.Swap

private theorem precision_power (P : ℝ) (hP : 2 ≤ P) (k b : ℕ) (h : 23+k ≤ b) :
    8388608*(1/(P^b)^4) ≤ (P^k)⁻¹ := by
  have hp : 1 ≤ P := by linarith
  have h23 : 8388608 ≤ P^23 :=
    (show (8388608:ℝ) = 2^23 by norm_num).le.trans
      (pow_le_pow_left₀ (by norm_num) hP _)
  have hgoal : 8388608*P^k ≤ (P^b)^4 := by
    rw [← pow_mul]
    exact (mul_le_mul_of_nonneg_right h23 (by positivity)).trans
      ((pow_add P 23 k).ge.trans (pow_le_pow_right₀ hp (by omega)))
  rw [← one_div,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact hgoal

theorem power_choice (n k b₀ : ℕ) (hn : 3 ≤ n) :
    ∃ c b : ℕ, b₀ ≤ b ∧ ∀ l : ℕ, 12*b + 60*n ≤ l →
      ∀ P : ℝ, 2 ≤ P → ∀ {g r : ℕ} {K U : ℝ} {D : Five 11 → ℝ},
        1 ≤ K → 0 ≤ U → ComparisonBound 11 r K U D (P^g) → 5*g ≤ n →
        Powers K U (P^n) (P^c) (P^b) (P^l) (P^k)⁻¹ := by
  let b := b₀+100*n+k+23
  refine ⟨n*10,b,by unfold b;omega,?_⟩
  intro l hl P hP g r K U D hK hU hc hg
  have hp : 1 ≤ P := by linarith
  have h8 : 8 ≤ P^n := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hP 3
    exact (show (8:ℝ) = 2^3 by norm_num).le.trans (h.trans (pow_le_pow_right₀ hp hn))
  have hnB : (P^n)^100 ≤ P^b := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by unfold b;omega)
  obtain ⟨hcond,hcb,hb⟩ := condition_model hK hU (one_le_pow₀ hp) hc
    (pow_le_pow_right₀ hp (by omega)) h8 hnB (pow_mul P n 10)
  refine ⟨h8,(pow_mul P n 10).ge,hnB,hcond,?_,by positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ hp),precision_power P hP k b (by unfold b;omega),
    hcb,hb,?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by omega)
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by omega)

#print axioms precision_power
#print axioms power_choice
end PaperII.LYChart.Swap
end
