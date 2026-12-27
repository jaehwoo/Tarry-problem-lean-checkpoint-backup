import RQYSSlope
import RQYSJets
import RQAYExtract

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
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 5} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

def uRate (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 5) (y : ℝ) :=
  (A.F j).val h x (joint 5 9) y/(gaugeRate A j h x y 1)^3

def swPath (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 5) (f : ℝ → Gp) (ψ : ℝ → ℝ) (δ : ℝ) (p : Row) (y : ℝ) :=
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
end PaperII.RYChart.Swap
end

/-! I1641. The bound uses the tenth prepared expression, including
its exact cancellations. No comparison with a nonzero u_* is needed. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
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
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 5} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperII.VChart (signed_rate_bound)

def exactSize (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 5) (e : ℕ) (I : Set ℝ) :=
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
    (hK : 1 ≤ K) (hs : 1+5*(Wbound 5 b.1 K)^2 ≤ B)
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
end PaperII.RYChart.Swap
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
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 5} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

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
    (y : ℝ) (hy : y ∈ Icc 0 4) (v : Fin 10) :
    Rel ε ((A.F j).val h x (PaperII.RYChart.Swap.joint 5 v) (ψ (δ*y)))
      ((A.F j).val h x (PaperII.RYChart.Swap.joint 5 v) (ψ 0)) :=
  slot_rel S hsmall (PaperII.RYChart.Swap.joint 5 v)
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
end PaperII.RYChart.Swap
end
