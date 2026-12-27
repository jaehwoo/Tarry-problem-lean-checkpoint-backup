import RQYSFreeze
import RQYSCore

/-! The exact supremum, including the zero case, is comparable to
its anchor value without any significance assumption on the numerator. -/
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
end PaperII.RYChart.Swap
end

/-! I1658. Signed coordinate choices for Q and R at the anchor. The
quantities scaled here are w β₀ γ₀ and w β₀ m₀ where m₀ is the exact
signed quotient. The bounds compare their sizes to θW and θu_*. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Span)
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
end

/-! I1653–1665. One uniform perturbation bound on all six components,
with the choice of branch made only from the exact displacement. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
open PaperII.DChart (Rel)
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
end

/-! I1641–1665, II1228–1273. Apply the comparison to the actual swap
path on the same prepared slot. The rate, jet and axis bounds enter
before the path estimate and no propagator estimate is a hypothesis. -/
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
    let D := 1+5*(Wbound 5 b.1 K)^2
    |gaugeRate A j h x y 1| ≤ D+D^2 := by
  intro D
  let s := slotRate A j h x y
  have hs : ∀ i, |s i| ≤ D := PaperII.VChart.signed_rate_bound hest hK y hy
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
end PaperII.RYChart.Swap
end

/-! II1228–1273. Compare every row of the complete transformed path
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
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 5} {z : Gp} {I : Set ℝ}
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

structure Conditioning (b : Five 5) (K U C B : ℝ) : Prop where
  speed : 1 ≤ K
  width : 0 ≤ U
  size : 1 ≤ C
  lower : U ≤ C
  fourth : U^4 ≤ C
  anchor : let D := 1+5*(Wbound 5 b.1 K)^2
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
  have hs : 1+5*(Wbound 5 b.1 K)^2 ≤ C :=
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
end PaperII.RYChart.Swap
end
