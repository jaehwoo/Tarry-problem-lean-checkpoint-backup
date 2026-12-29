import HLYAnchored
import HLYDirect
import HLYSAssigned
import HLYCalibratedMinor
import HLYTenCatalogue
import HLYPhysicalBudget

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

variable {w ε δ a : ℝ} {g r : ℝ → Gp} {p : Gp}

theorem b_speed {β u v D X d : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (he : δ ≤ ε/2^24)
    (hu : Rel δ u β) (hv : Rel δ v d)
    (hD : |D| ≤ 8*X)
    (hn : β+a*d ≠ 0) (ha : |a*d| ≤ |β+a*d|/2)
    (hs : X*|d| ≤ ε/2^24 * |β+a*d|) :
    |(u+D*v+a*v)/(β+a*d)-1| ≤ ε/16384 := by
  have hβ : |β| ≤ 2*|β+a*d| := by
    have h := abs_sub (β+a*d) (a*d)
    rw [add_sub_cancel_right] at h
    linarith only [ha,h,abs_nonneg (β+a*d)]
  have hu' : |u-β| ≤ δ*(2*|β+a*d|) :=
    (show |u-β| ≤ δ*|β| from hu).trans (mul_le_mul_of_nonneg_left hβ hδ)
  have hv' : |a*(v-d)| ≤ δ*(|β+a*d|/2) := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (show |v-d| ≤ δ*|d| from hv) (abs_nonneg _)).trans ?_
    rw [mul_left_comm,← abs_mul]
    exact mul_le_mul_of_nonneg_left ha hδ
  have hD' : |D*v| ≤ 16*(ε/2^24 * |β+a*d|) := by
    rw [abs_mul]
    exact (mul_le_mul hD (hv.bound h1) (abs_nonneg _)
      ((abs_nonneg _).trans hD)).trans (by linarith only [hs])
  rw [div_sub_one hn,abs_div,div_le_iff₀ (abs_pos.mpr hn),
    show u+D*v+a*v-(β+a*d) = (u-β)+D*v+a*(v-d) by ring]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith only [hu',hv',hD',mul_le_mul_of_nonneg_right he (abs_nonneg (β+a*d)),
    mul_nonneg hε.le (abs_nonneg (β+a*d))]

theorem b_step (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j))
    (hn : p 1+a*p 3 ≠ 0) (ha : |a*p 3| ≤ |p 1+a*p 3|/2)
    (hs : |w| * |p 0| * |p 3| ≤ ε/2^24 * |p 1+a*p 3|) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 3) :
    ∃ t ∈ Icc (0:ℝ) 4, |t-c| ≤ ε/4096 ∧
      g t 1 + a*g t 3 = w*(p 1+a*p 3)*c := by
  let ψ := fun t => (g t 1+a*g t 3)/(w*(p 1+a*p 3))
  let v := fun t => (r t 1+g t 0*r t 3+a*r t 3)/(p 1+a*p 3)
  have hd : ∀ t ∈ Icc (0:ℝ) 4, HasDerivWithinAt ψ (v t) (Icc (0:ℝ) 4) t := by
    intro t ht
    have h := hasDerivWithinAt_pi.mp (hg.2 t ht)
    convert ((h 1).add ((h 3).const_mul a)).div_const (w*(p 1+a*p 3)) using 1
    change (r t 1+g t 0*r t 3+a*r t 3)/(p 1+a*p 3) =
      (w*r t 1+g t 0*(w*r t 3)+a*(w*r t 3))/(w*(p 1+a*p 3))
    field_simp
    ring
  have hδ1 : δ ≤ 1 := by linarith only [he,h1]
  have hD := hg.bound 0 (R:=|w| *(2*|p 0|)) (by positivity)
    (fun t ht => by
      change |w*r t 0| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hr t ht 0).bound hδ1) (abs_nonneg _))
  have h : ∀ t ∈ Icc (0:ℝ) 4, |v t-1| ≤ ε/16384 := by
    intro t ht
    exact b_speed hε hδ hδ1 he (hr t ht 1) (hr t ht 3)
      ((hD t ht).trans_eq (by ring)) hn ha hs
  obtain ⟨t,ht,hc',he'⟩ := near_crossing hε h1 (by simp [ψ,hg.1]) hd h hc
  exact ⟨t,ht,hc',((div_eq_iff (mul_ne_zero hw hn)).mp he').trans (mul_comm _ _)⟩

#print axioms b_speed
#print axioms b_step
end PaperII.LYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

namespace Swap

theorem b_spacing {σ B H N U V D Q ρ δ u d : ℝ}
    (hσ : |σ| = 1) (hH : 1 ≤ H) (hN : 1 ≤ N) (hB : 1 ≤ N*|B|)
    (hδ : 0 < δ) (h1 : δ ≤ 1) (hQ : 0 < Q)
    (hu : H*|u| ≤ U) (hv : H*|d| ≤ V) (hρ : U*V ≤ H*ρ)
    (hshort : 8*N*(1+D^2+N*ρ) ≤ δ*Q) :
    ∃ s, 0 < s ∧ s*4 ≤ H/2 ∧ 8*|σ*s| *D^2 ≤ δ*H ∧
      |σ*s| *|u| *|d| ≤ δ*|B| ∧ σ*s*B = σ*GridSign B*(H/Q) := by
  have hp : 0 < |B| := pos_of_mul_pos_right
    (zero_lt_one.trans_le hB) (zero_le_one.trans hN)
  have hH' : 0 < H := by linarith
  have hprod : H*|u| *|d| ≤ ρ := by
    apply le_of_mul_le_mul_left _ hH'
    have hU : 0 ≤ U := (by positivity : 0 ≤ H*|u|).trans hu
    nlinarith only [(mul_le_mul hu hv (by positivity) hU).trans hρ]
  have hr : 0 ≤ ρ := (by positivity : 0 ≤ H*|u| *|d|).trans hprod
  have hN' : 0 ≤ N := by linarith
  let s := H/Q/|B|
  have hs : 0 < s := by unfold s;positivity
  have hl : s*Q ≤ H*N := by
    rw [show s*Q = H/|B| by unfold s;field_simp;ring,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hB hH'.le]
  have hw : |σ*s| = s := by rw [abs_mul,hσ,one_mul,abs_of_pos hs]
  refine ⟨s,hs,?_,?_,?_,?_⟩
  · have ht : 8*N ≤ Q := by
      nlinarith only [hshort,mul_le_mul_of_nonneg_right h1 hQ.le,
        mul_nonneg hN' (sq_nonneg D),mul_nonneg (sq_nonneg N) hr]
    apply le_of_mul_le_mul_right _ (show 0 < N by linarith)
    linarith only [hl,mul_le_mul_of_nonneg_left ht hs.le]
  · rw [hw]
    have ht : 8*N*D^2 ≤ δ*Q := by
      nlinarith only [hshort,hN',mul_nonneg (sq_nonneg N) hr]
    apply le_of_mul_le_mul_right _ hQ
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg D),
      mul_le_mul_of_nonneg_left ht hH'.le]
  · rw [hw]
    have ht : N*ρ*N ≤ δ*Q := by
      nlinarith only [hshort,hN',mul_nonneg (sq_nonneg N) hr,
        mul_nonneg hN' (sq_nonneg D)]
    have hl' : s*Q*|u| *|d| ≤ N*ρ := by
      linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg (abs_nonneg u) (abs_nonneg d)),
        mul_le_mul_of_nonneg_left hprod hN']
    apply le_of_mul_le_mul_right _ (show 0 < Q*N by positivity)
    linarith only [mul_le_mul_of_nonneg_right hl' hN',ht,
      mul_le_mul_of_nonneg_left hB (show 0 ≤ δ*Q by positivity)]
  · have he : GridSign B * |B| = B := by
      unfold GridSign
      split
      · next h => rw [one_mul,abs_of_nonneg h]
      next h => rw [abs_of_neg (lt_of_not_ge h)];ring
    calc
      _ = σ*s*(GridSign B * |B|) := by rw [he]
      _ = _ := by unfold s;field_simp;ring

#print axioms b_spacing
end Swap
end PaperII.LYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.LVChart (diagonalState RightMove)
open PaperII.LRChart (Model AxisBounds)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart

variable {w ε δ a : ℝ} {g r : ℝ → Gp} {p : Gp}

theorem choose_b_times (hw : w ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24)
    (hg : Flow g (fun t => centralRate w (r t 0) (r t 1) (r t 3) (r t 5)))
    (hr : ∀ t ∈ Icc (0:ℝ) 4, ∀ j, Rel δ (r t j) (p j))
    (hn : p 1+a*p 3 ≠ 0) (ha : |a*p 3| ≤ |p 1+a*p 3|/2)
    (hs : |w| * |p 0| * |p 3| ≤ ε/2^24 * |p 1+a*p 3|) :
    ∃ T : ℕ → ℝ, TimeGrid ε T ∧ ∀ j : ℕ, j ≤ 3 →
      g (T j) 1 + a*g (T j) 3 = w*(p 1+a*p 3)*j := by
  have pick (j : ℕ) : ∃ t : ℝ, (j = 0 → t = 0) ∧ (j ≤ 3 → t ∈ Icc (0:ℝ) 4 ∧
      |t-j| ≤ ε/4096 ∧ g t 1 + a*g t 3 = w*(p 1+a*p 3)*j) := by
    by_cases hz : j = 0
    · subst j
      refine ⟨0,fun _ => rfl,fun _ => ?_⟩
      simp [hg.1]
      positivity
    by_cases hj : j ≤ 3
    · have h : (j:ℝ) ∈ Icc (0:ℝ) 3 := ⟨Nat.cast_nonneg _,by exact_mod_cast hj⟩
      obtain ⟨t,ht,hn',hq⟩ := b_step hw hε h1 hδ he hg hr hn ha hs h
      exact ⟨t,fun h' => (hz h').elim,fun _ => ⟨ht,hn',hq⟩⟩
    · exact ⟨0,fun _ => rfl,fun h => (hj h).elim⟩
  choose T h0 h using pick
  exact ⟨T,⟨h0 0 rfl,fun j hj => ⟨(h j hj).1,(h j hj).2.1⟩⟩,fun j hj => (h j hj).2.2⟩

theorem b_offset (x : ℝ → Gp) (τ : ℝ → ℝ) (t : ℝ) :
    x t 1 = x 0 1 + (based x τ t 1+(x 0 0+τ 0)*based x τ t 3) := by
  have h := congrArg (fun y : Gp => y 1) (recover x τ t).symm
  rw [move_eq] at h
  exact h.trans (by simp [originalUpperAffineComp,shearFrame];ring)

#print axioms b_offset
#print axioms choose_b_times
end PaperII.LYChart
end

noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel)
open PaperII.LVChart (signed_rate_bound)
open PaperII.LRChart (Model)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart.Swap

variable {K M D L R U V W s σ ε δ : ℝ} {r N m e : ℕ} {b : Five 11}
    {C : Five 11 → ℝ} {F : Family b K M r N D} {l : F.Labels}
    {x : Base 11} {z : Gp} {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 11}

theorem OnJetSlot.b_levels (hs : OnJetSlot F l x z e m σ f ψ) (hb : b.1.index = 4)
    (hr : 1 ≤ r) (hs₀ : 0 < s) (h4 : s*4 ≤ ((2:ℝ)^e)/2)
    (hw : σ*s ≠ 0) (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24) (hsmall : 8*|σ*s| *D^2 ≤ δ*(2:ℝ)^e) :
    let G := F.A l.1
    let j := l.2.1.1
    let i := l.2.1.2.1
    let p := gaugeRate G j i x (ψ 0)
    let A := f 0 0 + slotRate G j i x (ψ 0) 2
    let B := p 1+A*p 3
    B ≠ 0 → |A*p 3| ≤ |B|/2 → |σ*s| * |p 0| * |p 3| ≤ ε/2^24 * |B| →
      ∃ T : ℕ → ℝ, TimeGrid ε T ∧ ∀ k : ℕ, k ≤ 3 →
        f (s*T k) 1 = f 0 1+σ*s*B*k := by
  intro G j i p A B hn ha hshort
  obtain ⟨t,_,u,v,w,_,_,hj,_,_,hv⟩ := hs.velocity hs₀ h4
  let X := fun y => f (s*y)
  let τ := fun y => slotRate G j i x (ψ (s*y)) 2
  let g := yPath G j i x f ψ s
  let a := fun y => gaugeRate G j i x (ψ (s*y))
  have hg : Flow g (fun y => centralRate (σ*s) (a y 0) (a y 1) (a y 3) (a y 5)) :=
    ⟨based_zero X τ,y_system hv hb⟩
  obtain ⟨T,hT,hb'⟩ := choose_b_times hw hε h1 hδ he hg
    (hj.toY.freeze hv hr hsmall) hn ha hshort
  refine ⟨T,hT,?_⟩
  intro k hk
  rw [← hb' k hk]
  simpa only [X,τ,mul_zero] using b_offset X τ (T k)

#print axioms OnJetSlot.b_levels
end PaperII.LYChart.Swap
end

noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel)
open PaperII.LVChart (signed_rate_bound)
open PaperII.LRChart (Model)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart.Swap

variable {K M D L R U V W s σ ε δ : ℝ} {r N m e : ℕ} {b : Five 11}
    {C : Five 11 → ℝ} {F : Family b K M r N D} {l : F.Labels}
    {x : Base 11} {z : Gp} {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 11}

private theorem move_size {u : Gp} {τ : ℝ} (hL : 2 ≤ L) (hR : L^5 ≤ R)
    (hu : ‖u‖ ≤ 1/2) (ht : |τ| ≤ L) : ‖move u τ‖ ≤ R := by
  have h : 1+L ≤ R := by
    have h2 : L^2 ≤ L^5 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  have h0 (k : Fin 6) : |u k| ≤ 1 := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm u k).trans (hu.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have hz (k : Fin 6) := (h0 k).trans (show 1 ≤ R by linarith only [h,hL])
  rw [move_eq]
  apply (pi_norm_le_iff_of_nonneg (by linarith only [h,hL] : 0 ≤ R)).mpr
  intro k
  rw [Real.norm_eq_abs]
  fin_cases k
  · exact (abs_add_le _ _).trans ((add_le_add (h0 0) ht).trans h)
  · exact hz 1
  · exact hz 2
  · exact hz 3
  · exact hz 4
  · exact hz 5

theorem OnJetSlot.portion (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hb : b.1.index = 4)
    (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hD : 0 ≤ D) (hc : ComparisonBound 11 r K D C L) (hR : L^5 ≤ R)
    (hs₀ : 0 < s) (hlen : s*4 ≤ ((2:ℝ)^e)/2) (hsmall : 8*|σ*s| *D^2 ≤ δ*(2:ℝ)^e) :
    let p := gaugeRate (F.A l.1) l.2.1.1 l.2.1.2.1 x (ψ 0)
    Portion p f s (σ*s) R δ ∧ ∀ i, |p i| ≤ R := by
  refine ⟨?_,(hs.toY.path_input ht hb hr hK hD hc hR).2⟩
  obtain ⟨t,_,u,p,q,_,hm,hj,_,_,hv⟩ := hs.velocity hs₀ hlen
  let A := F.A l.1
  let j := l.2.1.1
  let h := l.2.1.2.1
  let a := fun y => slotRate A j h x (ψ (s*y))
  let g := fun y => gaugeRate A j h x (ψ (s*y))
  let X := fun y => f (s*y)
  let τ := fun y => a y 2
  have hV : 2 ≤ L := by linarith only [hc.pivot,hK]
  have hvb : L ≤ R := by
    have h' := pow_le_pow_right₀ (by linarith : 1 ≤ L) (show 1 ≤ 5 by decide)
    rw [pow_one] at h'
    exact h'.trans hR
  have hab (y : ℝ) (hy : y ∈ Icc 0 4) (i : Fin 6) : |a y i| ≤ L :=
    (signed_rate_bound hm.2.2.2.2.1 hK _ (hv.member y hy) i).trans (hc.speed b)
  have h0 : ‖X 0‖ ≤ 1/2 := by simpa only [X,mul_zero] using ht.initial
  have h00 := hab 0 ⟨le_rfl,by norm_num⟩
  refine ⟨yPath A j h x f ψ s,g,τ,move (X 0) (τ 0),based_zero X τ,
    move_size hV hR h0 (h00 2),by simp only [X,mul_zero],?_⟩
  intro y hy
  have hrel := hj.toY.freeze hv hr hsmall y hy
  refine ⟨scaled_body hv hb y hy,rfl,rfl,hrel,
    (hab y hy 2).trans hvb,?_,(recover X τ y).symm⟩
  apply change_bound
  rw [abs_neg]
  exact (hab y hy 2).trans hvb

#print axioms move_size
#print axioms OnJetSlot.portion
end PaperII.LYChart.Swap
end

noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel)
open PaperII.LVChart (signed_rate_bound)
open PaperII.LRChart (Model)
open PaperII.LAChart.Triangular
namespace PaperII.LYChart.Swap

variable {K M D L R U V W s σ ε δ : ℝ} {r N m e : ℕ} {b : Five 11}
    {C : Five 11 → ℝ} {F : Family b K M r N D} {l : F.Labels}
    {x : Base 11} {z : Gp} {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 11}

theorem OnJetSlot.b_samples (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hb : b.1.index = 4)
    (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hD : 0 ≤ D) (hc : ComparisonBound 11 r K D C L) (hR : L^5 ≤ R) (h8 : 8 ≤ R)
    (hU : 1 ≤ U) (hV : 1 ≤ V) (hW : 1 ≤ W)
    (hs₀ : 0 < s) (h4 : s*4 ≤ ((2:ℝ)^e)/2)
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (hδ : 0 ≤ δ) (he : δ ≤ ε/2^24) (hsmall : 8*|σ*s| *D^2 ≤ δ*(2:ℝ)^e) :
    let G := F.A l.1
    let j := l.2.1.1
    let i := l.2.1.2.1
    let p := gaugeRate G j i x (ψ 0)
    let A := f 0 0 + slotRate G j i x (ψ 0) 2
    let B := p 1+A*p 3
    let H := (2:ℝ)^e
    H*|p 0| ≤ U → H*|p 3| ≤ V → H*|p 5| ≤ W →
    B ≠ 0 → |A*p 3| ≤ |B|/2 → |σ*s| * |p 0| * |p 3| ≤ ε/2^24 * |B| →
      ∃ T : ℕ → ℝ, TimeGrid ε T ∧ (∀ k : ℕ, k ≤ 3 →
        f (s*T k) 1 = f 0 1+σ*s*B*k) ∧
        let h := picked .Md f s T
        Window K J h ∧ h 0 = 0 ∧
        ∀ j : Fin 3, Inside H U V W (R^10) (h j.succ) ∧
          |h j.succ 1-σ*s*B*((j.val:ℝ)+1)| ≤ 1/2 := by
  intro G j i p A B H hu hv hw hn ha hshort
  have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,ht.sign,Real.sqrt_one]
  have hω : |σ*s| = s := by rw [abs_mul,hσ,one_mul,abs_of_pos hs₀]
  have hnz : σ*s ≠ 0 := abs_pos.mp (hs₀.trans_eq hω.symm)
  obtain ⟨T,hT,hb'⟩ := hs.b_levels hb hr hs₀ h4 hnz hε h1 hδ he hsmall hn ha hshort
  obtain ⟨hp,hR'⟩ := hs.portion ht hb hr hK hD hc hR hs₀ h4 hsmall
  have hH : 1 ≤ H := one_le_pow₀ (by norm_num)
  have hlen : |σ*s| ≤ H := by
    change s*4 ≤ H/2 at h4
    linarith only [hs₀,h4,hω]
  obtain ⟨g,r,l',_,_,hg⟩ := hp.anchored h8 hH hU hV hW (by linarith only [he,h1])
    hlen hu (hR' 1) hv hw
  refine ⟨T,hT,hb',picked_window .Md ht hs₀ h4 hT,rfl,?_⟩
  intro k
  have hk : k.val+1 ≤ 3 := by omega
  refine ⟨(hg _ (hT.2 _ hk).1).2.1,?_⟩
  change |f (s*T (k.val+1)) 1-σ*s*B*((k.val:ℝ)+1)| ≤ 1/2
  rw [hb' _ hk,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (f 0) 1).trans ht.initial

#print axioms OnJetSlot.b_samples
end PaperII.LYChart.Swap
end

/-! The two signs used in the grouped sum. The formula covers both
choices at the cutoff. -/
noncomputable section
open scoped Classical
namespace PaperII.LYChart.Swap

def commonLevels (B H N : ℝ) (s : Bool × Bool) : ℝ :=
  (if s.1 then 1 else -1)*((if s.2 then thetaR B else thetaQ B)*H/N)

theorem level_tag (H N Q : ℝ) {B u a θ σ : ℝ}
    (ha : Branch B u a θ) (hs : σ*σ = 1) :
    ∃ signs, commonLevels B H N signs = σ*GridSign Q*(θ*H/N) := by
  have hq : GridSign Q*GridSign Q = 1 := by unfold GridSign;split <;> norm_num
  have h := sign_eq (x:=σ*GridSign Q) (by rw [mul_mul_mul_comm,hs,hq,one_mul])
  refine ⟨(decide (0 ≤ σ*GridSign Q),decide (a=0)),?_⟩
  rcases ha with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;>
    simp [commonLevels,show (if 0 ≤ σ*GridSign Q then (1:ℝ) else -1) = σ*GridSign Q from h]

#print axioms level_tag

end PaperII.LYChart.Swap
end


/-! The original b lattice can be fixed per H and branch. Its spacing
depends only on conditioning, H, and the side of the threshold, even
when the slope and the time step vary within the family. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.LYChart.Swap

variable {B C H N Q σ θ u d R V ε : ℝ}

theorem mesh (hN : 1 ≤ N) (hQ : 1 ≤ N*|Q|) (hq : N*|Q| ≤ C)
    (hH : 0 < H) (ht : 0 < θ) (hs : |σ| = 1) :
    ∃ s : ℝ, 0 < s ∧ s ≤ θ*H ∧ θ*H ≤ C*s ∧ |σ*s| = s ∧
      σ*s*Q = σ*GridSign Q*(θ*H/N) := by
  have hn : 0 < N := by linarith
  have hp : 0 < |Q| := pos_of_mul_pos_right (zero_lt_one.trans_le hQ) hn.le
  let s := θ*H/(N*|Q|)
  have hs0 : 0 < s := by unfold s;positivity
  have he : s*(N*|Q|) = θ*H := div_mul_cancel₀ _ (by positivity)
  have hl := mul_le_mul_of_nonneg_left hQ hs0.le
  have hu := mul_le_mul_of_nonneg_left hq hs0.le
  rw [he,mul_one] at hl
  rw [he,mul_comm s] at hu
  refine ⟨s,hs0,hl,hu,by rw [abs_mul,hs,abs_of_pos hs0,one_mul],?_⟩
  have heq : GridSign Q*|Q| = Q := by
    unfold GridSign
    split
    · next h => rw [one_mul,abs_of_nonneg h]
    next h => rw [abs_of_neg (lt_of_not_ge h)];ring
  calc
    _ = σ*s*(GridSign Q*|Q|) := by rw [heq]
    _ = _ := by unfold s;field_simp;ring

theorem mesh_small (hB : 256 ≤ B) (hε : 8388608*(1/B^4) ≤ ε) :
    1/B^7 ≤ ε/2^24 := by
  have hp : 0 < B := by linarith
  have hh : 2 ≤ B^3 := (by linarith : 2 ≤ B).trans (le_self_pow₀ (by linarith) (by norm_num))
  have h1 := (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1/B^7)).trans_eq
    (show B^3*(1/B^7) = 1/B^4 by field_simp;ring)
  linarith only [h1,hε]

theorem mesh_shear (hB : 256 ≤ B) (hH : 0 < H)
    (hQ : 1 ≤ B*|Q|) (ht : 0 < θ) (ht' : θ ≤ thetaQ B)
    (hu : H*|u| ≤ R) (hd : H*|d| ≤ V) (hr : R*V/H ≤ B)
    {w : ℝ} (hw : |w| ≤ θ*H) :
    |w| * |u| * |d| ≤ 1/B^7*|Q| := by
  have hp : 0 < B := by linarith
  have hR := (by positivity : 0 ≤ H*|u|).trans hu
  have hd' : H*|u| * |d| ≤ B := by
    have hv := (mul_le_mul hu hd (by positivity) hR).trans ((div_le_iff₀ hH).mp hr)
    apply le_of_mul_le_mul_left _ hH
    linarith only [hv]
  calc
    _ ≤ θ*H*|u| * |d| := by gcongr
    _ = θ*(H*|u| * |d|) := by ring
    _ ≤ thetaQ B*B := mul_le_mul ht' hd' (by positivity) (ht.le.trans ht')
    _ ≤ thetaQ B*B*(B*|Q|) := le_mul_of_one_le_right (by unfold thetaQ;positivity) hQ
    _ = _ := by unfold thetaQ; field_simp;ring

#print axioms mesh
#print axioms mesh_small
#print axioms mesh_shear
end PaperII.LYChart.Swap
end

/-! II1592–1633. Transport the minor for the yPath frames to the original
picked tuple, with one common bounded anchor and bounded right moves. -/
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

open PaperII.LVChart (RightMove common_left_minor moved_gram signed_rate_bound)

theorem move_norm {a : Gp} {c τ : ℝ} (h0 : ‖a‖ ≤ 1/2) (ht : |τ| ≤ c) :
    ‖move a τ‖ ≤ 1+c := by
  have hc := (abs_nonneg _).trans ht
  have hu (i : Fin 6) : |a i| ≤ 1 :=
    (norm_le_pi_norm a i).trans (h0.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  have hv (i : Fin 6) := (hu i).trans (le_add_of_nonneg_right hc : (1:ℝ) ≤ 1+c)
  rw [move_eq]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact (abs_add_le _ _).trans (add_le_add (hu 0) ht)
  · exact hv 1
  · exact hv 2
  · exact hv 3
  · exact hv 4
  · exact hv 5

theorem y_moves {c D : ℝ} {T : ℕ → ℝ} (hT : TimeGrid ε T)
    (h0 : ‖f 0‖ ≤ 1/2) (hD : 1+c ≤ D)
    (hτ : ∀ y ∈ Icc (0:ℝ) 4, |slotRate A j h x (ψ (δ*y)) 2| ≤ c) :
    ∃ l : Gp, ∀ i, RightMove D (picked .Md f δ T i)
      (originalUpperAffineComp l (yPath A j h x f ψ δ (T i.val))) := by
  let a := fun s => f (δ*s)
  let τ := fun s => slotRate A j h x (ψ (δ*s)) 2
  have hh : ‖a 0‖ ≤ 1/2 := by simpa only [a,mul_zero] using h0
  have hl := move_norm hh (hτ _ ⟨le_rfl,by norm_num⟩)
  refine ⟨move (a 0) (τ 0),picked_moves .Md hT (based_zero a τ) hD hl ?_⟩
  intro s hs
  refine ⟨shearFrame (-τ s),change_bound ?_,(recover a τ s).symm⟩
  rw [abs_neg]
  exact (hτ s hs).trans (le_add_of_nonneg_left zero_le_one)

theorem y_alternative (a : ℕ) :
    ∃ n : ℕ, ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ {K M : ℝ} {b : Five 11} {q : Fin 5 → ℝ}
      {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
      {x : Base 11} {δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ},
    ∀ (c Δ : ℝ) (T : ℕ → ℝ), TimeGrid ε T → ‖f 0‖ ≤ 1/2 → 1+c ≤ P^a →
    (∀ y ∈ Icc (0:ℝ) 4, |slotRate A j h x (ψ (δ*y)) 2| ≤ c) →
    Minor 11 Δ (r:=3) (fun i => yPath A j h x f ψ δ (T i.val)) →
    Alternative 11 P Δ β (picked .Md f δ T) := by
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨n,?_⟩
  intro P β hP hβ K M b q A j h x δ ε f ψ c Δ T hT h0 hc hτ hm
  obtain ⟨l,hl⟩ := y_moves hT h0 hc hτ
  exact Or.inr ⟨_,common_left_minor l hm,hn P β hP hβ _ _ hl⟩

#print axioms move_norm
#print axioms y_moves
#print axioms y_alternative
end PaperII.LYChart.Swap
end

/-! II1592–1633. The grid, original boxes and all twelve conjugated
entries now use one selected slot, step and tuple. -/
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

variable {B C : ℝ} {N m : ℕ} {F : Family b K M r N U} {l : F.Labels}
    {J : CoefficientSpace 11}

open PaperI.SamplingScaling
variable {D : Five 11 → ℝ} {L M₀ n : ℝ}

theorem OnJetSlot.mesh_comparison (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (k : Conditioning b K U C B)
    (hk : ComparisonBound 11 r K U D L) (hM₀ : L^5 ≤ M₀) (h8 : 8 ≤ M₀)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hsmall : 8388608*(1/B^4) ≤ ε)
    (hn : 1 ≤ n) (hnB : n ≤ B) :
    let A := F.A l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    let H := (2:ℝ)^e
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    let c := f 0 0+slotRate A j h x (ψ 0) 2
    let Q := G 1 + c*G 3
    1+U ≤ C*|G 1| → 1 ≤ n*|Q| → n*|Q| ≤ C → |c*G 3| ≤ |Q|/2 →
    ∃ t y p, GlobalChart.Sampled F l.1 x z j h t e m (f 0) y p ∧
      let I := Icc (min y p) (max y p)
      let R := max 1 (gaugeSpan A j h x e I 0)
      let V := max 1 (gaugeSpan A j h x e I 3)
      let W := gaugeSpan A j h x e I 5
      let u := exactSize A j h x e I
      AllJets A j h x r U e I ∧ ψ 0 ∈ I ∧
      (∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) ∧
      (R*V/H ≤ B → B^9 ≤ V*W/H →
      ∃ a θ m, Branch B (u*W) a θ ∧ Kind m a ∧
        ∃ d T X Y Z, 0 < d ∧ d ≤ θ*H ∧ θ*H ≤ C*d ∧
          Axes B θ W u (σ*d) (G 1) (G 5) v a X Y Z ∧
          Signed A j h x ψ d B H W u a X Y Z ∧
          (∀ y ∈ Icc (0:ℝ) 4, |slotRate A j h x (ψ (d*y)) 2| ≤ C) ∧
          TimeGrid ε T ∧ (∀ i : ℕ, i ≤ 3 → f (d*T i) 1 = f 0 1+σ*GridSign Q*(θ*H/n)*i) ∧
          let g := swPath A j h x f ψ d
          let h := picked .Md f d T
          FullClose m ε
            (fun i => conjugateLinear (invScale X Y Z) (linearSamples m g T i))
            (fun i => conjugateShift (invScale X Y Z) (shiftSamples m g T i)) ∧
          Window K J h ∧ h 0 = 0 ∧
          ∀ j : Fin 3, Inside H R V (max 1 W) (M₀^10) (h j.succ) ∧
            |h j.succ 1-σ*GridSign Q*(θ*H/n)*((j.val:ℝ)+1)| ≤ 1/2) := by
  intro A j h H G v c Q hb hQ hQ' hcorr
  have hori := hs
  obtain ⟨t,_,_,u,y,p,_,_,_,hm,hj,_,h0,_,_,hψ⟩ := hs
  refine ⟨t,y,p,h0.symm ▸ hm,?_⟩
  intro I R V W ν
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) k.enough
  have hH : 0 < H := by unfold H; positivity
  have hC : 0 < C := zero_lt_one.trans_le k.size
  have h0' := (hψ 0 ⟨le_rfl,by positivity⟩).1
  have hβ (s : ℝ) (hs : s ∈ I) : 1 ≤ C*|gaugeRate A j h x s 1| := by
    have hy : |G 1| ≤ U*|gaugeRate A j h x s 1| :=
      hj.toY.gauge_bound _ h0' _ hs 1 (.inr (.inl rfl))
    have hh := hb.trans (mul_le_mul_of_nonneg_left hy hC.le)
    by_contra! ho
    linarith only [hh,mul_le_mul_of_nonneg_left ho.le k.width]
  refine ⟨hj,h0',hβ,?_⟩
  intro hR hσ
  obtain ⟨a,θ,ha⟩ := branch_exists B (ν*W)
  have hθ := (ha.step k.enough).1
  obtain ⟨m',hkind⟩ := kind_of_branch ha
  have hsign : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,ht.sign,Real.sqrt_one]
  obtain ⟨d,hd0,hd,hd',hω,heq⟩ := mesh hn hQ hQ' hH hθ hsign
  have h4 := step_short ha k.enough hH hd
  have slot := rescale_signed F l.1 x j h t z u e m y p σ d f ψ hd0 h4 hm hψ
  have hs' := hω.le.trans hd
  have hs'' := hd'.trans (mul_le_mul_of_nonneg_left hω.ge hC.le)
  obtain ⟨X,Y,Z,axes,hv'⟩ := hj.full_comparison hm.2.2.2.2.1 slot hc hr k hβ hR hσ ha hs' hs''
  have hu : H*|G 0| ≤ R := (hj.toY.gauge_span k.lower _ h0' 0 (.inl rfl)).lo.trans
    (le_max_right _ _)
  have hv : H*|G 3| ≤ V := (hj.toY.gauge_span k.lower _ h0' 3 (.inr (.inr (.inl rfl)))).lo.trans
    (le_max_right _ _)
  have hw : H*|G 5| ≤ max 1 W := (hj.toY.gauge_span k.lower _ h0' 5
    (.inr (.inr (.inr rfl)))).lo.trans (le_max_right _ _)
  have hQ0 := abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le hQ) (by linarith))
  have ht' := (ha.step k.enough).2
  have hcost := freeze_cost k.enough k.step ht' hs'
  have hsm := mesh_small k.enough hsmall
  have hshort := mesh_shear k.enough hH (hQ.trans (mul_le_mul_of_nonneg_right hnB (abs_nonneg _)))
    hθ ht' hu hv hR hs'
  obtain ⟨T,hT,htime,hwindow,hzero,hbox⟩ := hori.b_samples ht hc hr k.speed k.width hk hM₀ h8
    (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hd0 h4 hε h1
    (by positivity) hsm hcost hu hv hw hQ0 hcorr (hshort.trans (mul_le_mul_of_nonneg_right hsm
      (abs_nonneg _)))
  rw [heq] at htime hbox
  have hc' : 1+5*(Wbound 11 b.1 K)^2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans k.anchor
  have htau (s : ℝ) (hs : s ∈ Icc 0 4) : |slotRate A j h x (ψ (d*s)) 2| ≤ C :=
    (PaperII.LVChart.signed_rate_bound hm.2.2.2.2.1 k.speed _ (slot.member _ hs) 2).trans hc'
  exact ⟨a,θ,m',ha,hkind,d,T,X,Y,Z,hd0,hd,hd',axes,
    hj.signed hm.2.2.2.2.1 slot k hβ hσ ha hs' hs'' axes,htau,hT,htime,grid_close hkind hv' hT hsmall,
    hwindow,hzero,hbox⟩

#print axioms OnJetSlot.mesh_comparison
end PaperII.LYChart.Swap
end

/-! One tuple with common H, K, N, conditioning and tolerance.
The correction, clock, axes and grid may depend on the coefficient. -/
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

open PaperI.SamplingScaling

def MeshData (J : CoefficientSpace 11) (H K N C B ε : ℝ) : Prop :=
  ∃ (b : Five 11) (M : ℝ) (q : Fin 5 → ℝ) (A : Sheet b K M q)
    (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 11) (ψ : ℝ → ℝ)
    (σ : ℝ) (f : ℝ → Gp) (I : Set ℝ) (e : ℕ),
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    let Q := G 1+(f 0 0+slotRate A j h x (ψ 0) 2)*G 3
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    let W := gaugeSpan A j h x e I 5
    let u := exactSize A j h x e I
    H = (2:ℝ)^e ∧ YTrace K H J σ f ∧
    1 ≤ R ∧ R ≤ B*H ∧ 1 ≤ V ∧ V ≤ B*H ∧ 1 ≤ W ∧ W ≤ B*H ∧
    R*V/H ≤ B ∧ B^9 ≤ V*W/H ∧ 0 ≤ u ∧ u ≤ B^4 ∧
    ∃ a θ m, Branch B (u*W) a θ ∧ Kind m a ∧
        ∃ d T X Y Z, 0 < d ∧ d ≤ θ*H ∧ θ*H ≤ C*d ∧
          Axes B θ W u (σ*d) (G 1) (G 5) v a X Y Z ∧
          Signed A j h x ψ d B H W u a X Y Z ∧
          (∀ y ∈ Icc (0:ℝ) 4, |slotRate A j h x (ψ (d*y)) 2| ≤ C) ∧
          TimeGrid ε T ∧ (∀ i : ℕ, i ≤ 3 → f (d*T i) 1 = f 0 1+σ*GridSign Q*(θ*H/N)*i) ∧
          let g := swPath A j h x f ψ d
          let h := picked .Md f d T
          FullClose m ε
            (fun i => conjugateLinear (invScale X Y Z) (linearSamples m g T i))
            (fun i => conjugateShift (invScale X Y Z) (shiftSamples m g T i)) ∧
          Window K J h ∧ h 0 = 0 ∧
          ∀ j : Fin 3, Inside H R V W (N^10) (h j.succ) ∧
            |h j.succ 1-σ*GridSign Q*(θ*H/N)*((j.val:ℝ)+1)| ≤ 1/2

end PaperII.LYChart.Swap
end


/-! Pass from the doubled reference widths in the ordinary remainder
to the prepared suprema in the coordinate-interchange comparison. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.LYChart.Swap

open Actual (width)
open PaperII.DChart (Span)

variable {N B C H L s p R V W u : ℝ}

theorem span_width (hN : 8 ≤ N) (hB : N^100 ≤ B) (hH : 1 ≤ H)
    (hp : |p| ≤ N) (hs : Span N H p s) :
    let U := max 1 s
    width H p ≤ 2*U ∧ U ≤ N*width H p ∧ U ≤ B*H := by
  intro U
  have h : 1 ≤ N := by linarith
  have h0 : 0 ≤ H := by linarith
  have hn : 0 ≤ N := by linarith
  have h2 : N^2 ≤ B := (pow_le_pow_right₀ h (by norm_num : 2 ≤ (100:ℕ))).trans hB
  have hb : 1 ≤ B := (one_le_pow₀ h).trans h2
  have hw := le_max_right (1:ℝ) (H*|p|)
  have hw' := le_max_left (1:ℝ) (H*|p|)
  refine ⟨mul_le_mul_of_nonneg_left (max_le_max le_rfl hs.lo) (by norm_num),
    max_le ?_ ?_,max_le (one_le_mul_of_one_le_of_one_le hb hH) ?_⟩
  · exact h.trans (le_mul_of_one_le_right hn (Actual.width_one H p))
  · exact hs.hi.trans (mul_le_mul_of_nonneg_left (by unfold width; linarith only [hw,hw']) hn)
  · calc
      _ ≤ N*(H*N) := hs.hi.trans (by gcongr)
      _ = N^2*H := by ring
      _ ≤ _ := by gcongr

theorem span_tests {a d g : ℝ}
    (hN : 8 ≤ N) (hB : N^100 ≤ B) (hH : 1 ≤ H) (hL : B^12 ≤ L)
    (ha : |a| ≤ N) (hd : |d| ≤ N) (hg : |g| ≤ N)
    (hR : Span N H a R) (hV : Span N H d V) (hW : Span N H g W)
    (hρ : width H a*width H d < N^20*H) (hσ : L*H ≤ width H d*width H g) :
    let U := max 1 R
    let D := max 1 V
    U ≤ B*H ∧ D ≤ B*H ∧ 1 ≤ W ∧ W ≤ B*H ∧
    U*D/H ≤ B ∧ B^9 ≤ D*W/H := by
  intro U D
  obtain ⟨_,hU,hU'⟩ := span_width hN hB hH ha hR
  obtain ⟨hd',hD,hD'⟩ := span_width hN hB hH hd hV
  obtain ⟨hg',_,hg''⟩ := span_width hN hB hH hg hW
  have hn : 1 ≤ N := by linarith
  have h : 0 < H := by linarith
  have hb : 8 ≤ B := hN.trans ((le_self_pow₀ hn (by norm_num)).trans hB)
  have hb1 : 1 ≤ B := by linarith
  have hB1 : 0 < B := by linarith
  have h2 : N^22 ≤ B := (pow_le_pow_right₀ hn (by norm_num : 22 ≤ (100:ℕ))).trans hB
  have hU0 : 0 ≤ U := zero_le_one.trans (le_max_left _ _)
  have hD0 : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hσ' : B^9*H ≤ D*max 1 W := by
    have h3 : 4 ≤ B^3 := (by linarith : 4 ≤ B).trans (le_self_pow₀ hb1 (by norm_num))
    have h4 : 4*B^9 ≤ L := (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ B^9)).trans
      ((show B^3*B^9 = B^12 by ring).le.trans hL)
    have h5 := (mul_le_mul_of_nonneg_right h4 h.le).trans
      (hσ.trans (mul_le_mul hd' hg' (zero_le_one.trans (Actual.width_one _ _))
        (by positivity : 0 ≤ 2*D)))
    change 4*B^9*H ≤ 2*D*(2*max 1 W) at h5
    linarith only [h5]
  have hw : 1 ≤ W := by
    by_contra! ht
    rw [max_eq_left ht.le,mul_one] at hσ'
    have h9 := le_of_mul_le_mul_right (hσ'.trans hD') h
    have h2' : B^2 ≤ B^9 := pow_le_pow_right₀ hb1 (by norm_num)
    nlinarith only [h2',h9,hb]
  rw [max_eq_right hw] at hg'' hσ'
  refine ⟨hU',hD',hw,hg'',(div_le_iff₀ h).mpr ?_,(le_div_iff₀ h).mpr hσ'⟩
  calc
    _ ≤ N*width H a*(N*width H d) := mul_le_mul hU hD hD0 (hU0.trans hU)
    _ = N^2*(width H a*width H d) := by ring
    _ ≤ N^2*(N^20*H) := by gcongr
    _ = N^22*H := by ring
    _ ≤ _ := by gcongr

theorem size_bound (hB : 256 ≤ B) (hH : 0 < H) (hV : 0 < V)
    (hv : V ≤ B*H) (hρ : R*V/H ≤ B) (hu : u ≤ B*(V/H)*(1+R*V/H)) :
    u ≤ B^4 := by
  have h : 0 < B := by linarith
  have h1 := (div_le_iff₀ hH).mpr hv
  have h2 : 1+B ≤ B^2 := by nlinarith
  calc
    _ ≤ B*(V/H)*(1+R*V/H) := hu
    _ ≤ B*B*B^2 := mul_le_mul_of_nonneg_left
      ((add_le_add (le_refl 1) hρ).trans h2) (by positivity : 0 ≤ B*(V/H)) |>.trans
        (by gcongr)
    _ = _ := by ring

#print axioms span_width
#print axioms span_tests
#print axioms size_bound
end PaperII.LYChart.Swap
end

/-! II1592–1633 on one concrete clock. Apply the two product tests
from the ordinary remainder to the very same anchor as the mesh. -/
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

open Actual (width)

theorem calibration {C N Q y b : ℝ} (hN : 8 ≤ N) (hU : U ≤ N)
    (hd : |b| ≤ N) (he : Q = b+y) (hc : |y| ≤ |Q|/2) (hl : 1 ≤ N*|b|)
    (hC : N^10 ≤ C) :
    1+U ≤ C*|b| ∧ N*|Q| ≤ C := by
  have hp : 1 ≤ N := by linarith
  have hn : 0 ≤ N := by linarith
  have hq : |Q| ≤ 2*|b| := by
    have h1 := abs_add_le b y
    rw [← he] at h1
    linarith
  have hs : 2*N^2 ≤ C := by
    have h3 := (pow_le_pow_right₀ hp (by norm_num : 3 ≤ (10:ℕ))).trans hC
    linarith only [mul_le_mul_of_nonneg_right hN (sq_nonneg N),sq_nonneg N,h3]
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hs (abs_nonneg b)
    linarith only [h1,mul_le_mul_of_nonneg_left hl hn,hN,hU]
  · linarith only [mul_le_mul_of_nonneg_left hq hn,mul_le_mul_of_nonneg_left hd hn,hs]

theorem AllJets.control_size {B C : ℝ} (hj : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (hr : 1 ≤ r)
    (k : Conditioning b K U C B) (y : ℝ) (hy : y ∈ I)
    (hb : ∀ s ∈ I, 1 ≤ C*|gaugeRate A j h x s 1|) :
    let H := (2:ℝ)^e
    let R := max 1 (gaugeSpan A j h x e I 0)
    let V := max 1 (gaugeSpan A j h x e I 3)
    let u := exactSize A j h x e I
    V ≤ B*H → R*V/H ≤ B → 0 ≤ u ∧ u ≤ B^4 := by
  intro H R V u hv hρ
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hH : 0 < H := by unfold H; positivity
  have hs : 1+5*(Wbound 11 b.1 K)^2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans k.anchor
  have hn (s : ℝ) (h' : s ∈ I) : gaugeRate A j h x s 1 ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le (hb _ h')) (zero_le_one.trans k.size))
  obtain ⟨hl,_⟩ := hj.exact_span k.width k.fourth hn _ hy
  have huv := hj.displacement hest hr k.size k.width k.lower ⟨_,hy⟩ k.speed hs hb
  refine ⟨le_trans (by positivity) hl,size_bound k.enough hH hV hv hρ ?_⟩
  exact huv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    k.coefficient (by positivity)) (by positivity))

variable {B C : ℝ} {N m : ℕ} {F : Family b K M r N U} {l : F.Labels}
    {J : CoefficientSpace 11}
variable {D : Five 11 → ℝ} {L n Lswap : ℝ}

theorem OnJetSlot.mesh_data (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (k : Conditioning b K U C B) (hk : ComparisonBound 11 r K U D L)
    (hL : L^5 ≤ n) (hU : U ≤ n)
    (hε : 0 < ε) (h1 : ε ≤ 1) (hsmall : 8388608*(1/B^4) ≤ ε)
    (hn : 8 ≤ n) (hnC : n^10 ≤ C) (hnB : n^100 ≤ B) (hswap : B^12 ≤ Lswap) :
    let A := F.A l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    let H := (2:ℝ)^e
    let G := gaugeRate A j h x (ψ 0)
    let c := f 0 0+slotRate A j h x (ψ 0) 2
    let Q := G 1 + c*G 3
    (∀ i, |G i| ≤ n) → 1 ≤ n*|G 1| → 1 ≤ n*|Q| → |c*G 3| ≤ |Q|/2 →
    width H (G 0)*width H (G 3) < n^20*H →
    Lswap*H ≤ width H (G 3)*width H (G 5) →
    MeshData J H K n C B ε := by
  intro A j h H G c Q hG hsig hQ hcorr hρ hσ
  obtain ⟨hb,hq⟩ := calibration hn hU (hG 1) (show Q = G 1+c*G 3 from rfl) hcorr hsig hnC
  have hn1 : 1 ≤ n := by linarith
  have hn' : n ≤ B := (le_self_pow₀ hn1 (by norm_num)).trans hnB
  obtain ⟨t,y,p,hm,hj,h0,hβ,hmesh⟩ := hs.mesh_comparison ht hc hr k hk hL hn
    hε h1 hsmall hn1 hn' hb hQ hq hcorr
  have hH : 1 ≤ H := one_le_pow₀ (by norm_num)
  obtain ⟨hR,hV,hW,hW',hρ',hσ'⟩ := span_tests hn hnB hH hswap (hG 0) (hG 3) (hG 5)
    (hj.toY.gauge_span hU _ h0 0 (.inl rfl))
    (hj.toY.gauge_span hU _ h0 3 (.inr (.inr (.inl rfl))))
    (hj.toY.gauge_span hU _ h0 5 (.inr (.inr (.inr rfl)))) hρ hσ
  obtain ⟨hu,hu'⟩ := hj.control_size hm.2.2.2.2.1 hr k _ h0 hβ hV hρ'
  have hgrid := hmesh hρ' hσ'
  rw [max_eq_right hW] at hgrid
  exact ⟨b,M,_,A,j,h,x,ψ,σ,f,Icc (min y p) (max y p),e,rfl,ht,le_max_left _ _,hR,le_max_left _ _,hV,
    hW,hW',hρ',hσ',hu,hu',hgrid⟩

#print axioms calibration
#print axioms AllJets.control_size
#print axioms OnJetSlot.mesh_data
end PaperII.LYChart.Swap
end

/-! II1592–1633. The universal condition in the ordinary remainder
applies to the actual signed path from the ten-entry preparation. -/
noncomputable section
open PaperII.LRChart
open PaperI.FittedRateErrorStage
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.LYChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 11} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

open Actual (width Data Remainder)
variable {C B L ε : ℝ}

def Uncovered (H K N L : ℝ) (J : CoefficientSpace 11) :=
  ∀ p σ, Data H K N J p σ → width H (p 0)*width H (p 3) < N^20*H ∧
      L*H ≤ width H (p 3)*width H (p 5)

theorem assigned_mesh (hres : Result T (jointAgenda 11) r m a d v γ τ β P δ F A)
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
    (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e) (hn : v ≤ n)
    (hU : 0 ≤ T.width) (hbnd : 5*T.chartPower ≤ n)
    (hw : Powers (P^T.grid) T.width (P^n) C B L ε) :
    let J := originalUpperCoefficientPullback S.1 z
    Uncovered ((2:ℝ)^e) (P^T.grid) (P^n) L J →
    MeshData J ((2:ℝ)^e) (P^T.grid) (P^n) C B ε := by
  intro J hrem
  have hp : 1 ≤ P := by linarith
  have hK : 1 ≤ P^T.grid := one_le_pow₀ hp
  have hb4 : b.1.index = 4 := by rw [hb]; rfl
  have hB : (P^T.chartPower)^5 ≤ P^n := by
    rw [← pow_mul,Nat.mul_comm]
    exact pow_le_pow_right₀ hp hbnd
  have huN : T.width ≤ P^n :=
    (show T.width ≤ P^T.chartPower by linarith only [hres.compare.comparison,
      show 1 ≤ P^T.chartPower from one_le_pow₀ hp]).trans (pow_le_pow_right₀ hp (by omega))
  obtain ⟨σ,f,ψ,ht,hs,hu,hu',_⟩ := actual_y_jet_slot A S z b l e m hK hb4
    (hres.roster b).1 hx he
  obtain ⟨hpath,ha⟩ := hs.toY.path_input ht hb4 hr hK hU hres.compare hB
  have hslot := hs
  obtain ⟨_,_,_,u,_,_,_,_,_,_,_,_,h0,hψ0,_⟩ := hs
  have hs0 := hψ0.trans (congrArg (fun y => originalUpperAffineComp z y l.2.1.1)
    (h0.symm.trans hu'))
  have hz : |f 0 0| ≤ 1/2 := (norm_le_pi_norm (f 0) 0).trans ht.initial
  obtain ⟨hQ,_,hQ'⟩ := primary_slope hz hres hP hnrm hcut hv b hb l
    (input S z) hx e he hH hn hu hs0
  obtain ⟨hsig,_,_,_,h5⟩ := original_significant hres hP hnrm hcut hv b hb l
    (input S z) hx e he hH hr hjet hn hu hs0
  have hK' : 1 ≤ P^T.rank := one_le_pow₀ hp
  have hsmall := margin_small 11 hK'
  obtain ⟨_,h1,_,h2,_⟩ := PaperII.LAChart.terminal_accuracy (margin_pos 11 hK') hsmall
    (by positivity) hcut
  obtain ⟨hρ,hσ⟩ := hrem _ σ ⟨hpath,ht.sign,ha,hsig,h5.trans (by linarith only [hsmall,h1,h2])⟩
  exact hslot.mesh_data ht hb4 hr (hw.cond b) hres.compare hB huN hw.pos hw.unit
    hw.small hw.n8 hw.nc hw.nb hw.bl ha hsig hQ hQ' hρ hσ

#print axioms assigned_mesh

open PaperII.LVChart (representative_pullback)
open PaperII.LFChart (chartPart)
open PaperI.FollowLabel
open scoped Classical
variable {κ ρ : Type}

theorem chart_mesh (hres : Result T (jointAgenda 11) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 11, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 11 (P^T.rank))^4/4096) (hv : d ≤ v)
    (hr : 1 ≤ r) (hU : 0 ≤ T.width) (hn : v ≤ n)
    (hbnd : 5*T.chartPower ≤ n)
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp} {S : Set (CoefficientSpace 11)}
    {sub : CoefficientSpace 11 → κ → Prop} {j : κ} {e : ℕ}
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e)
    (hw : Powers (P^T.grid) T.width (P^n) C B L ε)
    {J : CoefficientSpace 11}
    (hz : J ∈ Remainder (chartPart A q ℓ g S sub j e .Ty) ((2:ℝ)^e)
      (P^T.grid) (P^n) L) :
    MeshData J ((2:ℝ)^e) (P^T.grid) (P^n) C B ε := by
  obtain ⟨hz,_,hrm⟩ := hz
  obtain ⟨Y,⟨_,⟨_,z,hz,hx'⟩,⟨_,t,l⟩,⟨_,hx⟩,he⟩,rfl⟩ := hz
  have hm := ((A.unique _).mp (A.legal _ _ hx').1).unique (A.valid_mode t l _ hx) hx'
  subst t
  have h := assigned_mesh hres hP hnrm hcut hv z hz l (FollowLabel.diagonalState (ℓ (q j)) Y)
    (g j) hx e he hH hr hjet hn hU hbnd hw
  rw [representative_pullback] at h
  exact h hrm

#print axioms chart_mesh
end PaperII.LYChart.Swap
end


noncomputable section
open PaperII.LRChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.LVChart (ScaledSlot)
open PaperII.LFChart (firstRate)
namespace PaperII.LYChart.Swap

open PaperI.SamplingScaling PaperII.LAChart
open scoped Classical

theorem actual_samples (hTable : PaperII.LRChart.CorrectTable) :
    ∃ (k b₀ : ℕ), ∀ b ≥ b₀, ∃ β : ℝ, ∀ {P K C N H : ℝ} {J : CoefficientSpace 11},
    2 ≤ P → 1 ≤ H → 8 ≤ P^b → C+1 ≤ P^b →
    MeshData J H K N C (P^b) (P^k)⁻¹ →
    let B := P^b
    ∃ R V W, (1 ≤ R ∧ R ≤ B*H) ∧ (1 ≤ V ∧ V ≤ B*H) ∧
      (1 ≤ W ∧ W ≤ B*H) ∧ R*V ≤ B*H ∧ B^9 ≤ V*W/H ∧
      ∃ signs, PhysicalSamples P K β (B^440000) H R V W (N^10) J (commonLevels B H N signs) := by
  obtain ⟨k,d₀,_,h⟩ := calibrated_minor hTable
  obtain ⟨b₀,hb₀⟩ := pow_unbounded_of_one_lt d₀ (by norm_num : (1:ℝ) < 2)
  refine ⟨k,b₀,?_⟩
  intro b hb
  obtain ⟨β,hβ⟩ := y_alternative b
  refine ⟨β,?_⟩
  intro P K C N H J hP hH hB hC hm B
  have hd : d₀ ≤ B := hb₀.le.trans ((pow_le_pow_left₀ (by norm_num) hP b₀).trans
    (pow_le_pow_right₀ (by linarith) hb))
  obtain ⟨b',M,q,A,j,i,x,ψ,σ,f,I,e,hy⟩ := hm
  dsimp only at hy
  obtain ⟨_,ht,hR,hR',hV,hV',hW,hW',hu,hw,_,_,a,θ,m,ha,hk,d,T,X,Y,Z,_,_,_,_,hs,hτ,
    hT,_,hclose,hwin,h0,hbox⟩ := hy
  refine ⟨_,_,_,⟨hR,hR'⟩,⟨hV,hV'⟩,⟨hW,hW'⟩,(div_le_iff₀ (by linarith : 0 < H)).mp hu,hw,?_⟩
  let Q := gaugeRate A j i x (ψ 0) 1+(f 0 0+slotRate A j i x (ψ 0) 2)*gaugeRate A j i x (ψ 0) 3
  obtain ⟨s,he⟩ := level_tag H N Q ha ht.sign
  refine ⟨s,?_⟩
  rw [he]
  refine ⟨_,hwin,?_,h0,hbox⟩
  have hx := h P hP (f:=f) hH hW hW' hB hd ha hk hs hT hclose
  exact hβ P β hP le_rfl C _ T hT ht.initial (by rwa [add_comm]) hτ hx

#print axioms actual_samples
end PaperII.LYChart.Swap
end

/-! II1592–1633. Choose the comparison powers after the ordinary
threshold. The last product cutoff can now include all conditioning. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LFChart (chartPart)
open scoped Classical
namespace PaperII.LYChart.Swap
open PaperII.Quartic (budget_ge)
open Actual (Remainder direct_bound)


theorem interchange (hTable : PaperII.LRChart.CorrectTable) (n f e : ℕ) (hn : 3 ≤ n) :
    ∃ l ≥ n*60, ∃ s : ℕ, ∀ {P H d U : ℝ} {r g : ℕ} {D : Five 11 → ℝ}
      {Y : Set (CoefficientSpace 11)}, 2 ≤ P → 1 ≤ H → 0 < d → d ≤ 1 →
      H ≤ P^e/d → 0 ≤ U → ComparisonBound 11 r (P^f) U D (P^g) → 5*g ≤ n →
      (∀ C B ε : ℝ, Powers (P^f) U (P^n) C B (P^l) ε →
        ∀ J ∈ Y, MeshData J H (P^f) (P^n) C B ε) →
      coefficientMeasure 11 Y ≤ ENNReal.ofReal ((Quartic.budget P d)^s * H^(-(1139:ℝ))) := by
  obtain ⟨k,b₀,hk⟩ := actual_samples hTable
  obtain ⟨c,b,hb,h⟩ := power_choice n k b₀ hn
  let l := 12*b + 60*n
  obtain ⟨β,hβ⟩ := hk b hb
  obtain ⟨s,hs⟩ := physical_budget f β b (b*440000) e
  refine ⟨l,by unfold l;omega,s,?_⟩
  intro P H d U r g D Y hP hH hd hd' he hU hc hg hm
  have hp : 1 ≤ P := by linarith
  have hw := h l le_rfl P hP (one_le_pow₀ hp) hU hc hg
  have h10 : (P^n)^10 ≤ (P^b)^100 :=
    ((pow_le_pow_right₀ (one_le_pow₀ hp) (by decide : 10 ≤ 100)).trans hw.nb).trans
      (le_self_pow₀ (one_le_pow₀ hp) (by decide))
  exact hs (commonLevels (P^b) H (P^n)) Y hP (by positivity : 0 ≤ P^f)
    (by rw [Real.rpow_natCast]) hw.b8 le_rfl (by positivity) (pow_mul P b 440000).symm.le
    (by positivity) h10 hd hd' he hH (fun J hJ => hβ hP hH hw.b8 hw.cb (hm _ _ _ hw J hJ))

#print axioms interchange
end PaperII.LYChart.Swap
end

/-! II1592–1633. All assigned central long sections. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperI.ChartSelection PaperI.FittedRateErrorStage
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.Quartic
open PaperII.LFChart (chartPart)
open scoped Classical
namespace PaperII.LYChart.Swap
open PaperII.Quartic (budget_ge)
open Actual (Remainder direct_bound)


theorem central_long (hTable : PaperII.LRChart.CorrectTable) (hQE : PublishedRealSemialgebraicity) (T : Parameters 11)
    (r a b v e₀ : ℕ) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hfix : T.rank = normalRank hQE 11 a ha)
    (hU : 0 ≤ T.width) (hcut : ∀ P : ℝ, 2 ≤ P → (P^b)⁻¹ ≤ (margin 11 (P^T.rank))^4 / 4096)
    (hv : b ≤ v) : OrdinaryLong T r a b v e₀ (fun _ _ _ _ _ => ∅) := by
  obtain ⟨n,hn,hs⟩ := direct_bound hTable T.grid (v+5*T.chartPower+3) e₀
  obtain ⟨l,hl₀,t,ht⟩ := interchange hTable n T.grid e₀ (by omega)
  obtain ⟨s,hs'⟩ := hs l hl₀
  let d := T.longPower + (2*T.chartPower+v)
  refine ⟨max s t+1,d,n,l,?_⟩
  intro κ ρ P δ τ β δ₁ m F A q ℓ g S sub j e hP hres hH hd hd' he Y
  have hp : 1 ≤ P := by linarith
  have hpow (k : ℕ) (hk : k ≤ d) := (pow_le_pow_right₀ hp hk).trans hH
  have hl := hpow T.longPower (by unfold d; omega)
  have hj := hpow (2*T.chartPower+v) (by unfold d; omega)
  have hnrm : ∀ Z : AugmentedState 11, AugmentedTranslationStopped (P^a) Z →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 11 Z 4 →
      AugmentedTranslationStopped (P^T.rank) Z ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 11 Z 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 11 Z 4 := by
    rw [hfix]
    exact (Classical.choose_spec (GlobalCoverage.normal_power hQE 11 a ha)).2 P hP
  have hh : 1 ≤ (2:ℝ)^e := one_le_pow₀ (by norm_num)
  have hY : ∀ J ∈ Y, ∃ p σ, Actual.Data ((2:ℝ)^e) (P^T.grid) (P^n) J p σ := by
    intro J hJ
    obtain ⟨p,σ,hp',hσ,hup,_,_,hsig,_,_,_,h5⟩ :=
      chart_path hres hP hnrm (hcut P hP) hv hr hU (by omega : v ≤ n) (by omega) hl hj hJ
    have hK : 1 ≤ P^T.rank := one_le_pow₀ hp
    have hsmall := margin_small 11 hK
    have ht := LAChart.terminal_accuracy (margin_pos 11 hK) hsmall
      (by positivity) (hcut P hP)
    obtain ⟨_,h1,_,h2,_⟩ := ht
    exact ⟨p,σ,hp',hσ,hup,hsig,by linarith only [h5,hsmall,h1,h2]⟩
  have h₁ := hs' hP hh hd hd' he hY
  have h₂ := ht (Y:=Remainder Y ((2:ℝ)^e) (P^T.grid) (P^n) (P^l))
    hP hh hd hd' he hU hres.compare (by omega) (fun _ _ _ hw J hJ =>
      chart_mesh hres hP hnrm (hcut P hP) hv hr hU (by omega) (by omega) hl hj hw hJ)
  rw [MeasureTheory.measure_empty,add_zero]
  have hQ := budget_ge hP hd hd'
  exact h₁.trans ((add_le_add le_rfl h₂).trans
    (pay_two (hP.trans hQ) le_rfl hh (le_max_left s t) (le_max_right s t)))

#print axioms central_long
end PaperII.LYChart.Swap
end
