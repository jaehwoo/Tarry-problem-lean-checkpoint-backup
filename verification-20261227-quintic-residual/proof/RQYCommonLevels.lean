import RQYAnchored
import RQYCalibrated
import RQYBAssigned
import RQYSComparison

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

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
end PaperII.RYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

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
end PaperII.RYChart
end

noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel)
open PaperII.VChart (diagonalState RightMove)
open PaperII.RChart (Model AxisBounds)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart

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
end PaperII.RYChart
end

noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel)
open PaperII.VChart (signed_rate_bound)
open PaperII.RChart (Model)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart.Swap

variable {K M D L R U V W s σ ε δ : ℝ} {r N m e : ℕ} {b : Five 5}
    {C : Five 5 → ℝ} {F : Family b K M r N D} {l : F.Labels}
    {x : Base 5} {z : Gp} {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 5}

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
end PaperII.RYChart.Swap
end

noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel)
open PaperII.VChart (signed_rate_bound)
open PaperII.RChart (Model)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart.Swap

variable {K M D L R U V W s σ ε δ : ℝ} {r N m e : ℕ} {b : Five 5}
    {C : Five 5 → ℝ} {F : Family b K M r N D} {l : F.Labels}
    {x : Base 5} {z : Gp} {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 5}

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
    (hD : 0 ≤ D) (hc : ComparisonBound 5 r K D C L) (hR : L^5 ≤ R)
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
end PaperII.RYChart.Swap
end

noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel)
open PaperII.VChart (signed_rate_bound)
open PaperII.RChart (Model)
open PaperII.RAChart.Triangular
namespace PaperII.RYChart.Swap

variable {K M D L R U V W s σ ε δ : ℝ} {r N m e : ℕ} {b : Five 5}
    {C : Five 5 → ℝ} {F : Family b K M r N D} {l : F.Labels}
    {x : Base 5} {z : Gp} {f : ℝ → Gp} {ψ : ℝ → ℝ} {J : CoefficientSpace 5}

theorem OnJetSlot.b_samples (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hb : b.1.index = 4)
    (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hD : 0 ≤ D) (hc : ComparisonBound 5 r K D C L) (hR : L^5 ≤ R) (h8 : 8 ≤ R)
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
end PaperII.RYChart.Swap
end

/-! The two signs used in the grouped sum. The formula covers both
choices at the cutoff. -/
noncomputable section
open scoped Classical
namespace PaperII.RYChart.Swap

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

end PaperII.RYChart.Swap
end
