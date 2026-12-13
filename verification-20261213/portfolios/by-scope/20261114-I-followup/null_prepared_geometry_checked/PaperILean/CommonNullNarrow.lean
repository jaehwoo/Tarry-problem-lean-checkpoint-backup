import PaperILean.CommonNullModerate
import PaperILean.CommonNullPaths
import PaperILean.NarrowNullWhole

/-! Widening a small-width cell around its true low-residual seed uses
the original model boxes, including at the closure of the seed. -/

namespace PaperI.CommonNullAssignment

open Set MeasureTheory
open PaperI.BoundedCharacteristic PaperI.CorridorBands PaperI.ShortProjectionCaps
open PaperI.ModerateCorridor

noncomputable section

theorem buffer_outer_of_box {D E : Set Plane} {d : Plane → ℝ} {q : Plane} {M : ℝ}
    (hD : IsOpen D) (hDE : D⊆E) (hbuf : HasACBuffer D d q M) : HasACBuffer E d q M := by
  intro T γ hγ
  obtain ⟨hT,hzero,hac,_,hex⟩ := hγ
  let S : Set ℝ := Icc 0 T ∩ γ ⁻¹' Dᶜ
  have hn : S.Nonempty := ⟨T,⟨⟨hT,le_rfl⟩,fun h => hex (hDE h)⟩⟩
  have hS := (acPath_continuousOn hT hac).preimage_isClosed_of_isClosed isClosed_Icc hD.isClosed_compl
  obtain ⟨t,ht⟩ := (isCompact_Icc.of_isClosed_subset hS inter_subset_left).exists_isLeast hn
  have ht₀ := ht.1.1.1
  have htT := ht.1.1.2
  have hfirst (r : ℝ) (hr : r ∈ Ico 0 t) : γ r∈D := by
    by_contra h
    exact (not_le_of_gt hr.2) (ht.2 (show r∈S from ⟨⟨hr.1,hr.2.le.trans htT⟩,h⟩))
  have hAC : ACPath γ t := by
    obtain ⟨g,hg,hg₀,hh⟩ := hac
    have hs := Icc_subset_Icc_right (a:=0) htT
    refine ⟨g,hg.mono_set ?_,hg₀,fun x hx y hy hxy => hh x (hs hx) y (hs hy) hxy⟩
    simpa only [uIcc_of_le ht₀,uIcc_of_le hT] using hs
  exact (hbuf t γ ⟨ht₀,hzero,hAC,hfirst,ht.1.2⟩).trans
    (lintegral_mono_set (Ioc_subset_Ioc_right htT))

theorem buffer_mono_size {E : Set Plane} {d : Plane → ℝ} {q : Plane} {N M : ℝ}
    (h : N ≤ M) (hb : HasACBuffer E d q M) : HasACBuffer E d q N :=
  fun T γ hγ => (ENNReal.ofReal_le_ofReal h).trans (hb T γ hγ)

def narrowLeft (Γ : ℝ → ℝ) (w : ℝ) (z : ℝ) : ℝ := Γ z-w

def narrowRight (Γ : ℝ → ℝ) (w : ℝ) (z : ℝ) : ℝ := Γ z+w

theorem midpoint_of_narrow_sides (Γ : ℝ → ℝ) (w : ℝ) : corridorMid (narrowLeft Γ w) (narrowRight Γ w) = Γ := by
  funext z
  simp only [corridorMid,narrowLeft,narrowRight]
  ring

theorem width_of_narrow_sides (Γ : ℝ → ℝ) (w z : ℝ) : corridorWidth (narrowLeft Γ w) (narrowRight Γ w) z = w := by
  simp only [corridorWidth,narrowLeft,narrowRight]
  ring

/-- The closure of the fixed-width corridor inherits full outer containment
and the actual rates. Each point is compared in the model box of the seed
point at the same height, and uses less than one additional unit of buffer. -/
theorem narrow_expanded_core {P δ M w a b : ℝ} {C Cf : ℕ} {A E : Set Plane}
    {Γ : ℝ → ℝ} {d v : Plane → ℝ} {frame : Plane → Fin 6 → ℝ}
    (hab : a < b) (hw : 0<w) (hM : w+2≤M)
    (hΓ : ContinuousOn Γ (Icc a b)) (hseed : ∀ z∈Icc a b, (Γ z,z)∈A)
    (box : ∀ p∈A, CertifiedBox P δ M C Cf E d v frame p) :
    ∀ q∈closure (graphCorridor a b (narrowLeft Γ w) (narrowRight Γ w)),
      q∈E ∧ HasACBuffer E d q 1 ∧ ContDiffAt ℝ 1 d q ∧
      |uRate d q|≤P^C*δ ∧ |vRate d q|≤P^C := by
  have hL : ContinuousOn (narrowLeft Γ w) (Icc a b) := hΓ.sub continuousOn_const
  have hR : ContinuousOn (narrowRight Γ w) (Icc a b) := hΓ.add continuousOn_const
  have hlt (z : ℝ) : narrowLeft Γ w z < narrowRight Γ w z := by
    dsimp only [narrowLeft,narrowRight]
    linarith
  rw [closure_graphCorridor hab hL hR (fun z _ => hlt z) (fun z _ => (hlt z).le)]
  intro q hq
  let p : Plane := (Γ q.2,q.2)
  let B := box p (hseed _ hq.1)
  have hDist : |q.1-p.1| < w+1 := by
    have h := hq.2
    change Γ q.2-w≤q.1 ∧ q.1≤Γ q.2+w at h
    change |q.1-Γ q.2| < w+1
    exact abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  have hR := horizontal_reach (d:=d) (p:=p) (q:=q) rfl hDist
  obtain ⟨hqB,hb⟩ := buffer_after_reach B.isOpen_carrier B.mem_carrier B.buffer
    (show 0≤w+1 by linarith) (show w+1≤M by linarith) hR
  obtain ⟨hreg,_,hV,hU,_,_,hv⟩ := B.small_rates q hqB
  have hbuf := buffer_mono_size (show 1≤M-(w+1) by linarith)
    (buffer_outer_of_box B.isOpen_carrier B.carrier_subset hb)
  exact ⟨B.carrier_subset hqB,hbuf,hreg,hU,by simpa only [vRate,hV] using hv⟩

theorem narrow_original_mem {a b w ws : ℝ} {l r : ℝ → ℝ} {q : Plane}
    (hq : q∈graphCorridor a b l r) (hw : ws≤w)
    (h : corridorWidth l r q.2≤ws) :
    q∈graphCorridor a b (narrowLeft (corridorMid l r) w) (narrowRight (corridorMid l r) w) := by
  refine ⟨hq.1,?_⟩
  dsimp [narrowLeft,narrowRight,corridorMid]
  dsimp [corridorWidth] at h
  exact ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩

end

end PaperI.CommonNullAssignment
