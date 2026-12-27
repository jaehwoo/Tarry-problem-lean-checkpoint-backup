import YSMesh
import YSigned

/-! II1031–1044. The grid, original boxes and all twelve conjugated
entries now use one selected slot, step and tuple. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span ScaledSlot)
open PaperII.FChart (firstRate)
namespace PaperII.YChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 4} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 4} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

variable {B C : ℝ} {N m : ℕ} {F : Family b K M r N U} {l : F.Labels}
    {J : CoefficientSpace 4}

open PaperI.SamplingScaling
variable {D : Five 4 → ℝ} {L M₀ n : ℝ}

theorem OnJetSlot.mesh_comparison (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (k : Conditioning b K U C B)
    (hk : ComparisonBound 4 r K U D L) (hM₀ : L^5 ≤ M₀) (h8 : 8 ≤ M₀)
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
  have hc' : 1+5*(Wbound 4 b.1 K)^2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans k.anchor
  have htau (s : ℝ) (hs : s ∈ Icc 0 4) : |slotRate A j h x (ψ (d*s)) 2| ≤ C :=
    (PaperII.DChart.signed_rate_bound hm.2.2.2.2.1 k.speed _ (slot.member _ hs) 2).trans hc'
  exact ⟨a,θ,m',ha,hkind,d,T,X,Y,Z,hd0,hd,hd',axes,
    hj.signed hm.2.2.2.2.1 slot k hβ hσ ha hs' hs'' axes,htau,hT,htime,grid_close hkind hv' hT hsmall,
    hwindow,hzero,hbox⟩

#print axioms OnJetSlot.mesh_comparison
end PaperII.YChart.Swap

