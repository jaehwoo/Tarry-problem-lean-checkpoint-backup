import RQYSIdentity
import RQYCommonLevels
import RQYAnchored
import RQYTrade

/-! The original b lattice can be fixed per H and branch. Its spacing
depends only on conditioning, H, and the side of the threshold, even
when the slope and the time step vary within the family. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
end

/-! II1228–1273. Transport the minor for the yPath frames to the original
picked tuple, with one common bounded anchor and bounded right moves. -/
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

open PaperII.VChart (RightMove common_left_minor moved_gram signed_rate_bound)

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
    ∀ {K M : ℝ} {b : Five 5} {q : Fin 5 → ℝ}
      {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
      {x : Base 5} {δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ},
    ∀ (c Δ : ℝ) (T : ℕ → ℝ), TimeGrid ε T → ‖f 0‖ ≤ 1/2 → 1+c ≤ P^a →
    (∀ y ∈ Icc (0:ℝ) 4, |slotRate A j h x (ψ (δ*y)) 2| ≤ c) →
    Minor 5 Δ (r:=3) (fun i => yPath A j h x f ψ δ (T i.val)) →
    Alternative 5 P Δ β (picked .Md f δ T) := by
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨n,?_⟩
  intro P β hP hβ K M b q A j h x δ ε f ψ c Δ T hT h0 hc hτ hm
  obtain ⟨l,hl⟩ := y_moves hT h0 hc hτ
  exact Or.inr ⟨_,common_left_minor l hm,hn P β hP hβ _ _ hl⟩

#print axioms move_norm
#print axioms y_moves
#print axioms y_alternative
end PaperII.RYChart.Swap
end

/-! II1228–1273. The grid, original boxes and all twelve conjugated
entries now use one selected slot, step and tuple. -/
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

variable {B C : ℝ} {N m : ℕ} {F : Family b K M r N U} {l : F.Labels}
    {J : CoefficientSpace 5}

open PaperI.SamplingScaling
variable {D : Five 5 → ℝ} {L M₀ n : ℝ}

theorem OnJetSlot.mesh_comparison (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (k : Conditioning b K U C B)
    (hk : ComparisonBound 5 r K U D L) (hM₀ : L^5 ≤ M₀) (h8 : 8 ≤ M₀)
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
  have hc' : 1+5*(Wbound 5 b.1 K)^2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans k.anchor
  have htau (s : ℝ) (hs : s ∈ Icc 0 4) : |slotRate A j h x (ψ (d*s)) 2| ≤ C :=
    (PaperII.VChart.signed_rate_bound hm.2.2.2.2.1 k.speed _ (slot.member _ hs) 2).trans hc'
  exact ⟨a,θ,m',ha,hkind,d,T,X,Y,Z,hd0,hd,hd',axes,
    hj.signed hm.2.2.2.2.1 slot k hβ hσ ha hs' hs'' axes,htau,hT,htime,grid_close hkind hv' hT hsmall,
    hwindow,hzero,hbox⟩

#print axioms OnJetSlot.mesh_comparison
end PaperII.RYChart.Swap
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
open PaperII.VChart (ScaledSlot)
open PaperII.RFChart (firstRate)
namespace PaperII.RYChart.Swap

open PaperI.SamplingScaling

def MeshData (J : CoefficientSpace 5) (H K N C B ε : ℝ) : Prop :=
  ∃ (b : Five 5) (M : ℝ) (q : Fin 5 → ℝ) (A : Sheet b K M q)
    (j : Fin 6) (h : Fin (A.F j).C.count) (x : Base 5) (ψ : ℝ → ℝ)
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

end PaperII.RYChart.Swap
end
