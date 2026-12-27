import RQYSComparison
import RQCompare
import RQYSIdentity
import RQYUniformSampling

/-! Keep signed coordinates. The near-unit comparisons in Axes
allow either sign of the three input rates and the signed step. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.RChart (AxisBounds Model signed_threshold)
open PaperII.DChart (Span)
open scoped Classical
namespace PaperII.RYChart.Swap

variable {B C θ H V W w β X Y Z f u m a : ℝ}

theorem multiply_axes {n k : ℕ} (hp : 1 ≤ B) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : AxisBounds (B^n) X f) (hy : AxisBounds (B^k) Y u) :
    AxisBounds (B^(n+k)) (X*Y) (f*u) := by
  constructor
  · exact (mul_le_mul hx.1 hy.1 hY (by positivity)).trans_eq (by rw [pow_add,abs_mul];ring)
  · rw [abs_mul]
    exact (mul_le_mul hx.2 hy.2 (abs_nonneg _) (by positivity)).trans_eq (by rw [pow_add];ring)

theorem widen_axes {n k : ℕ} (hp : 1 ≤ B) (hX : 0 ≤ X) (hk : n ≤ k)
    (hx : AxisBounds (B^n) X f) : AxisBounds (B^k) X f :=
  ⟨hx.1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hk) (abs_nonneg _)),
   hx.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp hk) hX)⟩

theorem step_axis (hp : 256 ≤ B) (hX : 0 ≤ X)
    (ht : 0 < θ) (ht' : θ ≤ 1) (hl : 1/B^18 ≤ θ)
    (hx : |f| ≤ B*(θ*X)) (hx' : θ*X ≤ B*|f|) :
    AxisBounds (B^19) X f := by
  have hb : 1 ≤ B := by linarith
  constructor
  · calc
      _ = B^18*(1/B^18*X) := by field_simp
      _ ≤ B^18*(θ*X) := by gcongr
      _ ≤ B^18*(B*|f|) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ B*(θ*X) := hx
      _ ≤ B^19*(1*X) := by
        have h : B ≤ B^19 := le_self_pow₀ hb (by norm_num)
        gcongr
      _ = _ := by rw [one_mul]

theorem near_axis {n : ℕ} (hp : 256 ≤ B)
    (hx : AxisBounds (B^n) X f) (hu : u ≠ 0) (h : |f/u-1| ≤ 1/B^7) :
    AxisBounds (B^(n+1)) X u := by
  have h1 : 1 ≤ B := by linarith
  have hb : 1/B^7 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    ((by linarith : 2 ≤ B).trans (le_self_pow₀ h1 (by norm_num)))
  have hq := abs_le.mp (h.trans hb)
  have hfu := (div_le_iff₀ (abs_pos.mpr hu)).mp (show |f| / |u| ≤ B by
    rw [← abs_div,abs_le];constructor <;> linarith)
  have hf := le_abs_self (f/u)
  rw [abs_div] at hf
  have huf := (le_div_iff₀ (abs_pos.mpr hu)).mp (show (1:ℝ)/2 ≤ |f|/|u| by linarith)
  have huf' : |u| ≤ B*|f| := by
    linarith only [huf,mul_le_mul_of_nonneg_right hp (abs_nonneg f),abs_nonneg f]
  constructor
  · exact hx.1.trans ((mul_le_mul_of_nonneg_left hfu (by positivity : 0 ≤ B^n)).trans_eq
      (by rw [pow_succ,mul_assoc]))
  · exact huf'.trans ((mul_le_mul_of_nonneg_left hx.2 (by linarith : 0 ≤ B)).trans_eq
      (by rw [pow_succ];ring))

#print axioms multiply_axes
#print axioms widen_axes
#print axioms step_axis
#print axioms near_axis

end PaperII.RYChart.Swap
end

/-! I1658 and II1228–1273. The exact starred displacement may vanish
in the mixed branch. Positivity is used only for the cubic branch. -/
noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets
open PaperII.RChart (AxisBounds Model signed_threshold)
open PaperII.DChart (Span)
open scoped Classical
namespace PaperII.RYChart.Swap

variable {B C θ H W w β X Y Z f u m a : ℝ}

theorem Axes.signed (h : Axes B θ W m w β f u a X Y Z)
    (hB : 256 ≤ B) (hC : 1 ≤ C) (hc : C^3 ≤ B)
    (hH : 0 < H) (hW : 0 < W)
    (hw : |w| ≤ θ*H) (hw' : θ*H ≤ C*|w|)
    (hb : |β| ≤ C) (hb' : 1 ≤ C*|β|)
    (hg : Span C H f W) (hu : Span C H u m) (ha : Branch B (m*W) a θ) :
    (a=0 → AxisBounds (B^60) H X ∧ ∀ Δ : ℝ,
      Δ*2^90*(B^60)^370 ≤ H^100*W^13 → Δ*2^90 ≤ |Model.Md.factor X Y Z|) ∧
    (a=1 → 0 < m ∧ AxisBounds (B^60) (H*m*W) X ∧ ∀ Δ : ℝ,
      Δ*2^90*(B^60)^370 ≤ H^105*m^53*W^55 → Δ*2^90 ≤ |Model.Cd.factor X Y Z|) ∧
    AxisBounds (B^60) (H*W) Y ∧ AxisBounds (B^60) W Z := by
  have h1 : 1 ≤ B := by linarith
  have hcb : C ≤ B := (le_self_pow₀ hC (by norm_num)).trans hc
  have h60 : 1 ≤ B^60 := one_le_pow₀ h1
  obtain ⟨ht,hl⟩ := ha.step hB
  have ht' : θ ≤ 1 := hl.trans ((div_le_one (by positivity : 0 < B^9)).mpr (one_le_pow₀ h1))
  have ht₀ : 1/B^18 ≤ θ := by
    rcases ha with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
    · exact one_div_le_one_div_of_le (by positivity : 0 < B^9)
        (pow_le_pow_right₀ h1 (by norm_num : 9 ≤ (18:ℕ)))
    · exact le_rfl
  have haxis := step_axis hB (X:=H) hH.le ht ht' ht₀
    (hw.trans (le_mul_of_one_le_left (by positivity) h1))
    (hw'.trans (mul_le_mul_of_nonneg_right hcb (abs_nonneg _)))
  have hz : AxisBounds (B^60) W Z := by
    obtain ⟨h₀,h₁⟩ := anchored hC hc hH ht hw hw'
      (show |(1:ℝ)| ≤ C by simpa using hC) (by simpa using hC) hg
    simp only [mul_one] at h₀ h₁
    rw [h.yz.2]
    exact widen_axes h1 hW.le (by norm_num) (step_axis hB hW.le ht ht' ht₀ h₀ h₁)
  have hy : AxisBounds (B^(19+19)) (H*W) Y := by
    obtain ⟨h₀,h₁⟩ := anchored hC hc hH ht hw hw' hb hb' hg
    have hy : Y = w*(w*β*f) := by rw [h.yz.1,h.yz.2];ring
    rw [hy]
    exact multiply_axes h1 hH.le hW.le haxis (step_axis hB hW.le ht ht' ht₀ h₀ h₁)
  have hy60 : AxisBounds (B^60) (H*W) Y :=
    widen_axes h1 (by positivity) (by norm_num) hy
  refine ⟨?_,?_,hy60,hz⟩
  · intro h₀
    have hnear := h.drift
    rw [h₀,sub_zero] at hnear
    have hx : AxisBounds (B^60) H X := widen_axes h1 hH.le (by norm_num)
      (near_axis hB haxis h.nonzero.1 hnear)
    exact ⟨hx,fun _ hΔ => (signed_threshold .Md hH one_pos one_pos hW h60 hx hy60 hz hΔ).2.2.2⟩
  intro h₀
  have hm : 0 < m := by
    rcases ha with ⟨_,_,hx⟩|⟨h',_,_⟩
    · exact pos_of_mul_pos_left ((by unfold cutoff;positivity : 0 < cutoff B).trans_le hx) hW.le
    · linarith
  obtain ⟨h₂,h₃⟩ := anchored hC hc hH ht hw hw' hb hb' hu
  have hk := step_axis hB hm.le ht ht' ht₀ h₂ h₃
  have hnear := h.shear
  rw [h₀] at hnear
  have hmid := multiply_axes h1 hm.le (by positivity : 0 ≤ H*W) hk hy
  have hx : AxisBounds (B^60) (H*m*W) X := by
    rw [show H*m*W = m*(H*W) by ring]
    exact widen_axes h1 (by positivity) (by norm_num)
      (near_axis hB hmid h.nonzero.1 hnear)
  exact ⟨hm,hx,fun _ hΔ => (signed_threshold .Cd hH hm one_pos hW h60 hx hy60 hz hΔ).2.2.2⟩

#print axioms Axes.signed

end PaperII.RYChart.Swap
end

/-! Apply the signed axis bounds at the actual anchor of the slot.
The time-dependent final shear is controlled throughout that slot. -/
noncomputable section
open PaperII.RChart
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


open PaperII.RChart (Model AxisBounds)

theorem Conditioning.ratio_bound (k : Conditioning b K U C B)
    (hest : SlotEstimate A j h t x r U e I)
    (hb : ∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) (y : ℝ) (hy : y ∈ I) :
    |gaugeRate A j h x y 3 / gaugeRate A j h x y 1| ≤ B := by
  have hd := PaperII.VChart.signed_rate_bound hest k.speed _ hy 3
  have hs : 1+5*(Wbound 5 b.1 K)^2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans k.anchor
  have hC := k.size
  have h₁ := hb _ hy
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le h₁) (by linarith)
  rw [abs_div,div_le_iff₀ hp]
  calc
    _ ≤ C := hd.trans hs
    _ ≤ C*(C*|gaugeRate A j h x y 1|) := le_mul_of_one_le_right (by linarith) h₁
    _ = C^2*|gaugeRate A j h x y 1| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hC
      (by norm_num : 2 ≤ (3:ℕ))).trans k.compare) (abs_nonneg _)

def Signed (A : Sheet b K M q) (j : Fin 6) (h : Fin (A.F j).C.count)
    (x : Base 5) (ψ : ℝ → ℝ) (δ B H W m a X Y Z : ℝ) : Prop :=
    (∀ s ∈ Icc (0:ℝ) 4, |gaugeRate A j h x (ψ (δ*s)) 3 / gaugeRate A j h x (ψ (δ*s)) 1| ≤ B) ∧
    (a=0 → AxisBounds (B^60) H X ∧ ∀ Δ : ℝ,
      Δ*2^90*(B^60)^370 ≤ H^100*W^13 → Δ*2^90 ≤ |Model.Md.factor X Y Z|) ∧
    (a=1 → 0 < m ∧ AxisBounds (B^60) (H*m*W) X ∧ ∀ Δ : ℝ,
      Δ*2^90*(B^60)^370 ≤ H^105*m^53*W^55 → Δ*2^90 ≤ |Model.Cd.factor X Y Z|) ∧
    AxisBounds (B^60) (H*W) Y ∧ AxisBounds (B^60) W Z

theorem AllJets.signed (hj : AllJets A j h x r U e I)
    (hest : SlotEstimate A j h t x r U e I) (S : ScaledSlot A j h t x z I σ δ f ψ)
    (k : Conditioning b K U C B)
    (hb : ∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) {X Y Z : ℝ} :
    let H := (2:ℝ)^e
    let V := max 1 (gaugeSpan A j h x e I 3)
    let W := gaugeSpan A j h x e I 5
    let m := exactSize A j h x e I
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    let w := σ*δ
    B^9 ≤ V*W/H → Branch B (m*W) a θ → |w| ≤ θ*H → θ*H ≤ C*|w| →
    Axes B θ W m w (G 1) (G 5) v a X Y Z →
    Signed A j h x ψ δ B H W m a X Y Z := by
  intro H V W m G v w hσ ha hw hw' axes
  have hH : 0 < H := by unfold H;positivity
  have hV : 0 < V := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := lt_of_lt_of_le (by norm_num) k.enough
  have hC : 0 < C := zero_lt_one.trans_le k.size
  have hW : 0 < W := pos_of_mul_pos_right
    ((by positivity : 0 < B^9*H).trans_le ((le_div_iff₀ hH).mp hσ)) hV.le
  have h0 : ψ 0 ∈ I := by simpa using S.member 0 ⟨le_rfl,by norm_num⟩
  have hn (y : ℝ) (hy : y ∈ I) : gaugeRate A j h x y 1 ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le (hb y hy)) hC.le)
  have hb0 : |G 1| ≤ C := (beta_upper hest k.speed _ h0).trans k.anchor
  have hg := hj.toY.gauge_span k.lower _ h0 5 (.inr (.inr (.inr rfl)))
  have hv := hj.exact_span k.width k.fourth hn _ h0
  exact ⟨fun s hs => k.ratio_bound hest hb _ (S.member s hs),
    axes.signed k.enough k.size k.compare hH hW hw hw' hb0 (hb _ h0) hg hv ha⟩

#print axioms Conditioning.ratio_bound
#print axioms AllJets.signed

end PaperII.RYChart.Swap
end

/-! Both signed threshold estimates use the same loss. -/
noncomputable section
open PaperII.RChart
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


open PaperII.RChart (Model AxisBounds)

variable {H W m X Y Z : ℝ} {c : Model}

theorem Signed.threshold (hs : Signed A j h x ψ δ B H W m a X Y Z)
    (hkind : Kind c a) {Δ : ℝ} (hΔ : Δ*2^90*(B^60)^370 ≤ c.gain H m 1 W) :
    Δ*2^90 ≤ |c.factor X Y Z| := by
  rcases hkind with ⟨rfl,h₀⟩|⟨rfl,h₁⟩
  · exact (hs.2.1 h₀).2 Δ hΔ
  exact (hs.2.2.1 h₁).2.2 Δ hΔ

theorem Signed.factor_bound (hs : Signed A j h x ψ δ B H W m a X Y Z)
    (hkind : Kind c a) (hB : 0 < B) :
    c.gain H m 1 W ≤ B^22200 * |c.factor X Y Z| := by
  have hp : 0 < (B^60)^370 := by positivity
  let d := c.gain H m 1 W / (B^60)^370 / 2^90
  have he : d*2^90 = c.gain H m 1 W / (B^60)^370 := div_mul_cancel₀ _ (by norm_num)
  have hd := hs.threshold hkind (Δ:=d) (by rw [he,div_mul_cancel₀ _ hp.ne'])
  rw [he,div_le_iff₀ hp,← pow_mul,mul_comm] at hd
  exact hd

#print axioms Signed.threshold
#print axioms Signed.factor_bound

end PaperII.RYChart.Swap
end

noncomputable section
open PaperII.RChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.RYChart.Swap

open PaperI.OriginalSamplingComparisons

open PaperII.RAChart
variable {B H W u a θ : ℝ} {m : Model}

/-- The two determinant gains have a common lower price on their
respective ranges, including the shared endpoint. -/
theorem common_gain (hh : 1 ≤ H) (hw : 1 ≤ W) (hB : 8 ≤ B) (hcap : W ≤ B*H)
    (ha : Branch B (u*W) a θ) (hm : Kind m a) :
    H^98*W^9 ≤ m.gain H u 1 W := by
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Model.gain]
    exact mul_le_mul (pow_le_pow_right₀ hh (by decide)) (pow_le_pow_right₀ hw (by decide))
      (by positivity) (by positivity)
  rcases ha with ⟨_,_,hx⟩|⟨he,_⟩
  · have b1 : 1 ≤ B := by linarith
    have hbu : B ≤ u*W := (le_self_pow₀ b1 (by decide : (27:ℕ) ≠ 0)).trans hx
    have hu := b1.trans hbu
    have hpow : W^7 ≤ H^7 * (u*W)^53 := by
      calc
        _ ≤ (B*H)^7 := pow_le_pow_left₀ (by positivity) hcap 7
        _ = H^7*B^7 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hbu 7).trans
          (pow_le_pow_right₀ hu (by decide))) (by positivity)
    calc
      _ = H^98*W^2*W^7 := by ring
      _ ≤ H^98*W^2*(H^7*(u*W)^53) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by rw [Model.gain]; ring
  norm_num at he

theorem absorb_cost {G : ℝ} (hB : 8 ≤ B) (hg : 0 ≤ G) :
    G/B^24000 * B^551 * 2^90 * (B^60)^370 ≤ G := by
  have h : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  calc
    _ ≤ G/B^24000 * B^551 * B^90 * (B^60)^370 := by gcongr; linarith
    _ = G/B^24000 * B^(551+90+60*370) := by
      simp only [← pow_mul, pow_add, mul_assoc]
    _ ≤ G/B^24000 * B^24000 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h (by decide)) (by positivity)
    _ = G := div_mul_cancel₀ _ (by positivity)

#print axioms common_gain
#print axioms absorb_cost
end PaperII.RYChart.Swap
end
