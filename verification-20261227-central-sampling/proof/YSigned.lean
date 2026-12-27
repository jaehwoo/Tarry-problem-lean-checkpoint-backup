import YSignedModel

/-! Apply the signed axis bounds at the actual anchor of the slot.
The time-dependent final shear is controlled throughout that slot. -/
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

variable {B C θ a : ℝ}


open PaperII.AChart (Model AxisBounds)

theorem Conditioning.ratio_bound (k : Conditioning b K U C B)
    (hest : SlotEstimate A j h t x r U e I)
    (hb : ∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) (y : ℝ) (hy : y ∈ I) :
    |gaugeRate A j h x y 3 / gaugeRate A j h x y 1| ≤ B := by
  have hd := PaperII.DChart.signed_rate_bound hest k.speed _ hy 3
  have hs : 1+5*(Wbound 4 b.1 K)^2 ≤ C :=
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
    (x : Base 4) (ψ : ℝ → ℝ) (δ B H W m a X Y Z : ℝ) : Prop :=
    (∀ s ∈ Icc (0:ℝ) 4, |gaugeRate A j h x (ψ (δ*s)) 3 / gaugeRate A j h x (ψ (δ*s)) 1| ≤ B) ∧
    (a=0 → AxisBounds (B^60) H X ∧ ∀ Δ : ℝ,
      Δ*2^42*(B^60)^190 ≤ H^51*W^9 → Δ*2^42 ≤ |Model.Md.factor X Y Z|) ∧
    (a=1 → 0 < m ∧ AxisBounds (B^60) (H*m*W) X ∧ ∀ Δ : ℝ,
      Δ*2^42*(B^60)^190 ≤ H^52*m^24*W^33 → Δ*2^42 ≤ |Model.Cd.factor X Y Z|) ∧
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

end PaperII.YChart.Swap
