import YSWidths
import YSMeshData

/-! II1030–1054 on one concrete clock. Apply the two product tests
from the ordinary remainder to the very same anchor as the mesh. -/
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
  have hs : 1+5*(Wbound 4 b.1 K)^2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans k.anchor
  have hn (s : ℝ) (h' : s ∈ I) : gaugeRate A j h x s 1 ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le (hb _ h')) (zero_le_one.trans k.size))
  obtain ⟨hl,_⟩ := hj.exact_span k.width k.fourth hn _ hy
  have huv := hj.displacement hest hr k.size k.width k.lower ⟨_,hy⟩ k.speed hs hb
  refine ⟨le_trans (by positivity) hl,size_bound k.enough hH hV hv hρ ?_⟩
  exact huv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    k.coefficient (by positivity)) (by positivity))

variable {B C : ℝ} {N m : ℕ} {F : Family b K M r N U} {l : F.Labels}
    {J : CoefficientSpace 4}
variable {D : Five 4 → ℝ} {L n Lswap : ℝ}

theorem OnJetSlot.mesh_data (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (k : Conditioning b K U C B) (hk : ComparisonBound 4 r K U D L)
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
end PaperII.YChart.Swap

