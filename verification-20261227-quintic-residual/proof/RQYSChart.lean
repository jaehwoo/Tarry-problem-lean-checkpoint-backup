import RQYDirect
import RQYSComparison
import RQYSMeshData
import RQYTenPath
import RQYBAssigned
import RQYPowerChoice

/-! Pass from the doubled reference widths in the ordinary remainder
to the prepared suprema in the coordinate-interchange comparison. -/
noncomputable section
open PaperI PaperI.OriginalNets Set
namespace PaperII.RYChart.Swap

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
end PaperII.RYChart.Swap
end

/-! II1228–1273 on one concrete clock. Apply the two product tests
from the ordinary remainder to the very same anchor as the mesh. -/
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
  have hs : 1+5*(Wbound 5 b.1 K)^2 ≤ C :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans k.anchor
  have hn (s : ℝ) (h' : s ∈ I) : gaugeRate A j h x s 1 ≠ 0 :=
    abs_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans_le (hb _ h')) (zero_le_one.trans k.size))
  obtain ⟨hl,_⟩ := hj.exact_span k.width k.fourth hn _ hy
  have huv := hj.displacement hest hr k.size k.width k.lower ⟨_,hy⟩ k.speed hs hb
  refine ⟨le_trans (by positivity) hl,size_bound k.enough hH hV hv hρ ?_⟩
  exact huv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    k.coefficient (by positivity)) (by positivity))

variable {B C : ℝ} {N m : ℕ} {F : Family b K M r N U} {l : F.Labels}
    {J : CoefficientSpace 5}
variable {D : Five 5 → ℝ} {L n Lswap : ℝ}

theorem OnJetSlot.mesh_data (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (k : Conditioning b K U C B) (hk : ComparisonBound 5 r K U D L)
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
end PaperII.RYChart.Swap
end

/-! II1228–1273. The universal condition in the ordinary remainder
applies to the actual signed path from the ten-entry preparation. -/
noncomputable section
open PaperII.RChart
open PaperI.FittedRateErrorStage
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart PaperI.OriginalNets
open PaperI.RegularSectionDifferential PaperI.ShellAssembly PaperI.OriginalPiecePacking
open PaperI.RegularJointAssembly PaperI.RegularSheetStop PaperI.RegularArcExpressions
open PaperI.RegularOriginalReadout PaperI.ChartSelection

namespace PaperII.RYChart.Swap
variable {P δ τ β : ℝ} {T : Parameters 5} {r m a d v γ n : ℕ}
    {F : Charts T r a P δ} {A : Universal F (P^a)}

open Actual (width Data Remainder)
variable {C B L ε : ℝ}

def Uncovered (H K N L : ℝ) (J : CoefficientSpace 5) :=
  ∀ p σ, Data H K N J p σ → width H (p 0)*width H (p 3) < N^20*H ∧
      L*H ≤ width H (p 3)*width H (p 5)

theorem assigned_mesh (hres : Result T (jointAgenda 5) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 5, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 5 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 5 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 5 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 5 (P^T.rank))^4/4096) (hv : d ≤ v)
    (b : Five 5) (hb : b.1 = .Ty) (l : (F b).Labels) (S : AugmentedState 5) (z : Gp)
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
  have hsmall := margin_small 5 hK'
  obtain ⟨_,h1,_,h2,_⟩ := PaperII.RAChart.terminal_accuracy (margin_pos 5 hK') hsmall
    (by positivity) hcut
  obtain ⟨hρ,hσ⟩ := hrem _ σ ⟨hpath,ht.sign,ha,hsig,h5.trans (by linarith only [hsmall,h1,h2])⟩
  exact hslot.mesh_data ht hb4 hr (hw.cond b) hres.compare hB huN hw.pos hw.unit
    hw.small hw.n8 hw.nc hw.nb hw.bl ha hsig hQ hQ' hρ hσ

#print axioms assigned_mesh

open PaperII.VChart (representative_pullback)
open PaperII.RFChart (chartPart)
open PaperI.FollowLabel
open scoped Classical
variable {κ ρ : Type}

theorem chart_mesh (hres : Result T (jointAgenda 5) r m a d v γ τ β P δ F A)
    (hP : 2 ≤ P)
    (hnrm : ∀ S : AugmentedState 5, AugmentedTranslationStopped (P^a) S →
      (P^a)⁻¹ ≤ augmentedOrbitSingularValues 5 S 4 →
      AugmentedTranslationStopped (P^T.rank) S ∧
      (P^T.rank)⁻¹ ≤ normalOrbitSingularValues 5 S 2 ∧
      (P^T.rank)⁻¹ ≤ augmentedOrbitSingularValues 5 S 4)
    (hcut : (P^d)⁻¹ ≤ (margin 5 (P^T.rank))^4/4096) (hv : d ≤ v)
    (hr : 1 ≤ r) (hU : 0 ≤ T.width) (hn : v ≤ n)
    (hbnd : 5*T.chartPower ≤ n)
    {q : κ → ρ} {ℓ : ρ → Fin 3 → ℝ} {g : κ → Gp} {S : Set (CoefficientSpace 5)}
    {sub : CoefficientSpace 5 → κ → Prop} {j : κ} {e : ℕ}
    (hH : P^T.longPower ≤ (2:ℝ)^e) (hjet : P^(2*T.chartPower+v) ≤ (2:ℝ)^e)
    (hw : Powers (P^T.grid) T.width (P^n) C B L ε)
    {J : CoefficientSpace 5}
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
end PaperII.RYChart.Swap
end
