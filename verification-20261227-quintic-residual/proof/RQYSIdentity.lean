import RQYSComparison
import RQYSAssigned
import RQYSpec
import RQYUniformSampling
import RQYAnchored
import RQYGram

/-! The comparison fractions fit inside the actual trace. -/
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


theorem step_short {B a θ u H δ : ℝ} (ha : Branch B u a θ) (hB : 256 ≤ B)
    (hH : 0 < H) (hd : δ ≤ θ*H) :
    δ*4 ≤ H/2 := by
  have h1 : 1 ≤ B := by linarith
  have h9 : 8 ≤ B^9 := (by linarith : 8 ≤ B).trans (le_self_pow₀ h1 (by norm_num))
  have ht : θ ≤ 1/8 := (ha.step hB).2.trans (one_div_le_one_div_of_le (by norm_num) h9)
  linarith only [hd,mul_le_mul_of_nonneg_right ht hH.le]

#print axioms step_short
end PaperII.RYChart.Swap
end

/-! II1228–1273. The physical linear part and translation are obtained
from the first three homogeneous rows, before axis normalization. -/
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

open PaperI.SamplingScaling PaperII.RAChart

def basisRow (i : Fin 3) : Row := fun j => if i.castSucc = j then 1 else 0

theorem basis_bound (i : Fin 3) : ‖basisRow i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro j
  unfold basisRow
  split <;> simp

def physicalLinear (g : Row → Row) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i k => g (basisRow i) k.castSucc
def physicalShift (g : Row → Row) : PhysicalSpace := fun i => g (basisRow i) 3
def invScale (X Y Z : ℝ) : Fin 3 → ℝ := ![X⁻¹,Y⁻¹,Z⁻¹]

theorem homogeneous {r₀ r : ℝ} {g : Gp} (s : ℝ) (p : Row) :
    full r₀ r g (s • p) = s • full r₀ r g p := by
  ext i
  fin_cases i <;> simp [full,image] <;> ring

theorem basis_inverse (X Y Z : ℝ) (i : Fin 3) :
    scale X⁻¹ Y⁻¹ Z⁻¹ (basisRow i) = invScale X Y Z i • basisRow i := by
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [basisRow,scale,invScale,Fin.castSucc,Fin.ext_iff] <;> decide

theorem basis_forward (X Y Z : ℝ) (p : Row) (i : Fin 3) :
    scale X Y Z p i.castSucc = p i.castSucc * (invScale X Y Z i)⁻¹ := by
  fin_cases i <;> simp [scale,invScale,Fin.castSucc,mul_comm]

theorem matrix_identity (X Y Z s : ℝ) (i : Fin 3) :
    let g := fun p => swPath A j h x f ψ δ p s
    let n := normalized A j h x f ψ δ X Y Z (basisRow i) s
    (∀ k : Fin 3, n k.castSucc = conjugateLinear (invScale X Y Z) (physicalLinear g) i k) ∧
      n 3 = conjugateShift (invScale X Y Z) (physicalShift g) i := by
  intro g n
  have he : n = scale X Y Z (invScale X Y Z i • g (basisRow i)) := by
    unfold n normalized
    rw [basis_inverse]
    simp only [g,swPath,homogeneous]
  rw [he]
  constructor
  · intro k
    rw [basis_forward,conjugateLinear,Matrix.mul_diagonal,Matrix.diagonal_mul]
    rfl
  · simp [conjugateShift,physicalShift,scale,Matrix.mulVec_diagonal]

#print axioms basis_bound
#print axioms homogeneous
#print axioms basis_inverse
#print axioms basis_forward
#print axioms matrix_identity
end PaperII.RYChart.Swap
end

/-! II1228–1273. The four samples may differ from their nominal times.
Control all twelve entries at every sample by the same tolerance. -/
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

open PaperI.SamplingScaling PaperII.RAChart

variable {a s t' η : ℝ} {m : Model}

def Kind (m : Model) (a : ℝ) : Prop := (m = .Md ∧ a = 0) ∨ (m = .Cd ∧ a = 1)

theorem model_entries (h : Kind m a) (t : Fin m.m) (i : Fin 3) :
    (∀ j : Fin 3, model a t.val (basisRow i) j.castSucc = sourceLinear (modelStates m t) i j) ∧
      model a t.val (basisRow i) 3 = sourceShift (modelStates m t) i := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor
  all_goals
    try intro j'
    fin_cases i
    all_goals
      try fin_cases j'
    all_goals simp [model,basisRow,sourceLinear,sourceShift,modelStates,modelStatesQ,normalizedStateQ]

theorem sample_time (ha : a = 0 ∨ a = 1) (hs : s ∈ Icc (0:ℝ) 4)
    (ht : t' ∈ Icc (0:ℝ) 4) (he : |s-t'| ≤ η) (i : Fin 3) (j : Fin 4) :
    |model a s (basisRow i) j - model a t' (basisRow i) j| ≤ 8*η := by
  have h0 := (abs_nonneg _).trans he
  have h1 : |s| ≤ 4 := by rw [abs_of_nonneg hs.1];exact hs.2
  have h2 : |t'| ≤ 4 := by rw [abs_of_nonneg ht.1];exact ht.2
  have h3 : |s^2/2-t'^2/2| ≤ 8*η := by
    rw [show s^2/2-t'^2/2=(s-t')*(s+t')/2 by ring,abs_div]
    have h4 := pairs he ((abs_add_le _ _).trans (add_le_add h1 h2))
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have h4 : |s^3/6-t'^3/6| ≤ 8*η := by
    rw [show s^3/6-t'^3/6=(s-t')*(s*s+s*t'+t'*t')/6 by ring,abs_div]
    have h4 := pairs he ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (pairs h1 h1) (pairs h1 h2))) (pairs h2 h2)))
    rw [abs_of_pos (by norm_num : (0:ℝ) < 6)]
    linarith
  have h5 : |s-t'| ≤ 8*η := by linarith
  have h6 : 0 ≤ 8*η := by positivity
  rcases ha with rfl|rfl <;> fin_cases i <;> fin_cases j <;>
    simp [model,basisRow,h3,h4,h5,h6]

#print axioms model_entries
#print axioms sample_time
end PaperII.RYChart.Swap
end

/-! II1228–1273. Physical linear and shift samples of the actual propagator
after signed diagonal conjugation satisfy the full matrix criterion. -/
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

open PaperI.SamplingScaling PaperII.RAChart

theorem physical_close {a X Y Z η ε : ℝ} {m : Model} (hm : Kind m a)
    (hv : ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
      ‖normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ ε*‖p‖)
    (τ : Fin m.m → ℝ) (hτ : ∀ i, τ i ∈ Icc 0 4)
    (hη : ∀ i, |τ i-i.val| ≤ η) :
    let g := fun i p => swPath A j h x f ψ δ p (τ i)
    FullClose m (ε+8*η)
      (fun i => conjugateLinear (invScale X Y Z) (physicalLinear (g i)))
      (fun i => conjugateShift (invScale X Y Z) (physicalShift (g i))) := by
  intro g
  have hn : 0 ≤ ε := by
    have ht := (norm_nonneg _).trans (hv (basisRow 0) 0 ⟨le_rfl,by norm_num⟩)
    exact nonneg_of_mul_nonneg_left ht (norm_pos_iff.mpr (by
      intro hz
      have he := congrFun hz 0
      simp [basisRow] at he))
  have ha : a = 0 ∨ a = 1 := hm.imp And.right And.right
  have hs (i : Fin m.m) : (i.val:ℝ) ∈ Icc (0:ℝ) 4 := by
    have h4 : m.m = 4 := by rcases hm with ⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
    exact ⟨by positivity,by exact_mod_cast (le_trans (Nat.le_of_lt i.isLt) h4.le)⟩
  have he (i : Fin m.m) (l : Fin 3) (k : Fin 4) :
      |normalized A j h x f ψ δ X Y Z (basisRow l) (τ i) k -
        model a i.val (basisRow l) k| ≤ ε+8*η := by
    refine (abs_sub_le _ (model a (τ i) (basisRow l) k) _).trans
      (add_le_add ?_ (sample_time ha (hτ i) (hs i) (hη i) l k))
    exact (component _ k).trans ((hv _ _ (hτ i)).trans
      ((mul_le_mul_of_nonneg_left (basis_bound l) hn).trans_eq (mul_one ε)))
  have w (i : Fin m.m) (l : Fin 3) := matrix_identity
    (A:=A) (j:=j) (h:=h) (x:=x) (f:=f) (ψ:=ψ) (δ:=δ) X Y Z (τ i) l
  constructor
  · intro i l k
    have hv' := he i l k.castSucc
    rw [(w i l).1 k,(model_entries hm i l).1 k] at hv'
    exact hv'
  · intro i l
    have hv' := he i l 3
    rw [(w i l).2,(model_entries hm i l).2] at hv'
    exact hv'

#print axioms physical_close
end PaperII.RYChart.Swap
end

/-! The branch, prepared suprema and signed clock are fixed before
choosing the comparison step. All spacings in the stated range are
permitted on the same prepared interval. -/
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

variable {B C : ℝ} {N m : ℕ} {F : Family b K M r N U} {l : F.Labels}
    {J : CoefficientSpace 5}

theorem OnJetSlot.comparison (hs : OnJetSlot F l x z e m σ f ψ)
    (ht : YTrace K ((2:ℝ)^e) J σ f) (hc : b.1.index = 4) (hr : 1 ≤ r)
    (k : Conditioning b K U C B) :
    let A := F.A l.1
    let j := l.2.1.1
    let h := l.2.1.2.1
    let H := (2:ℝ)^e
    let G := gaugeRate A j h x (ψ 0)
    let v := uRate A j h x (ψ 0)
    1+U ≤ C*|G 1| →
    ∃ t y p, GlobalChart.Sampled F l.1 x z j h t e m (f 0) y p ∧
      let I := Icc (min y p) (max y p)
      let R := max 1 (gaugeSpan A j h x e I 0)
      let V := max 1 (gaugeSpan A j h x e I 3)
      let W := gaugeSpan A j h x e I 5
      let u := exactSize A j h x e I
      R*V/H ≤ B → B^9 ≤ V*W/H →
      ∃ a θ, Branch B (u*W) a θ ∧ 0 < θ ∧
        ∀ d : ℝ, d ≤ θ*H → θ*H ≤ C*d →
        ∃ X Y Z, Axes B θ W u (σ*d) (G 1) (G 5) v a X Y Z ∧
          ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
            ‖normalized A j h x f ψ d X Y Z p s-model a s p‖ ≤ 4194304*(1/B^4)*‖p‖ := by
  intro A j h H G v hb
  obtain ⟨t,_,_,u,y,p,_,_,_,hm,hj,_,h0,_,_,hψ⟩ := hs
  refine ⟨t,y,p,h0.symm ▸ hm,?_⟩
  intro I R V W n hR hσ
  have hH : 0 < H := by unfold H; positivity
  have hC : 0 < C := zero_lt_one.trans_le k.size
  have h0' := (hψ 0 ⟨le_rfl,by positivity⟩).1
  have hβ (s : ℝ) (hs : s ∈ I) : 1 ≤ C*|gaugeRate A j h x s 1| := by
    have hy : |G 1| ≤ U*|gaugeRate A j h x s 1| :=
      hj.toY.gauge_bound _ h0' _ hs 1 (.inr (.inl rfl))
    have hh := hb.trans (mul_le_mul_of_nonneg_left hy hC.le)
    by_contra! ho
    linarith only [hh,mul_le_mul_of_nonneg_left ho.le k.width]
  obtain ⟨a,θ,ha⟩ := branch_exists B (n*W)
  have hθ := (ha.step k.enough).1
  refine ⟨a,θ,ha,hθ,?_⟩
  intro d hd hd'
  have hd0 := pos_of_mul_pos_right ((mul_pos hθ hH).trans_le hd') hC.le
  have hsign : |σ*d| = d := by
    rw [abs_mul,abs_of_pos hd0,← Real.sqrt_sq_eq_abs,sq,ht.sign,Real.sqrt_one,one_mul]
  have slot := rescale_signed F l.1 x j h t z u e m y p σ d f ψ
    hd0 (step_short ha k.enough hH hd) hm hψ
  exact hj.full_comparison hm.2.2.2.2.1 slot hc hr k hβ hR hσ ha
    (hsign.le.trans hd) (hsign.symm ▸ hd')

#print axioms OnJetSlot.comparison
end PaperII.RYChart.Swap
end

/-! II1228–1273. Evaluate the normalized physical block and shift on the
same original-b time grid, without assuming exact arithmetic times. -/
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

open PaperI.SamplingScaling PaperII.RAChart

theorem kind_of_branch {B u a θ : ℝ} (ha : Branch B u a θ) :
    ∃ m : Model, Kind m a := by
  rcases ha with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨.Cd,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨.Md,.inl ⟨rfl,rfl⟩⟩

def linearSamples (m : Model) (g : Row → ℝ → Row) (T : ℕ → ℝ) (i : Fin m.m) :=
  physicalLinear (fun p => g p (T i.val))

def shiftSamples (m : Model) (g : Row → ℝ → Row) (T : ℕ → ℝ) (i : Fin m.m) :=
  physicalShift (fun p => g p (T i.val))

theorem grid_close {a X Y Z B : ℝ} {m : Model} {T : ℕ → ℝ} (hm : Kind m a)
    (hv : ∀ (p : Row) (s : ℝ), s ∈ Icc 0 4 →
      ‖normalized A j h x f ψ δ X Y Z p s-model a s p‖ ≤ 4194304*(1/B^4)*‖p‖)
    (hT : TimeGrid ε T) (hsmall : 8388608*(1/B^4) ≤ ε) :
    let g := swPath A j h x f ψ δ
    FullClose m ε
      (fun i => conjugateLinear (invScale X Y Z) (linearSamples m g T i))
      (fun i => conjugateShift (invScale X Y Z) (shiftSamples m g T i)) := by
  intro g
  have h4 : m.m ≤ 4 := by cases m <;> decide
  have hw (i : Fin m.m) := hT.2 i.val (by omega)
  have he := physical_close hm hv (fun i => T i.val) (fun i => (hw i).1) (fun i => (hw i).2)
  have hl : 4194304*(1/B^4)+8*(ε/4096) ≤ ε := by
    linarith only [hsmall,show 0 ≤ 1/B^4 by positivity]
  exact ⟨fun i l k => (he.1 i l k).trans hl,fun i l => (he.2 i l).trans hl⟩

#print axioms kind_of_branch
#print axioms grid_close
end PaperII.RYChart.Swap
end

/-! II1228–1273. Match the complete physical row computation, including both
off-triangular entries, with the affine changes used on coefficients. -/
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

open PaperII.RAChart

theorem linear_identity (r₀ r : ℝ) (g : Gp) :
    physicalLinear (full r₀ r g) = fullLinear r₀ r g := by
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [physicalLinear,basisRow,fullLinear,full,image] <;> ring_nf
  simp

theorem shift_identity (r₀ r : ℝ) (g : Gp) :
    physicalShift (full r₀ r g) = fullShift r₀ g := by
  funext i
  fin_cases i <;> simp [physicalShift,basisRow,fullShift,full,image]
  ring

theorem samples_identity (m : Model) (T : ℕ → ℝ) :
    let F := fun s => gaugeRate A j h x (ψ (δ*s))
    let r := fun s => F s 3/F s 1
    let g := yPath A j h x f ψ δ
    let G := swPath A j h x f ψ δ
    linearSamples m G T = (fun i => fullLinear (r 0) (r (T i.val)) (g (T i.val))) ∧
      shiftSamples m G T = (fun i => fullShift (r 0) (g (T i.val))) := by
  intro F r g G
  exact ⟨funext (fun i => linear_identity (r 0) (r (T i.val)) (g (T i.val))),
    funext (fun i => shift_identity (r 0) (r (T i.val)) (g (T i.val)))⟩

#print axioms linear_identity
#print axioms shift_identity
#print axioms samples_identity
end PaperII.RYChart.Swap
end
