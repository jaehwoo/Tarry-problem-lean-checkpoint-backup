import SXYSComparison
import SXYSAssigned
import SXYAnchored
import SXYRank
import SXCompare

/-! The comparison fractions fit inside the actual trace. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}


theorem step_short {B a θ u H δ : ℝ} (ha : Branch B u a θ) (hB : 256 ≤ B)
    (hH : 0 < H) (hd : δ ≤ θ*H) :
    δ*4 ≤ H/2 := by
  have h1 : 1 ≤ B := by linarith
  have h9 : 8 ≤ B^9 := (by linarith : 8 ≤ B).trans (le_self_pow₀ h1 (by norm_num))
  have ht : θ ≤ 1/8 := (ha.step hB).2.trans (one_div_le_one_div_of_le (by norm_num) h9)
  linarith only [hd,mul_le_mul_of_nonneg_right ht hH.le]

#print axioms step_short
end PaperII.SYChart.Swap
end

/-! II1368–1405. The physical linear part and translation are obtained
from the first three homogeneous rows, before axis normalization. -/
noncomputable section
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperI.SamplingScaling PaperII.SAChart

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
end PaperII.SYChart.Swap
end

/-! II1368–1405. The four samples may differ from their nominal times.
Control all twelve entries at every sample by the same tolerance. -/
noncomputable section
open PaperII.SRChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperI.SamplingScaling PaperII.SAChart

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
end PaperII.SYChart.Swap
end

/-! II1368–1405. Physical linear and shift samples of the actual propagator
after signed diagonal conjugation satisfy the full matrix criterion. -/
noncomputable section
open PaperII.SRChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperI.SamplingScaling PaperII.SAChart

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
end PaperII.SYChart.Swap
end

/-! The branch, prepared suprema and signed clock are fixed before
choosing the comparison step. All spacings in the stated range are
permitted on the same prepared interval. -/
noncomputable section
open PaperII.SRChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

variable {B C : ℝ} {N m : ℕ} {F : Family b K M r N U} {l : F.Labels}
    {J : CoefficientSpace 6}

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
end PaperII.SYChart.Swap
end

/-! II1368–1405. Evaluate the normalized physical block and shift on the
same original-b time grid, without assuming exact arithmetic times. -/
noncomputable section
open PaperII.SRChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperI.SamplingScaling PaperII.SAChart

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
end PaperII.SYChart.Swap
end

/-! II1368–1405. Match the complete physical row computation, including both
off-triangular entries, with the affine changes used on coefficients. -/
noncomputable section
open PaperII.SRChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

open PaperII.SAChart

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
end PaperII.SYChart.Swap
end


/-! Keep signed coordinates. The near-unit comparisons in Axes
allow either sign of the three input rates and the signed step. -/
noncomputable section
open PaperII.SRChart
open PaperI PaperI.OriginalNets
open PaperII.SRChart (AxisBounds Model signed_threshold)
open PaperII.DChart (Span)
open scoped Classical
namespace PaperII.SYChart.Swap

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

end PaperII.SYChart.Swap
end

/-! I1658 and II1368–1405. The exact starred displacement may vanish
in the mixed branch. Positivity is used only for the cubic branch. -/
noncomputable section
open PaperII.SRChart
open PaperI PaperI.OriginalNets
open PaperII.SRChart (AxisBounds Model signed_threshold)
open PaperII.DChart (Span)
open scoped Classical
namespace PaperII.SYChart.Swap

variable {B C θ H W w β X Y Z f u m a : ℝ}

theorem Axes.signed (h : Axes B θ W m w β f u a X Y Z)
    (hB : 256 ≤ B) (hC : 1 ≤ C) (hc : C^3 ≤ B)
    (hH : 0 < H) (hW : 0 < W)
    (hw : |w| ≤ θ*H) (hw' : θ*H ≤ C*|w|)
    (hb : |β| ≤ C) (hb' : 1 ≤ C*|β|)
    (hg : Span C H f W) (hu : Span C H u m) (ha : Branch B (m*W) a θ) :
    (a=0 → AxisBounds (B^60) H X ∧ ∀ Δ : ℝ,
      Δ*2^150*(B^60)^700 ≤ H^175*W^24 → Δ*2^150 ≤ |Model.Md.factor X Y Z|) ∧
    (a=1 → 0 < m ∧ AxisBounds (B^60) (H*m*W) X ∧ ∀ Δ : ℝ,
      Δ*2^150*(B^60)^700 ≤ H^182*m^91*W^103 → Δ*2^150 ≤ |Model.Cd.factor X Y Z|) ∧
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

end PaperII.SYChart.Swap
end

/-! Apply the signed axis bounds at the actual anchor of the slot.
The time-dependent final shear is controlled throughout that slot. -/
noncomputable section
open PaperII.SRChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

variable {B C θ a : ℝ}


open PaperII.SRChart (Model AxisBounds)

theorem Conditioning.ratio_bound (k : Conditioning b K U C B)
    (hest : SlotEstimate A j h t x r U e I)
    (hb : ∀ y ∈ I, 1 ≤ C*|gaugeRate A j h x y 1|) (y : ℝ) (hy : y ∈ I) :
    |gaugeRate A j h x y 3 / gaugeRate A j h x y 1| ≤ B := by
  have hd := PaperII.SVChart.signed_rate_bound hest k.speed _ hy 3
  have hs : 1+5*(Wbound 6 b.1 K)^2 ≤ C :=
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
    (x : Base 6) (ψ : ℝ → ℝ) (δ B H W m a X Y Z : ℝ) : Prop :=
    (∀ s ∈ Icc (0:ℝ) 4, |gaugeRate A j h x (ψ (δ*s)) 3 / gaugeRate A j h x (ψ (δ*s)) 1| ≤ B) ∧
    (a=0 → AxisBounds (B^60) H X ∧ ∀ Δ : ℝ,
      Δ*2^150*(B^60)^700 ≤ H^175*W^24 → Δ*2^150 ≤ |Model.Md.factor X Y Z|) ∧
    (a=1 → 0 < m ∧ AxisBounds (B^60) (H*m*W) X ∧ ∀ Δ : ℝ,
      Δ*2^150*(B^60)^700 ≤ H^182*m^91*W^103 → Δ*2^150 ≤ |Model.Cd.factor X Y Z|) ∧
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

end PaperII.SYChart.Swap
end

/-! Both signed threshold estimates use the same loss. -/
noncomputable section
open PaperII.SRChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap
variable {r e : ℕ} {K M U : ℝ} {b : Five 6} {q : Fin 5 → ℝ}
    {A : Sheet b K M q} {j : Fin 6} {h : Fin (A.F j).C.count}
    {t : Fin ((A.T j h).n+1)} {x : Base 6} {z : Gp} {I : Set ℝ}
    {σ δ ε : ℝ} {f : ℝ → Gp} {ψ : ℝ → ℝ}

variable {B C θ a : ℝ}


open PaperII.SRChart (Model AxisBounds)

variable {H W m X Y Z : ℝ} {c : Model}

theorem Signed.threshold (hs : Signed A j h x ψ δ B H W m a X Y Z)
    (hkind : Kind c a) {Δ : ℝ} (hΔ : Δ*2^150*(B^60)^700 ≤ c.gain H m 1 W) :
    Δ*2^150 ≤ |c.factor X Y Z| := by
  rcases hkind with ⟨rfl,h₀⟩|⟨rfl,h₁⟩
  · exact (hs.2.1 h₀).2 Δ hΔ
  exact (hs.2.2.1 h₁).2.2 Δ hΔ

theorem Signed.factor_bound (hs : Signed A j h x ψ δ B H W m a X Y Z)
    (hkind : Kind c a) (hB : 0 < B) :
    c.gain H m 1 W ≤ B^42000 * |c.factor X Y Z| := by
  have hp : 0 < (B^60)^700 := by positivity
  let d := c.gain H m 1 W / (B^60)^700 / 2^150
  have he : d*2^150 = c.gain H m 1 W / (B^60)^700 := div_mul_cancel₀ _ (by norm_num)
  have hd := hs.threshold hkind (Δ:=d) (by rw [he,div_mul_cancel₀ _ hp.ne'])
  rw [he,div_le_iff₀ hp,← pow_mul,mul_comm] at hd
  exact hd

#print axioms Signed.threshold
#print axioms Signed.factor_bound

end PaperII.SYChart.Swap
end

noncomputable section
open PaperII.SRChart
open PaperI PaperI.OriginalNets PaperI.FixedNetCoefficientStage
open scoped Classical
namespace PaperII.SYChart.Swap

open PaperI.OriginalSamplingComparisons

open PaperII.SAChart
variable {B H W u a θ : ℝ} {m : Model}

/-- The two determinant gains have a common lower price on their
respective ranges, including the shared endpoint. -/
theorem common_gain (hh : 1 ≤ H) (hw : 1 ≤ W) (hB : 8 ≤ B) (_hcap : W ≤ B*H)
    (ha : Branch B (u*W) a θ) (hm : Kind m a) :
    H^173*W^9 ≤ m.gain H u 1 W := by
  rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Model.gain]
    exact mul_le_mul (pow_le_pow_right₀ hh (by decide)) (pow_le_pow_right₀ hw (by decide))
      (by positivity) (by positivity)
  rcases ha with ⟨_,_,hx⟩|⟨he,_⟩
  · have b1 : 1 ≤ B := by linarith
    have hbu : B ≤ u*W := (le_self_pow₀ b1 (by decide : (27:ℕ) ≠ 0)).trans hx
    have hu := b1.trans hbu
    calc
      _ ≤ H^182*W^12 := mul_le_mul (pow_le_pow_right₀ hh (by decide))
        (pow_le_pow_right₀ hw (by decide)) (by positivity) (by positivity)
      _ ≤ H^182*W^12*(u*W)^91 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu)
      _ = _ := by rw [Model.gain]; ring
  norm_num at he

theorem absorb_cost {G : ℝ} (hB : 8 ≤ B) (hg : 0 ≤ G) :
    G/B^48000 * B^997 * 2^150 * (B^60)^700 ≤ G := by
  have h : 1 ≤ B := by linarith
  have h0 : 0 < B := by linarith
  calc
    _ ≤ G/B^48000 * B^997 * B^150 * (B^60)^700 := by gcongr; linarith
    _ = G/B^48000 * B^(997+150+60*700) := by
      simp only [← pow_mul, pow_add, mul_assoc]
    _ ≤ G/B^48000 * B^48000 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h (by decide)) (by positivity)
    _ = G := div_mul_cancel₀ _ (by positivity)

#print axioms common_gain
#print axioms absorb_cost
end PaperII.SYChart.Swap
end


noncomputable section
open PaperII.SRChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap

open PaperI.SamplingScaling PaperII.SAChart
open scoped Classical

attribute [local irreducible] fullMinor
theorem readout : ∃ d : ℝ, 1 ≤ d ∧ ∀ (m : Model) {a B Δ : ℝ}
    (p : ℕ → Gp) (r : ℕ → ℝ) (r₀ : ℝ)
    (L : Fin m.m → Fin 3 → Fin 3 → ℝ) (b : Fin m.m → Fin 3 → ℝ),
    Kind m a → d ≤ B → (∀ i : Fin m.m, |r i.val| ≤ B) →
    L = (fun i => fullLinear r₀ (r i.val) (p i.val)) →
    b = (fun i => fullShift r₀ (p i.val)) →
    Δ*B^997 ≤ |(fullMinor m L b).det| →
    Minor 6 Δ (r:=3) (fun i => p i.val) := by
  obtain ⟨d,hd,h⟩ := transported
  refine ⟨d,hd,?_⟩
  intro m a B Δ p r r₀ L b ha hb hr hL hS hM
  have eq : swappedMinor m (fun i => p i.val) r₀ (fun i => r i.val) = fullMinor m L b := by
    rw [hL,hS]
    rfl
  have hx := @h m (fun i => p i.val) r₀ (fun i => r i.val) B Δ hb hr
  have he : Δ * B^997 ≤ |(swappedMinor m (fun i => p i.val) r₀ (fun i => r i.val)).det| := by
    rw [eq]
    exact hM
  specialize hx he
  rcases ha with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact hx

#print axioms readout
end PaperII.SYChart.Swap
end

/-! II1368–1405. Restore all corrections before comparing the original
gauge frames. No lower bound on the starred displacement is used in R. -/
noncomputable section
open PaperII.SRChart
open Set RegularIntervalPreparation PaperI PaperI.GlobalChart
open PaperI.ShellAssembly PaperI.RegularArcExpressions PaperI.RegularSectionDifferential
open PaperI.OriginalPiecePacking PaperI.OriginalNets PaperI.CorrectionMotion
open PaperI.RegularOrdinarySheets PaperI.RegularCorrectionPacking
open PaperI.RegularOriginalReadout
open PaperII.DChart (Rel rel_of_jet Span)
open PaperII.SVChart (ScaledSlot)
open PaperII.SFChart (firstRate)
namespace PaperII.SYChart.Swap

open PaperI.SamplingScaling PaperII.SAChart
open scoped Classical

theorem calibrated_minor (hTable : PaperII.SRChart.CorrectTable) :
    ∃ (k : ℕ) (d₀ : ℝ), 1 ≤ d₀ ∧ ∀ P : ℝ, 2 ≤ P →
    ∀ {K M : ℝ} {b : Five 6} {q : Fin 5 → ℝ} {A : Sheet b K M q}
      {j : Fin 6} {h : Fin (A.F j).C.count} {x : Base 6} {δ : ℝ} {f : ℝ → Gp}
      {ψ : ℝ → ℝ} {H W B u a θ X Y Z : ℝ} {m : Model} {T : ℕ → ℝ},
    1 ≤ H → 1 ≤ W → W ≤ B*H → 8 ≤ B → d₀ ≤ B → Branch B (u*W) a θ → Kind m a →
    Signed A j h x ψ δ B H W u a X Y Z → TimeGrid (P^k)⁻¹ T →
    let g := swPath A j h x f ψ δ
    FullClose m (P^k)⁻¹
      (fun i => conjugateLinear (invScale X Y Z) (linearSamples m g T i))
      (fun i => conjugateShift (invScale X Y Z) (shiftSamples m g T i)) →
    Minor 6 (H^173*W^9/B^48000) (r:=3) (fun i => yPath A j h x f ψ δ (T i.val)) := by
  obtain ⟨k,hk⟩ := uniform_sampling hTable
  obtain ⟨d₀,hd₀,hr⟩ := readout
  refine ⟨k,d₀,hd₀,?_⟩
  intro P hP K M b q A j h x δ f ψ H W B u a θ X Y Z m T hH hW hcap hB hd ha hm hs hT g hw
  let Δ := H^173*W^9/B^48000
  let v := fun s => gaugeRate A j h x (ψ (δ*s))
  let r := fun s => v s 3 / v s 1
  let p := fun i : ℕ => yPath A j h x f ψ δ (T i)
  have hi : m.m ≤ 4 := by cases m <;> decide
  have hbound (i : Fin m.m) : |r (T i.val)| ≤ B := hs.1 _ (hT.2 i.val (by omega)).1
  have hb : 1 ≤ B^60 := one_le_pow₀ (by linarith)
  have hc : Δ * B^997 * 2^150 * (B^60)^700 ≤ m.gain H u 1 W :=
    (absorb_cost hB (by positivity : 0 ≤ H^173*W^9)).trans (common_gain hH hW hB hcap ha hm)
  obtain ⟨U,hu,hx,hy,hz,hg⟩ :
      ∃ U : ℝ, 0 < U ∧ AxisBounds (B^60) (m.first H U W) X ∧
        AxisBounds (B^60) (m.middle H U W) Y ∧ AxisBounds (B^60) (m.third H 1 W) Z ∧
        m.gain H u 1 W = m.gain H U 1 W := by
    rcases hm with ⟨rfl,h₀⟩ | ⟨rfl,h₁⟩
    · exact ⟨1,zero_lt_one,(hs.2.1 h₀).1,hs.2.2.2.1,hs.2.2.2.2,rfl⟩
    exact ⟨u,(hs.2.2.1 h₁).1,(hs.2.2.1 h₁).2.1,hs.2.2.2.1,hs.2.2.2.2,rfl⟩
  have hd' := hk m P hP H U 1 W (B^60) X Y Z (Δ*B^997)
    (by linarith) hu zero_lt_one (by linarith) hb hx hy hz (hc.trans_eq hg)
    (linearSamples m g T) (shiftSamples m g T) hw
  have he := samples_identity (A:=A) (j:=j) (h:=h) (x:=x) (ψ:=ψ) (δ:=δ) (f:=f) m T
  exact @hr m a B Δ p (fun i => r (T i)) (r 0) (linearSamples m g T) (shiftSamples m g T)
    hm hd hbound he.1 he.2 hd'

#print axioms calibrated_minor
end PaperII.SYChart.Swap
end
