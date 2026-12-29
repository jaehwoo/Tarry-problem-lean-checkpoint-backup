import HLVChartData
import DNetAnchor
import DNetMoment

section
/-! II1592–1632. Each sheet carries its own certificate. For a single fixed
allocation the union bound charges only the extra frames of that sheet. -/
noncomputable section
open PaperI PaperI.GlobalChart PaperI.OriginalNets PaperI.FollowLabel MeasureTheory
open PaperII.LVChart
namespace PaperII.ElevenD

structure FrameNet (m : ℕ) where
  Δ : ℝ
  pos : 0 < Δ
  N : ℕ
  net : Fin m → Finset Gp
  card : ∀ i, (net i).card ≤ N

variable {m : ℕ}

def FrameNet.covers (C : FrameNet m) (P K t β : ℝ) (J : CoefficientSpace 11) : Prop :=
  ∃ h : Tuple m, Window K J h ∧ Rounded C.net (P^t) h ∧
    OriginalNets.Alternative 11 P C.Δ β h

def FrameNet.cost (C : FrameNet m) (P E : ℝ) : ENNReal :=
  ENNReal.ofReal (P^E * C.Δ⁻¹) * (C.N : ENNReal)^m

structure DNet where
  row : Row
  frame : FrameNet (row.cert.m - 1)

def DNet.price (C : DNet) (P E : ℝ) : ℝ :=
  P^E * C.frame.Δ⁻¹ * (C.frame.N : ℝ)^(C.row.cert.m - 1)

variable {κ ρ ι : Type} {r N a b s : ℕ} {P Q K M W D E t β : ℝ}
    {F : ∀ z : Five 11, Family z K M r N W}

theorem DNet.price_nonneg (C : DNet) (hP : 0 < P) (E : ℝ) :
    0 ≤ C.price P E := by
  have := C.frame.pos
  unfold DNet.price
  positivity

theorem DNet.cost_eq (C : DNet) (hP : 0 < P) (E : ℝ) :
    C.frame.cost P E = ENNReal.ofReal (C.price P E) := by
  have := C.frame.pos
  rw [FrameNet.cost,DNet.price,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_mul (by positivity)]

private theorem enlarge_volume {A : Universal F D} {E' : ℝ} {m : ℕ} (hP : 1 ≤ P)
    (he : E ≤ E') (hv : Volume A P E t β m) : Volume A P E' t β m := by
  intro z Y Δ N' nets hd hn hw
  refine (hv z Y Δ N' nets hd hn hw).trans ?_
  apply mul_le_mul_of_nonneg_right _ (zero_le _)
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hP he) (by positivity))

theorem volume_common (f : ℕ) (t β : ℝ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ P : ℝ, 2 ≤ P →
    ∀ {r B : ℕ} {M U L : ℝ} {F : ∀ j : Five 11, Family j (P^f) M r B U} (A : Universal F L),
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → Volume A P E t β m := by
  obtain ⟨E₂,h₂,H₂⟩ := GlobalChart.volume 11 2 f t β
  obtain ⟨E₃,_,H₃⟩ := GlobalChart.volume 11 3 f t β
  obtain ⟨E₄,_,H₄⟩ := GlobalChart.volume 11 4 f t β
  refine ⟨max E₂ (max E₃ E₄),h₂.trans (le_max_left _ _),?_⟩
  intro P hP r B M U L F A m hlo hhi
  have ho : 1 ≤ P := by linarith
  interval_cases m
  · exact enlarge_volume ho (le_max_left _ _) (H₂ P hP A)
  · exact enlarge_volume ho ((le_max_left _ _).trans (le_max_right _ _)) (H₃ P hP A)
  · exact enlarge_volume ho ((le_max_right _ _).trans (le_max_right _ _)) (H₄ P hP A)

theorem d_union_of_volume {A : Universal F D}
    (hv : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → Volume A P E t β m) (hP : 0 < P)
    (ℓ : Fin 3 → ℝ) (g : Gp) (n : ℕ) (S : Finset ι) (C : ι → DNet)
    {U : Set (CoefficientSpace 11)} (hU : U ⊆ Fixed A ℓ g (some n))
    (hcov : ∀ J ∈ U, ∃ i ∈ S, (C i).frame.covers P K t β J) :
    coefficientMeasure 11 U ≤ ENNReal.ofReal (∑ i ∈ S, (C i).price P E) := by
  let V (i : ι) (x : Input 11) (_ : Piece F) := (C i).frame.covers P K t β (originalJ x)
  let B (i : ι) := GlobalChart.Event A g (V i)
  have hsub : U ⊆ ⋃ i ∈ S, B i := by
    intro J hJ
    obtain ⟨i,hS,hi⟩ := hcov J hJ
    obtain ⟨x,l,hg,hx,_,he⟩ := (fixed A ℓ g (some n)).2.1 (hU hJ)
    rw [he] at hi
    exact Set.mem_iUnion₂.mpr ⟨i,hS,x,l,hg,hx,hi,he⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (C i).price_nonneg hP E)]
  apply Finset.sum_le_sum
  intro i _
  rw [← DNet.cost_eq _ hP]
  have hm := (C i).row.cert.arities
  exact hv ((C i).row.cert.m - 1) (by omega) (by omega) g (V i)
    (C i).frame.Δ (C i).frame.N (C i).frame.net
    (C i).frame.pos (C i).frame.card (fun _ _ _ _ h => h)

#print axioms DNet.price_nonneg
#print axioms DNet.cost_eq
#print axioms volume_common
#print axioms d_union_of_volume
#print axioms enlarge_volume
end PaperII.ElevenD
end
end

section
/-! RQ coefficient events on the original labels of II1592–1632. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
open PaperII.LowDegrees PaperII.Anchors PaperII.CurveSection PaperII.ElevenD
open scoped Classical
namespace PaperII.LVChart

variable {κ ρ : Type} {r N : ℕ} {K M W D : ℝ} {F : ∀ z : Five 11, Family z K M r N W}

def phasePart (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop)
    (j : κ) (n : ℕ) : Set (CoefficientSpace 11) :=
  {Y | Y ∈ S ∧ sub Y j ∧ Y ∈ FollowLabel.phases A q ℓ g j (some n)}

def rqPart (A : Universal F D) (q : κ → ρ) (ℓ : ρ → Fin 3 → ℝ) (g : κ → Gp)
    (S : Set (CoefficientSpace 11)) (sub : CoefficientSpace 11 → κ → Prop)
    (j : κ) (n : ℕ) : Set (CoefficientSpace 11) :=
  FollowLabel.representative (ℓ (q j)) (g j) '' phasePart A q ℓ g S sub j n

end PaperII.LVChart
end
end
