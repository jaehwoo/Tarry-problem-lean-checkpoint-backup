import DNormalize
import DBandTag
import DSheetTail

/-! At a long level only the geometric realization of the samples is
needed. Neither a volume estimate nor a minor lower bound is a hypothesis. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet PaperII.Quartic
namespace PaperII.DChart

structure Choice where
  row : Row
  u : ℝ
  w : ℝ
  q : Fin (row.cert.m - 1) → ℝ

def Choice.V (d : Choice) := d.row.band d.u d.w
def Choice.W (d : Choice) := max 1 d.w
def Choice.key (d : Choice) := bandKey d.row d.V d.W

def Gram {r : ℕ} (P β : ℝ) (h g : Tuple r) : Prop :=
  ∀ F : CoefficientSpace 4,
    P ^ (-β) * coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 4 (r+1) g F)^2 ≤
      coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 4 (r+1) h F)^2 ∧
    coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 4 (r+1) h F)^2 ≤
      P^β * coordinateL2Norm (OriginalSamplingComparisons.completeSampleMap 4 (r+1) g F)^2

def Sampled (d : Choice) (K f b : ℕ) (A t β P H : ℝ) (Z : CoefficientSpace 4) : Prop :=
  ∃ (h : Tuple (d.row.cert.m - 1)) (p : Fin d.row.cert.m → Gp),
    Window (P^f) Z h ∧ ‖h 0‖ ≤ P^t ∧
    (∀ i, Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ) ∧ h i.succ 3 = d.q i) ∧
    Normal d.row K P A H d.V d.W p ∧
    (h = asTuple d.row.cert p ∨ Gram P β h (asTuple d.row.cert p))

def SamplingCover (K f b e : ℕ) (A t β P Q H : ℝ) (U : Set (CoefficientSpace 4)) : Prop :=
  ∃ (n m : ℕ) (d : Fin n → Choice) (tag : Fin n → Fin m),
    (m:ℝ) ≤ Q^e ∧
    (∀ i j, (d i).key = (d j).key → tag i = tag j → i = j) ∧
    (∀ i, (d i).row.regime (Q^e) H (d i).u (d i).w) ∧
    (∀ i, (d i).row = .mixedR ∨ (d i).row = .mixedSmall → (d i).w ≤ Q^e*H) ∧
    ∀ Z ∈ U, ∃ i, Sampled (d i) K f b A t β P H Z

theorem sampling_to_sheets {K f b e : ℕ} {A t β P Q H : ℝ} {U : Set (CoefficientSpace 4)}
    (st : Stable K) (hP : 2 ≤ P) (hQ : P ≤ Q) (hA : 0 ≤ A)
    (he : 106*A + K ≤ (e:ℝ)) (hH : 0 < H)
    (hc : SamplingCover K f b e A t β P Q H U) :
    LongSheet f b e t β P Q H U := by
  obtain ⟨n,m,d,tag,hm,hu,hr,hw,hcov⟩ := hc
  have hq : 0 < Q := by linarith
  have hv (i) : 0 < (d i).V := zero_lt_one.trans_le ((d i).row.band_one (hr i))
  have hw' (i) : 0 < (d i).W := zero_lt_one.trans_le (le_max_left _ _)
  let s : Fin n → DSheet := fun i =>
    ⟨(d i).row,(d i).u,(d i).w,(d i).row.gain H (d i).V (d i).W / Q^e,
      div_pos (gain_pos _ hH (hv i) (hw' i)) (by positivity),(d i).q⟩
  refine ⟨n,s,?_,fun i _ => hr i,fun i _ => hw i,?_,sheet_multiplicity s tag hm hu⟩
  · intro Z hZ
    obtain ⟨i,h,p,hwin,h0,hfit,hp,heq⟩ := hcov Z hZ
    refine ⟨i,h,hwin,h0,hfit,?_⟩
    have hmin := normal_minor st _ hP hQ hA he hH (hv i) (hw' i) hp
    change OriginalNets.Alternative 4 P _ β h
    rcases heq with rfl|hg
    · exact Or.inl hmin
    · exact Or.inr ⟨_,hmin,hg⟩
  · intro i _
    change (d i).row.gain H (d i).V (d i).W ≤ Q^e *
      ((d i).row.gain H (d i).V (d i).W / Q^e)
    rw [mul_div_cancel₀ _ (by positivity : Q^e ≠ 0)]

#print axioms sampling_to_sheets
end PaperII.DChart
