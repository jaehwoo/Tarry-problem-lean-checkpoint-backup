import UpperCompRestore
import ThinNullPhysical

/-! I909, I922–924. Keep γ in the output and quantify the remaining
model coordinates jointly, including when several models have the same
anchor. All physical thresholds and the inner defect are variables. -/
noncomputable section
namespace PaperI.FullParentCore
open Set FirstOrder MvPolynomial
open scoped Matrix
attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

abbrev SeedParam := RQPhysicalParam ⊕ Unit

def seedHeight (s : SeedParam → ℝ) : ℝ := s (.inl (.inr (.inl 0)))

def InnerSeed {k : ℕ} (n : ℕ) (s : SeedParam → ℝ) (F : CoefficientSpace k)
    (g : Fin 6 → ℝ) (γ : ℝ) : Prop :=
  Sum.elim (s ∘ Sum.inl) (Sum.elim F g) ∈ rqPhysicalSet k ∧
  ∃ D : CoreModelDatum k, D.gamma = γ ∧ CoreOriginalInnerAt D F n (seedHeight s) (s (.inr ())) g

abbrev SeedCoords (k : ℕ) := (MonomialIndex k ⊕ SeedParam) ⊕ (Fin 6 ⊕ Unit)

theorem innerSeed_mem {k : ℕ} (n : ℕ) (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i)
    (H a : ℝ) (lo hi : Fin 3 → ℝ) (δ : ℝ) (F : CoefficientSpace k)
    (g : Fin 6 → ℝ) (γ : ℝ) :
    InnerSeed n (Sum.elim (rqPhysicalData d H a lo hi) (fun _ => δ)) F g γ ↔
      CoreInitialPhysical F 0 (coreRQPositiveFrame d hd) g H a lo hi ∧
      ∃ D : CoreModelDatum k, D.gamma = γ ∧ CoreOriginalInnerAt D F n H δ g :=
  and_congr (rqPhysicalSet_mem d hd H a lo hi F g) Iff.rfl

variable {α : Type} [Finite α] {k : ℕ}

omit [Finite α] in
theorem seedInv_definable (H b : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v | eval v b = 1 / eval v H} := by
  have h := ((realPolynomial_zero_definable H).inter (realPolynomial_zero_definable b)).union
    (realPolynomial_eq_definable (b*H) 1)
  convert h using 1
  ext v
  simp only [mem_setOf_eq,mem_union,mem_inter_iff,map_mul,map_one]
  by_cases hz : eval v H = 0
  · simp [hz]
  · simp only [hz,false_and,false_or,eq_div_iff hz]

theorem seedCondition_definable (n : ℕ) (D : ModelDatumIndex k → MvPolynomial α ℝ)
    (H : MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring
      {v | (modelDatumOfCoordinates (fun i => eval v (D i))).conditioned n (eval v H)} := by
  let l := rename (Sum.inl : α → α ⊕ Unit) (R:=ℝ)
  let b : MvPolynomial (α ⊕ Unit) ℝ := X (.inr ())
  let p := fun j : Fin 5 => l (D (.inr j))
  have hc := modelDatumCondition_definable n (fun i => l (D (.inl i))) (p 0) (p 1) (p 2) (p 3) (p 4) (l H) b
  convert realDefinable_exists ((seedInv_definable (l H) b).inter hc) using 1
  ext x
  simp only [mem_setOf_eq,mem_inter_iff,p,l,b,eval_X,eval_rename,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr]
  constructor
  · exact fun h => ⟨fun _ => 1 / eval x H,rfl,h⟩
  · rintro ⟨w,hw,h⟩
    rw [hw] at h
    exact h

omit [Finite α] in
theorem seedPivots_definable (n : ℕ) (J : MonomialIndex k → MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring
      {v | let G := fun i => eval v (J i)
           originalNormalPhase G (n+1) 0 ≠ 0 ∧ normalSecondForm G n 0 ![0,0,1] ![0,1,0] ≠ 0} := by
  let q (x : Fin 3 → ℝ) := fun i => (C (x i) : MvPolynomial α ℝ)
  have h := (realPolynomial_zero_definable (originalNormalValuePolynomial J (q 0) (n+1))).compl.inter
    (realPolynomial_zero_definable (originalNormalSecondPolynomial J (q 0)
      (q ![0,0,1]) (q ![0,1,0]) n)).compl
  simp only [originalNormalValuePolynomial_eval,originalNormalSecondPolynomial_eval,q,eval_C] at h
  exact h

theorem seedModel_definable (n : ℕ) (F : MonomialIndex k → MvPolynomial α ℝ)
    (g : Fin 6 → MvPolynomial α ℝ) (H δ : MvPolynomial α ℝ)
    (D : ModelDatumIndex k → MvPolynomial α ℝ) :
    (univ : Set ℝ).Definable Language.ring {v |
      CoreOriginalInnerAt (modelDatumOfCoordinates (fun i => eval v (D i)))
        (fun i => eval v (F i)) n (eval v H) (eval v δ) (fun i => eval v (g i))} := by
  let J := jointCoreFramePolynomial F g
  have h := (originalNullFrameRows_definable F g n).inter
    ((seedCondition_definable n D H).inter
      ((polynomial_coefficient_defect_definable J (fun i => D (.inl i)) δ).inter
        (seedPivots_definable n J)))
  simp only [J,jointCoreFramePolynomial_eval] at h
  exact h


theorem innerSeed_definable (k n : ℕ) :
    (univ : Set ℝ).Definable Language.ring {x : SeedCoords k → ℝ |
      InnerSeed n (fun i => x (.inl (.inr i))) (fun i => x (.inl (.inl i)))
        (fun i => x (.inr (.inl i))) (x (.inr (.inr ())))} := by
  let f : RQVariables k → SeedCoords k := Sum.elim
    (fun i => .inl (.inr (.inl i)))
    (Sum.elim (fun i => .inl (.inl i)) (fun i => .inr (.inl i)))
  let d := SeedCoords k ⊕ ModelDatumIndex k
  let x : SeedCoords k → MvPolynomial d ℝ := fun j => X (.inl j)
  let u : ModelDatumIndex k → MvPolynomial d ℝ := fun j => X (.inr j)
  have h := seedModel_definable n (fun i => x (.inl (.inl i))) (fun i => x (.inr (.inl i)))
    (x (.inl (.inr (.inl (.inr (.inl 0)))))) (x (.inl (.inr (.inr ())))) u
  have he := realPolynomial_eq_definable (u (.inr 2)) (x (.inr (.inr ())))
  convert ((rqPhysicalSet_definable k).preimage_comp f).inter
    (realDefinable_exists (he.inter h)) using 1
  ext v
  have hphys : v ∘ f =
      Sum.elim (fun i => v (.inl (.inr (.inl i))))
        (Sum.elim (fun i => v (.inl (.inl i))) (fun i => v (.inr (.inl i)))) := by
    funext i
    rcases i with (i|i|i) <;> rfl
  simp only [mem_setOf_eq,mem_inter_iff,mem_preimage,hphys,InnerSeed,seedHeight,
    u,x,eval_X,Sum.elim_inl,Sum.elim_inr]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨D,hγ,hD⟩
    refine ⟨modelDatumCoordinates D,?_,?_⟩
    · exact hγ
    · rw [← modelDatumOfCoordinates_modelDatumCoordinates D] at hD
      exact hD
  · rintro ⟨z,hγ,hz⟩
    exact ⟨modelDatumOfCoordinates z,hγ,hz⟩

#print axioms innerSeed_definable
end PaperI.FullParentCore
