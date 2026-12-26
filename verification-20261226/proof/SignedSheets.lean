import FullRealized
import RateSigns
import MarkedKeys

/-! I909–927. Fixed families, full physical specializations and Borel
representatives for the given keys. The admissibility field requires
the original outer tests in every bin that realizes the parameters. -/
noncomputable section
namespace PaperI.Incidence
open Set FullParentCore FullParentCore.Planar BoundedCharacteristic GaussNull OriginalNets
open CommonNullAssignment ThinSource CollarH3
open PaperII.QuarticConnection (nullRate)
open scoped Classical ContDiff
variable {k m e b D B t N : ℕ} (S : SheetPlan k m)

def SheetPlan.specialize (t : ℕ) (d ℓ : Fin 3 → ℝ) (P : ℝ) (F : CoefficientSpace k) : Params k :=
  let H := P^S.L
  let a := H⁻¹
  parametersAt F ℓ H a (fun i => a*d i) (fun i => H*d i) (P^(S.K+(t+11)))⁻¹ (20*(1+P^5))

def SheetPlan.physical (c : S.Color) (p : Params k) (q : Plane) : Prop :=
  ∀ {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
    (X : BinDomain d ℓ labels P Λ fixed) (defect : ℕ) (F : CoefficientSpace k),
    p = S.specialize defect d ℓ P F →
    let H := P^S.L
    let a := H⁻¹
    let lo := fun i => a*d i
    let hi := fun i => H*d i
    let T := coreRQCoordinateCeiling P (d 0/4) (S.L+6)
    let Ws := coreSafeThresholds k X.frame H T (1+P^5) 1 a S.Cp lo hi
    let Wo := coreOuterEnlargement Ws (P^S.G)⁻¹ lo
    CoreOuterFrame F (m-1) 0 X.frame Wo H (tagFrame (S.colors.data F) c q)

def SheetPlan.family (c : S.Color) (hQE : PublishedRealSemialgebraicity) :
    OriginalNullFamily k Aux where
  core := side (centers S.colors c)
  outer := side (envelope S.colors c)
  root := tagField S.colors c 2
  slope := tagField S.colors c 3
  rate := fun p => nullRate (tagField S.colors c 3 p)
  retains := S.physical c
  rootGraph := tagGraph Aux S.colors c 2
  rateGraph := Planar.rateGraph S.colors c Aux
  core_format := (joint_signs S.colors c hQE).2.1
  outer_definable := envelope_definable S.colors c
  slope_format := tagField_format Aux S.colors c 3 hQE
  rate_definable := rateGraph_definable S.colors c Aux
  root_definable := tagGraph_definable Aux S.colors c 2
  cap_slope_definable := tagField_cap S.colors c 3 (envelope_definable S.colors c)
  joint_field_format := joint_rate S.colors c Aux _ (envelope_definable S.colors c) hQE
  root_exact := fun p => tagGraph_exact S.colors c 2 p _
  rate_exact := fun _ _ _ _ => Iff.rfl

theorem SheetPlan.family_read (c : S.Color) (hQE : PublishedRealSemialgebraicity) (p : Params k) :
    (S.family c hQE).A p = centers S.colors c p ∧
    (S.family c hQE).E p = envelope S.colors c p :=
  ⟨side_read _ p,side_read _ p⟩

theorem SheetPlan.check_outer (h : ∀ defect, ∃ N, S.Full e b D B defect N)
    (c : S.Color) (hQE : PublishedRealSemialgebraicity) :
    ∀ p q, q ∈ (S.family c hQE).E p → (S.family c hQE).retains p q := by
  intro p q hq d ℓ labels P Λ fixed X defect F he
  rw [(S.family_read c hQE p).2,he] at hq
  obtain ⟨_,hN⟩ := h defect
  obtain ⟨_,_,_,_,go⟩ := hN.2.2 (C:=0) X
  obtain ⟨Z,hZ,_,hglue⟩ := (go F).2
  obtain ⟨_,ho,htag,_⟩ := hglue c
  have hx := hZ.outer_frame c q (ho.subset hq)
  rw [← htag hq] at hx
  exact hx

theorem SheetPlan.covers_key (h : S.Full e b D B t N)
    {C : ℕ} {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
    (X : BinDomain d ℓ labels P Λ fixed) (F : CoefficientSpace k) (i : ↥labels)
    (w : ChartWitness e b D C B N P (normalizedState ℓ F (fixed i.val)))
    (hw : w.root.m = m) (hs : NullChartAt w.actual.graph 0 (P^b) ((P^e)⁻¹)) :
    ∃ c : S.Color, keyActive S.colors c (S.specialize t d ℓ P F) (fixed i.val) := by
  obtain ⟨_,_,_,_,go⟩ := h.2.2 (C:=C) X
  obtain ⟨hr,c,γ,hγ⟩ := (go F).1 i w hw hs
  exact ⟨c,w.nullLift,γ,hr,hγ⟩

theorem null_signed_families (hB : 2 ≤ B)
    (hIFT : PublishedQuantitativeHolomorphicImplicitFunction) (hCauchy : PublishedPolydiscCauchyEstimates)
    (hQE : PublishedRealSemialgebraicity) (hPlain : PublishedSemialgebraicHardtTriviality)
    (hCell : PublishedSemialgebraicCellDecomposition)
    (hHardt : PublishedCompatibleSemialgebraicHardtTriviality)
    (hPath : PublishedSemialgebraicPathConnectedness) :
    ∃ T : ∀ j : Orders k, SheetPlan k j.val,
      (∀ j (fixed : ℕ → Frame), Nonempty (KeySelection (T j).colors fixed)) ∧
      (∀ j (c : (T j).Color), let A := (T j).family c hQE
        HasPolynomialSignDescription A.core ∧ HasPolynomialSignDescription A.outer ∧
        HasPolynomialSignDescription A.rootGraph ∧ HasPolynomialSignDescription A.rateGraph ∧
        ∀ p q, q ∈ A.E p → A.retains p q) ∧
      ∀ defect R : ℕ, ∃ N : ℕ, R ≤ N ∧
        ∀ N' ≥ N, ∀ j, (T j).Full e b D B defect N' := by
  obtain ⟨T,hT⟩ := null_full_uniform (k:=k) (e:=e) (b:=b) (D:=D) hB hIFT hCauchy
    hQE hPlain hCell hHardt hPath
  refine ⟨T,fun j fixed => marked_keys _ fixed hQE hPlain,?_,hT⟩
  intro j c A
  refine ⟨A.core_format,hQE.finite_sign_description _ A.outer_definable,
    hQE.finite_sign_description _ A.root_definable,hQE.finite_sign_description _ A.rate_definable,?_⟩
  have h : ∀ defect, ∃ N, (T j).Full e b D B defect N := by
    intro defect
    obtain ⟨N,_,run⟩ := hT defect 0
    exact ⟨N,run N le_rfl j⟩
  exact (T j).check_outer h c hQE

#print axioms SheetPlan.covers_key
#print axioms null_signed_families
end PaperI.Incidence
