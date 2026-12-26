import CapCompare
import CapRates

/-! I909–924. Each projected center uses the exact model carrier of
one of its entries. The actual tangent frame, derivative estimates and
coframe buffer all belong to this carrier. -/
noncomputable section
namespace PaperI.Incidence
open Set FullParentCore FullParentCore.Planar BoundedCharacteristic GaussNull OriginalNets
open CommonNullAssignment ThinSource
open PaperII.QuarticConnection (tangentFrame)
open scoped Classical

variable {k m e b D B t N : ℕ} (S : SheetPlan k m) (h : S.Full e b D B t N)
  (c : S.Color) (hQE : PublishedRealSemialgebraicity)
  {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
  (X : BinDomain d ℓ labels P Λ fixed) (F : CoefficientSpace k)
  (q : Plane) (hq : q ∈ (S.family c hQE).A (S.specialize t d ℓ P F))

include h X hq in
theorem SheetPlan.capAvailable :
    let p := S.specialize t d ℓ P F
    let A := S.family c hQE
    Nonempty (ShortProjectionCaps.CertifiedBox P (P^(S.K+(t+11)))⁻¹ (P^5)
      (max (S.K+4) (S.L+8)) (capPower S.L) (A.E p) (A.slope p) (A.rate p)
      (tangentFrame (A.root p) (A.slope p)) q) := by
  intro p A
  obtain ⟨_,_,hs,_,go⟩ := h.2.2 (C:=0) X
  obtain ⟨Z,hZ,_,hc⟩ := (go F).2
  obtain ⟨ha,ho,ht,_⟩ := hc c
  have hcore : A.A p = core Z c := (S.family_read c hQE p).1.trans ha
  have hdom : A.E p = outer Z c := (S.family_read c hQE p).2.trans ho
  obtain ⟨i,hi,hy⟩ := hcore.subset hq
  have hh : (Z i).domain ⊆ outer Z c := fun _ hx => ⟨i,hi,hx⟩
  have hE : (Z i).domain ⊆ A.E p := hh.trans hdom.symm.subset
  have hd : EqOn (A.slope p) (slope Z (Z i).color) (Z i).domain := by
    rw [hi]
    intro x hx
    exact congrFun (ht (ho.symm.subset (hh hx))) 3
  have hframe : EqOn (tangentFrame (A.root p) (A.slope p)) (Z i).sectionAt (Z i).domain := by
    intro x hx
    have he := ho.symm.subset (hh hx)
    exact (tag_tangent S.colors c p he).symm.trans ((ht he).trans (on_box Z c hi hx))
  have hbuf := buffer_eqOn hd (hZ.localBuffer i)
  rw [← hZ.anchor i,hy] at hbuf
  have hR : 0 < 20*(1+P^5) := by
    have h0 := zero_lt_one.trans_le (one_le_two.trans X.base)
    positivity
  have hmem : q ∈ (Z i).domain := by
    rw [← hy]
    exact center_mem _ _ hR
  have hreg := S.capRegular h c hQE X F
  have hrate := S.capRates c hQE X.base hs.δ_nonneg hreg
  have hcomp := retained_compare X.base (hZ.anchor i) (hZ.model i)
  refine ⟨⟨(Z i).domain,carrier_open _ _ _,hE,hmem,hbuf,fun x hx => hrate x (hE hx),?_⟩⟩
  intro x hx y hy'
  unfold relativeFrameNorm
  rw [hframe hx,hframe hy']
  exact hcomp x hx y hy'

def SheetPlan.certified (S : SheetPlan k m) (h : S.Full e b D B t N)
    (c : S.Color) (hQE : PublishedRealSemialgebraicity)
    {d ℓ : Fin 3 → ℝ} {labels : Finset ℕ} {P Λ : ℝ} {fixed : ℕ → Gp}
    (X : BinDomain d ℓ labels P Λ fixed) (F : CoefficientSpace k)
    (q : Plane) (hq : q ∈ (S.family c hQE).A (S.specialize t d ℓ P F)) :
    let p := S.specialize t d ℓ P F
    let A := S.family c hQE
    ShortProjectionCaps.CertifiedBox P (P^(S.K+(t+11)))⁻¹ (P^5)
      (max (S.K+4) (S.L+8)) (capPower S.L) (A.E p) (A.slope p) (A.rate p)
      (tangentFrame (A.root p) (A.slope p)) q :=
  Classical.choice (S.capAvailable h c hQE X F q hq)

#print axioms SheetPlan.capAvailable
#print axioms SheetPlan.certified
end PaperI.Incidence
