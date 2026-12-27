import FTransfer
import FCost
import FOrdered

/-! Both kinds of f-level net are built from boxes at prescribed levels. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.FChart

variable {P K t β C G N Q H B U v r : ℝ} {Y : Set (CoefficientSpace 4)} {k : Model → ℕ} {a : ℕ}

def Layout (P t C B N Q : ℝ) (D : ℝ → Gp → Prop) : Prop :=
  (∃ X V W : ℝ, 1 ≤ X ∧ 1 ≤ V ∧ 1 ≤ W ∧ W ≤ B*V ∧ W ≤ B*X ∧
    3*B^2 * (X^2*V/W) ≤ C*Q ∧ 162*(boxFactor B)^4 * (X^2*V^2*W) ≤ C*N ∧
    radius B ≤ P^t ∧ D = Box X V W B) ∨
  (∃ X Y Z : ℝ, 1 ≤ Z ∧ Y ≤ B*X ∧ Z ≤ B*Y ∧ 1 ≤ C*Q ∧
    orderedCost B * (X^3*Y/Z^2) ≤ C*N ∧ orderedRadius B ≤ P^t ∧ D = OrderedBox X Y Z B)

def Frames (k : Model → ℕ) (a : ℕ) (c : Model) (P K t C G N Q : ℝ)
    (Y : Set (CoefficientSpace 4)) : Prop :=
  0 < G ∧ 0 ≤ N ∧ 0 ≤ Q ∧
  ∃ (levels : Fin (c.m-1) → ℝ) (B : ℝ) (D : ℝ → Gp → Prop), 1 ≤ B ∧ Layout P t C B N Q D ∧
    ∀ J ∈ Y, ∃ (l : Gp) (h : Tuple (c.m-1)), Window K J h ∧ Comparison c (k c) a P (G/C) h ∧
      ‖l‖ ≤ B ∧ ‖h 0‖ ≤ B ∧
      ∀ i, ∃ x y, D (levels i) x ∧ ‖y‖ ≤ B ∧
        h i.succ = originalUpperAffineComp (originalUpperAffineComp l x) y

def Transport (k : Model → ℕ) (a : ℕ) (P β : ℝ) :=
  ∀ (c : Model) (Δ : ℝ) (p : Tuple (c.m-1)),
    Comparison c (k c) a P Δ p → Alternative 4 P Δ β p

theorem frames_cover (ht : Transport k a P β) {c : Model} (hf : Frames k a c P K t C G N Q Y) :
    SampleCover (c.m-1) P K t β C G N Q Y := by
  obtain ⟨hg,hn,hq,levels,B,D,hB,hd,hw⟩ := hf
  refine ⟨hg,hn,hq,?_⟩
  rcases hd with ⟨X,V,W,hx,hv,hu,h₁,h₂,h₃,h₄,hr,rfl⟩|⟨X,Z,L,hl,h₁,h₂,h₃,h₄,hr,rfl⟩
  · obtain ⟨S,n,nets,hs,hN,hnets,_,hfit⟩ := shared_net hx hv hu hB h₁ h₂ levels
    refine ⟨S,n,nets,hs.trans h₃,hN.trans h₄,hnets,?_⟩
    intro J hj
    obtain ⟨l,p,hwin,hcomp,hl,hp,hbox⟩ := hw J hj
    obtain ⟨s,hs,_,hh⟩ := hfit l hl
    have hrnd := hh p hp hbox
    refine ⟨s,hs,p,hwin,⟨hrnd.1.trans hr,?_⟩,ht _ _ _ hcomp⟩
    intro i
    obtain ⟨g,hg,u,hu,hb⟩ := hrnd.2 i
    exact ⟨g,hg,u,hu,hb.trans hr⟩
  · obtain ⟨n,net,hN,hnet,_,hfit⟩ := ordered_net hl hB h₁ h₂ levels
    refine ⟨{0},n,fun _ => net,by simpa only [Finset.card_singleton,Nat.cast_one] using h₃,
      hN.trans h₄,fun _ => hnet,?_⟩
    intro J hj
    obtain ⟨l,p,hwin,hcomp,hle,hp,hbox⟩ := hw J hj
    have hrnd := hfit l hle p hp hbox
    refine ⟨0,Finset.mem_singleton_self _,p,hwin,⟨hrnd.1.trans hr,?_⟩,ht _ _ _ hcomp⟩
    intro i
    obtain ⟨g,hg,u,hu,hb⟩ := hrnd.2 i
    exact ⟨g,hg,u,hu,hb.trans hr⟩

def Branch.Geometry (q : Branch) (k : Model → ℕ) (a : ℕ) (P K t C H U v r : ℝ) (Y : Set (CoefficientSpace 4)) : Prop :=
  match q with
  | .bounded => Frames k a .M5 P K t C (H^55) (H^2) (H^2) Y
  | .shortC => Frames k a .C5 P K t C (H^54*U^14) (H^2*U^3) (H^2) Y
  | .longC => Frames k a .C4 P K t C (H^35*U^35) (H*U^4) 1 Y
  | .paired => Frames k a .M5 P K t C (H^55) (H^2*v^2*U) (H^2*v/U) Y ∧
      Frames k a .P4 P K t C (H^35*v^31) (H^2*v^2*U) (H^2*v/U) Y
  | .shortP => Frames k a .P4 P K t C (H^35*v^31) (H^2*v^2*U) (H^2*v/U) Y
  | .longP => Frames k a .P4 P K t C (H^35*v^31) (H*v^2*U^2) 1 Y
  | .terminal => Frames k a .C4 P K t C (H^6*r^29*U^35) (r^3*U^4/H^2) 1 Y

theorem geometry_cover (ht : Transport k a P β) (q : Branch)
    (hf : q.Geometry k a P K t C H U v r Y) : q.Covers P K t β C H U v r Y := by
  cases q <;> simp only [Branch.Geometry,Branch.Covers] at hf ⊢
  · exact frames_cover ht hf
  · exact frames_cover ht hf
  · exact frames_cover ht hf
  · exact ⟨frames_cover ht hf.1,frames_cover ht hf.2⟩
  · exact frames_cover ht hf
  · exact frames_cover ht hf
  · exact frames_cover ht hf

def SectionCover (k : Model → ℕ) (a : ℕ) (P K t C H B M : ℝ)
    (Y : Set (CoefficientSpace 4)) : Prop :=
  ∃ (n : ℕ) (q : Fin n → Branch) (u w z : Fin n → ℝ)
    (V : Fin n → Set (CoefficientSpace 4)),
    (∀ i, (q i).Allowed H B (u i) (w i) (z i)) ∧
    (∀ i, (q i).Geometry k a P K t C H (u i) (w i) (z i) (V i)) ∧
    (∀ b, ((Finset.univ.filter fun i => (q i).key (u i) (w i) (z i) = b).card : ℝ) ≤ M) ∧
    Y ⊆ ⋃ i, V i

theorem small_D (a : ℕ) (f t : ℝ) :
    ∃ (k : Model → ℕ) (E : ℝ), (∀ c, Margin c (k c)) ∧ 0 ≤ E ∧
    ∀ {P K C H B M : ℝ} {Y : Set (CoefficientSpace 4)}, 2 ≤ P → 0 ≤ K → K ≤ P^f →
      1 ≤ C → 1 ≤ H → 1 ≤ B → 0 ≤ M → SectionCover k a P K t C H B M Y →
      coefficientMeasure 4 Y ≤ ENNReal.ofReal
        (2^31 * M * (P^E*C^6) * B^46 * H^(-(657:ℝ)/17)) := by
  obtain ⟨k,n,hk,hn⟩ := transfer a
  obtain ⟨E,hE,he⟩ := common_law f t n
  refine ⟨k,E,hk,hE,?_⟩
  rintro P K C H B M Y hP hK hL hC hH hB hM ⟨m,q,u,w,z,V,ha,hg,hm,hy⟩
  exact branch_union Finset.univ q u w z V he hP hK hL hC hH hB hM (fun i _ => ha i)
    (fun i _ => geometry_cover (hn P n hP le_rfl) _ (hg i)) hm (by simpa only
      [Finset.mem_univ,Set.iUnion_true] using hy)

#print axioms frames_cover
#print axioms geometry_cover
#print axioms small_D
end PaperII.FChart
