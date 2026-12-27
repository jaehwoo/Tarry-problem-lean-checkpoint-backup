import VFrameCore
import VSampled

/-! II1106–1152. The identity block belongs to the original coefficient
window. The minor is taken on a separate tuple, whose initial block may
be polynomially large. No estimate on a minor is assumed here. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.VChart

theorem gram_at_identity (a : ℕ) :
    ∃ n : ℕ, ∀ P β : ℝ, 2 ≤ P → (n:ℝ) ≤ β →
    ∀ {r : ℕ} (h p : Tuple r), h 0 = 0 → ‖p 0‖ ≤ P^a →
      (∀ i : Fin r, RightMove (P^a) (h i.succ) (p i.succ)) → Gram P β h p := by
  obtain ⟨n,hn⟩ := moved_gram a
  refine ⟨n,?_⟩
  intro P β hP hβ r h p hzero hp hm
  apply hn P β hP hβ h p
  intro i
  refine Fin.cases ?_ hm i
  exact Or.inr ⟨p 0,by rw [hzero,zero_comp],hp⟩

def FrameWitness (d : Choice) (K f b a : ℕ) (A P H : ℝ) (Z : CoefficientSpace 5) : Prop :=
  ∃ (h : Tuple (d.row.cert.m - 1)) (p : Fin d.row.cert.m → Gp),
    Window (P^f) Z h ∧ h 0 = 0 ∧
    (∀ i : Fin (d.row.cert.m - 1),
      Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ) ∧ h i.succ 3 = d.q i) ∧
    Normal d.row K P A H d.V d.W p ∧
    ‖asTuple d.row.cert p 0‖ ≤ P^a ∧
    ∀ i : Fin (d.row.cert.m - 1),
      RightMove (P^a) (h i.succ) (asTuple d.row.cert p i.succ)

theorem sampled_of_frames (a : ℕ) :
    ∃ n : ℕ, ∀ {K f b : ℕ} {A t β P H : ℝ} {Z : CoefficientSpace 5} {d : Choice},
      2 ≤ P → (n:ℝ) ≤ β → FrameWitness d K f b a A P H Z →
      Sampled d K f b A t β P H Z := by
  obtain ⟨n,hn⟩ := gram_at_identity a
  refine ⟨n,?_⟩
  rintro K f b A t β P H Z d hP hβ ⟨h,p,hwin,hzero,hfit,hmin,hp,hm⟩
  refine ⟨h,p,hwin,?_,hfit,hmin,Or.inr (hn P β hP hβ h _ hzero hp hm)⟩
  rw [hzero,norm_zero]
  exact Real.rpow_nonneg (by linarith) _

def frameNodes {m : ℕ} (j : Gp) (x u : ℝ → Gp) (times : Fin m → ℝ) : Tuple m :=
  Fin.cases 0 (fun i => originalUpperRelativeFrame j (originalUpperAffineComp (x (times i)) (u (times i))))

theorem frames_of_section {d : Choice} {K f b a : ℕ} {A P H : ℝ} {Z : CoefficientSpace 5}
    (j : Gp) (x u : ℝ → Gp) {span speed err spacing σ : ℝ} (hs : σ*σ = 1)
    (hspan : 0 < span) (hspeed : 0 < speed) (herr : 0 ≤ err) (hspacing : err < spacing)
    (hroom : ((d.row.cert.m - 1 : ℕ):ℝ)*spacing + err ≤ speed*span)
    (hu : ∀ t ∈ Set.Icc 0 span, u t 3 = 0)
    (hq : ContinuousOn (fun t => σ*(x t 3 - j 3)) (Set.Icc 0 span))
    (hstart : |σ*(x 0 3 - j 3)| ≤ err)
    (hslope : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc 0 span → t ∈ Set.Icc 0 span → s ≤ t →
      speed*(t-s) ≤ σ*(x t 3 - j 3) - σ*(x s 3 - j 3))
    (hlevels : ∀ i, d.q i = σ*((i.val:ℝ)+1)*spacing)
    (hpath : ∀ times : Fin (d.row.cert.m - 1) → ℝ, StrictMono times →
      (∀ i, 0 < times i ∧ times i ≤ span ∧ frameNodes j x u times i.succ 3 = d.q i) →
      let h := frameNodes j x u times
      ∃ p : Fin d.row.cert.m → Gp,
        Window (P^f) Z h ∧
        (∀ i : Fin (d.row.cert.m - 1), Fits (P^b) (DBox H (max 1 d.u) d.W) (h i.succ)) ∧
        Normal d.row K P A H d.V d.W p ∧
        ‖asTuple d.row.cert p 0‖ ≤ P^a ∧
        ∀ i : Fin (d.row.cert.m - 1),
          RightMove (P^a) (h i.succ) (asTuple d.row.cert p i.succ)) :
    FrameWitness d K f b a A P H Z := by
  obtain ⟨times,hmono,he⟩ := section_levels (d.row.cert.m - 1) j x u hs hspan hspeed
    herr hspacing hroom hu hq hstart hslope
  have htimes (i : Fin (d.row.cert.m - 1)) :
      0 < times i ∧ times i ≤ span ∧ frameNodes j x u times i.succ 3 = d.q i := by
    refine ⟨(he i).1,(he i).2.1,?_⟩
    rw [hlevels]
    exact (he i).2.2
  obtain ⟨p,hw,hf,hp,hzero,hm⟩ := hpath times hmono htimes
  exact ⟨frameNodes j x u times,p,hw,rfl,fun i => ⟨hf i,(htimes i).2.2⟩,hp,hzero,hm⟩

def FrameCover (K f b e a : ℕ) (A P Q H : ℝ) (U : Set (CoefficientSpace 5)) : Prop :=
  ∃ (n m : ℕ) (d : Fin n → Choice) (tag : Fin n → Fin m),
    (m:ℝ) ≤ Q^e ∧
    (∀ i j, (d i).key = (d j).key → tag i = tag j → i = j) ∧
    (∀ i, (d i).row.regime (Q^e) H (d i).u (d i).w) ∧
    (∀ i, (d i).row = .mixedR ∨ (d i).row = .mixedSmall → (d i).w ≤ Q^e*H) ∧
    ∀ Z ∈ U, ∃ i, FrameWitness (d i) K f b a A P H Z

theorem cover_of_frames (a : ℕ) :
    ∃ n : ℕ, ∀ {K f b e : ℕ} {A t β P Q H : ℝ} {U : Set (CoefficientSpace 5)},
      2 ≤ P → (n:ℝ) ≤ β → FrameCover K f b e a A P Q H U →
      SamplingCover K f b e A t β P Q H U := by
  obtain ⟨n,hn⟩ := sampled_of_frames a
  refine ⟨n,?_⟩
  rintro K f b e A t β P Q H U hP hβ ⟨k,m,d,tag,hm,hu,hr,hw,hcov⟩
  refine ⟨k,m,d,tag,hm,hu,hr,hw,?_⟩
  intro Z hZ
  obtain ⟨i,hi⟩ := hcov Z hZ
  exact ⟨i,hn hP hβ hi⟩

#print axioms cover_of_frames
#print axioms gram_at_identity
#print axioms sampled_of_frames
#print axioms frames_of_section
end PaperII.VChart
