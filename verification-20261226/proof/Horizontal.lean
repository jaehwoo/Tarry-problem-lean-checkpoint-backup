import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.PathConnected

/-! Paper I, I906–927. On one fixed horizontal level, a scalar projection
locally injective on a Hausdorff lift is injective along any path. A local
homeomorphism to the line is injective on each connected component.
The parameter plane itself has no such interval-intersection property. -/
noncomputable section
namespace PaperI.Horizontal
open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] {p : X → ℝ} {x y z : X}

/-- Both lifts occur on a single continuous inverse section over a closed interval.
Closed intervals allow the image of a path to turn around at an endpoint. -/
def Joins (p : X → ℝ) (x y : X) : Prop :=
  ∃ (U : Set ℝ) (s : ℝ → X), IsClosed U ∧ IsPreconnected U ∧ ContinuousOn s U ∧
    (∀ a ∈ U, p (s a) = a) ∧ p x ∈ U ∧ s (p x) = x ∧ p y ∈ U ∧ s (p y) = y

theorem Joins.symm (h : Joins p x y) : Joins p y x := by
  obtain ⟨U,s,hU,hc,hs,hr,hx,hx',hy,hy'⟩ := h
  exact ⟨U,s,hU,hc,hs,hr,hy,hy',hx,hx'⟩

theorem Joins.unique (h : Joins p x y) (he : p x = p y) : x = y := by
  obtain ⟨_,s,_,_,_,_,_,hx,_,hy⟩ := h
  exact hx.symm.trans ((congrArg s he).trans hy)

/-- A compact injective patch has a continuous inverse on its entire image. -/
theorem joins_of_compact (hc : Continuous p) {K : Set X} (hK : IsCompact K)
    (hcon : IsPreconnected K) (hin : K.InjOn p) (hx : x ∈ K) (hy : y ∈ K) : Joins p x y := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := ⟨⟨x,hx⟩⟩
  let f := K.restrict p
  have hi : Function.Injective f := injOn_iff_injective.mp hin
  have emb := (hc.continuousOn.restrict (s := K)).isClosedEmbedding hi
  let g := Function.invFun f
  have left : Function.LeftInverse g f := Function.leftInverse_invFun hi
  have right : ∀ a ∈ p '' K, f (g a) = a := by
    rintro a ⟨b,hb,rfl⟩
    exact congrArg f (left ⟨b,hb⟩)
  have cg : ContinuousOn g (p '' K) := by
    apply emb.isEmbedding.continuousOn_iff.mpr
    exact continuousOn_id.congr (fun a ha => right a ha)
  exact ⟨p '' K,fun a => (g a).val,(hK.image hc).isClosed,hcon.image p hc.continuousOn,
    continuous_subtype_val.comp_continuousOn cg,right,mem_image_of_mem p hx,
    congrArg Subtype.val (left ⟨x,hx⟩),mem_image_of_mem p hy,
    congrArg Subtype.val (left ⟨y,hy⟩)⟩

theorem joins_near (hp : IsLocalHomeomorph p) (x : X) : ∀ᶠ y in 𝓝 x, Joins p x y := by
  obtain ⟨e,hx,rfl⟩ := hp x
  obtain ⟨l,u,hi,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds
    (e.open_target.mem_nhds (e.map_source hx))
  filter_upwards [e.open_source.mem_nhds hx,(e.continuousAt hx) hn] with y hy hy'
  exact ⟨Icc l u,e.symm,isClosed_Icc,isPreconnected_Icc,e.continuousOn_symm.mono hs,
    fun _ h => e.right_inv (hs h),hi,e.left_inv hx,hy',e.left_inv hy⟩

theorem joins_along_near (hc : Continuous p) (hl : IsLocallyInjective p)
    {g : ℝ → X} (hg : Continuous g) (a : ℝ) : ∀ᶠ b in 𝓝 a, Joins p (g a) (g b) := by
  obtain ⟨V,hV,ha,hj⟩ := hl (g a)
  obtain ⟨l,u,hi,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((hV.preimage hg).mem_nhds (show a ∈ g ⁻¹' V from ha))
  filter_upwards [hn] with b hb
  exact joins_of_compact hc (isCompact_Icc.image hg) (isPreconnected_Icc.image g hg.continuousOn)
    (hj.mono (image_subset_iff.mpr hs)) (mem_image_of_mem g hi) (mem_image_of_mem g hb)

variable [T2Space X]

theorem Joins.trans (h : Joins p x y) (h' : Joins p y z) (hl : IsLocallyInjective p) :
    Joins p x z := by
  classical
  obtain ⟨U,s,hU,hc,hs,hr,hx,hx',hy,hy'⟩ := h
  obtain ⟨V,t,hV,hc',ht,hr',hyV,hyV',hz,hz'⟩ := h'
  have hco : EqOn s t (U ∩ V) :=
    (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn hl
      (hc.ordConnected.inter hc'.ordConnected).isPreconnected
      (hs.mono inter_subset_left) (ht.mono inter_subset_right)
      (fun _ ha => (hr _ ha.1).trans (hr' _ ha.2).symm)
      (a:=p y) ⟨hy,hyV⟩ (hy'.trans hyV'.symm)
  let w : ℝ → X := fun a => if a ∈ U then s a else t a
  have hs' {a : ℝ} (ha : a ∈ U) : w a = s a := if_pos ha
  have ht' {a : ℝ} (ha : a ∈ V) : w a = t a := by
    by_cases hu : a ∈ U
    · exact (hs' hu).trans (hco ⟨hu,ha⟩)
    · exact if_neg hu
  refine ⟨U ∪ V,w,hU.union hV,IsPreconnected.union (p y) hy hyV hc hc',
    ContinuousOn.union_isClosed hU hV (hs.congr (fun _ h => hs' h))
      (ht.congr (fun _ h => ht' h)),?_,Or.inl hx,(hs' hx).trans hx',Or.inr hz,(ht' hz).trans hz'⟩
  rintro a (ha|ha)
  · rw [hs' ha, hr _ ha]
  · rw [ht' ha, hr' _ ha]

/-- Horizontal uniqueness for actual paths, even if the horizontal projection
is not known to be open. A continuous path can turn or pause arbitrarily often. -/
theorem eq_of_joined (hc : Continuous p) (hl : IsLocallyInjective p)
    (h : Joined x y) (he : p x = p y) : x = y := by
  obtain ⟨g⟩ := h
  have hj : Joins p (g.extend 0) (g.extend 1) :=
    isPreconnected_univ.induction₂ (fun a b => Joins p (g.extend a) (g.extend b))
      (fun a _ => (joins_along_near hc hl g.continuous_extend a).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂ hl) (fun _ _ _ _ h₁ => h₁.symm)
      (mem_univ 0) (mem_univ 1)
  rw [g.extend_zero, g.extend_one] at hj
  exact hj.unique he

theorem injOn_of_localHomeomorph (hp : IsLocalHomeomorph p)
    {S : Set X} (h : IsPreconnected S) : S.InjOn p := by
  intro x hx y hy he
  have hj : Joins p x y := h.induction₂ (Joins p)
    (fun a _ => (joins_near hp a).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂ hp.isLocallyInjective)
    (fun _ _ _ _ h₁ => h₁.symm) hx hy
  exact hj.unique he

theorem injOn (f : X → ℝ) (hc : Continuous f) (ho : IsOpenMap f)
    (hl : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U.InjOn f)
    {S : Set X} (h : IsPreconnected S) : S.InjOn f := by
  apply injOn_of_localHomeomorph _ h
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr ?_
  intro x
  obtain ⟨U,hU,hx,hi⟩ := hl x
  exact ⟨U,hU.mem_nhds hx, IsOpenEmbedding.of_continuous_injective_isOpenMap
    hc.continuousOn.restrict (injOn_iff_injective.mp hi) (ho.restrict hU)⟩

theorem horizontal_injective (hp : IsLocalHomeomorph p)
    (hx : ConnectedComponents.mk x = ConnectedComponents.mk y) (he : p x = p y) : x = y :=
  injOn_of_localHomeomorph hp isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp hx) mem_connectedComponent he

#print axioms Joins.symm
#print axioms Joins.unique
#print axioms joins_of_compact
#print axioms joins_near
#print axioms joins_along_near
#print axioms Joins.trans
#print axioms eq_of_joined
#print axioms injOn_of_localHomeomorph
#print axioms injOn
#print axioms horizontal_injective
end PaperI.Horizontal
