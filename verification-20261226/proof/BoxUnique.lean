import RegularPlanar
import ThinGaussGlue

/-! I922–927. The center fixes the lift on a whole model box. The
agreement locus of two lifts is closed by separation and open by local
injectivity of the frame projection. This argument can cross level cuts. -/
noncomputable section
namespace PaperI.FullParentCore.Planar
open Set ThinSource BoundedCharacteristic

variable {k n : ℕ} {F : CoefficientSpace k} {R : ℝ}

theorem regular_projection (S : Palette k n) (F : CoefficientSpace k) (hn : 1 ≤ n) :
    IsLocallyInjective (fun g : (S.data F).regular => tangentPoint g.val) := by
  intro g
  obtain ⟨hr,hx,hm⟩ := (S.regular F _).mp g.property
  obtain ⟨U,ho,hg,hi⟩ := PaperI.Horizontal.regular_local hn hr hx hm
  refine ⟨Subtype.val ⁻¹' U,ho.preimage continuous_subtype_val,hg,?_⟩
  intro x hx' y hy' he
  exact Subtype.ext (hi ⟨hx',((S.regular F _).mp x.property).1⟩
    ⟨hy',((S.regular F _).mp y.property).1⟩ he)

/-- A common value determines the continuous regular section throughout
a preconnected planar set. The sections may take arbitrary values outside it. -/
theorem regular_section_eq (S : Palette k n) (hn : 1 ≤ n)
    {U : Set Plane} (hc : IsPreconnected U) {s t : Plane → Frame}
    (hs : ContinuousOn s U) (ht : ContinuousOn t U)
    (hsg : MapsTo s U (S.data F).regular) (htg : MapsTo t U (S.data F).regular)
    (hp : EqOn (tangentPoint ∘ s) (tangentPoint ∘ t) U)
    {p : Plane} (hu : p ∈ U) (he : s p = t p) : EqOn s t U := by
  letI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  let f := fun g : (S.data F).regular => tangentPoint g.val
  let u : U → (S.data F).regular := fun q => ⟨s q.val,hsg q.property⟩
  let v : U → (S.data F).regular := fun q => ⟨t q.val,htg q.property⟩
  have h₁ : Continuous u := hs.restrict.subtype_mk _
  have h₂ : Continuous v := ht.restrict.subtype_mk _
  have h : u = v := (T2Space.isSeparatedMap f).eq_of_comp_eq
    (regular_projection S F hn) h₁ h₂ (funext fun q => hp q.property)
    ⟨p,hu⟩ (Subtype.ext he)
  intro q hq
  exact congrArg Subtype.val (congrFun h ⟨q,hq⟩)

theorem Box.same_model (S : Palette k n) (B C : Box (S.data F) R)
    (hn : 1 ≤ n) (hR : 0 < R) (ha : B.anchor = C.anchor) (hg : B.gamma = C.gamma) :
    EqOn B.sectionAt C.sectionAt B.domain ∧ B.color = C.color := by
  have hdom : B.domain = C.domain := by unfold domain; rw [ha,hg]
  have hc : IsPreconnected B.domain := by
    simpa only [mem_univ,and_true,setOf_mem_eq] using
      carrier_slice B.anchor B.gamma R univ ordConnected_univ
  have ht : ContinuousOn C.sectionAt B.domain := hdom.symm ▸ C.continuous
  have hr : MapsTo C.sectionAt B.domain (S.data F).regular := hdom.symm ▸ C.regular
  have he : EqOn B.sectionAt C.sectionAt B.domain := by
    apply regular_section_eq S hn hc B.continuous ht B.regular hr _
      (center_mem B.anchor B.gamma hR)
    · rw [B.centered,ha,C.centered]
    · intro q hq
      exact (B.projects q hq).trans (C.projects q (hdom.subset hq)).symm
  refine ⟨he,?_⟩
  funext j
  have hl : B.levels j = C.levels j := by unfold levels; rw [hdom]
  by_cases h : (B.levels j).Nonempty
  · obtain ⟨q,hq⟩ := h
    rw [B.color_spec j hq,C.color_spec j (q:=q) (hl ▸ hq),he hq.1]
  · rw [(B.color_missed j).mpr h,(C.color_missed j).mpr (hl ▸ h)]

#print axioms regular_projection
#print axioms regular_section_eq
#print axioms Box.same_model
end PaperI.FullParentCore.Planar
