import PaperILean.CommonNullRoutes
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! The actual signed flux parameter and its inverse on the full open seed.
The scale is the integral over the original interval. -/

namespace PaperI.CommonNullAssignment

open Set Filter MeasureTheory
open scoped Topology ContDiff
open PaperI.BoundedCharacteristic PaperI.CorridorBands

noncomputable section

def fluxReadout (alpha : ℝ → ℝ) (a b : ℝ) (pos : Bool) (z : ℝ) : ℝ :=
  if pos then flux alpha a z else flux alpha z b

private theorem forward_flux_deriv {alpha : ℝ → ℝ} {a b z : ℝ}
    (hI : IntervalIntegrable alpha volume a b) (hc : ContinuousOn alpha (Ioo a b))
    (hz : z ∈ Ioo a b) : HasStrictDerivAt (flux alpha a) |alpha z| z := by
  have hCont := (hc.continuousAt (isOpen_Ioo.mem_nhds hz)).abs
  have hzI : IntervalIntegrable (fun z => |alpha z|) volume a z :=
    hI.abs.mono_set (by
      rw [uIcc_of_le hz.1.le,uIcc_of_le (hz.1.trans hz.2).le]
      exact Icc_subset_Icc_right hz.2.le)
  exact intervalIntegral.integral_hasStrictDerivAt_right hzI
    (hc.abs.stronglyMeasurableAtFilter isOpen_Ioo z hz) hCont

private theorem backward_flux_deriv {alpha : ℝ → ℝ} {a b z : ℝ}
    (hI : IntervalIntegrable alpha volume a b) (hc : ContinuousOn alpha (Ioo a b))
    (hz : z ∈ Ioo a b) : HasStrictDerivAt (fun x => flux alpha x b) (-|alpha z|) z := by
  have hCont := (hc.continuousAt (isOpen_Ioo.mem_nhds hz)).abs
  have hzI : IntervalIntegrable (fun z => |alpha z|) volume b z :=
    hI.abs.symm.mono_set (by
      rw [uIcc_comm b z,uIcc_comm b a,uIcc_of_le hz.2.le,uIcc_of_le (hz.1.trans hz.2).le]
      exact Icc_subset_Icc_left hz.1.le)
  have H := intervalIntegral.integral_hasStrictDerivAt_right hzI
    (hc.abs.stronglyMeasurableAtFilter isOpen_Ioo z hz) hCont
  convert H.neg using 1
  ext s
  exact intervalIntegral.integral_symm b s

private theorem fluxReadout_strict_derivative {alpha : ℝ → ℝ} {a b : ℝ} {positive : Bool}
    (hI : IntervalIntegrable alpha volume a b) (hc : ContinuousOn alpha (Ioo a b))
    (hsgn : ∀ z ∈ Ioo a b, residualSign (alpha z) positive) :
    ∀ z ∈ Ioo a b, HasStrictDerivAt (fluxReadout alpha a b positive) (alpha z) z := by
  intro z hz
  have hs := hsgn z hz
  cases positive
  · have ha : alpha z < 0 := hs
    simpa only [fluxReadout, Bool.false_eq_true, if_false, abs_of_neg ha, neg_neg] using
      backward_flux_deriv hI hc hz
  · have ha : 0 < alpha z := hs
    simpa only [fluxReadout, if_true, abs_of_pos ha] using forward_flux_deriv hI hc hz

theorem fluxReadout_derivative {alpha : ℝ → ℝ} {a b : ℝ} {positive : Bool}
    (hI : IntervalIntegrable alpha volume a b) (hc : ContinuousOn alpha (Ioo a b))
    (hsgn : ∀ z ∈ Ioo a b, residualSign (alpha z) positive) :
    ∀ z ∈ Ioo a b, HasDerivAt (fluxReadout alpha a b positive) (alpha z) z :=
  fun z hz => (fluxReadout_strict_derivative hI hc hsgn z hz).hasDerivAt

private theorem fluxReadout_continuous {alpha : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hI : IntervalIntegrable alpha volume a b) (positive : Bool) :
    ContinuousOn (fluxReadout alpha a b positive) (Icc a b) := by
  have hI' : IntegrableOn (fun z => |alpha z|) (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hI.abs
  cases positive
  · simpa only [fluxReadout,Bool.false_eq_true,if_false,flux,uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval_left hI'
  · simpa only [fluxReadout,if_true,flux,uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval hI'

private theorem fluxReadout_bijective {alpha : ℝ → ℝ} {a b : ℝ} {positive : Bool}
    (hab : a < b) (hI : IntervalIntegrable alpha volume a b)
    (hc : ContinuousOn alpha (Ioo a b))
    (hs : ∀ z ∈ Ioo a b, residualSign (alpha z) positive) :
    BijOn (fluxReadout alpha a b positive) (Ioo a b) (Ioo 0 (flux alpha a b)) := by
  let F := fluxReadout alpha a b positive
  have hF := fluxReadout_continuous hab.le hI positive
  have hd := fluxReadout_derivative hI hc hs
  cases positive
  · have hanti : StrictAntiOn F (Icc a b) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc a b) hF
      rw [interior_Icc]
      intro z hz
      exact (hd z hz).deriv.symm ▸ hs z hz
    have ha : F a = flux alpha a b := rfl
    have hb : F b = 0 := by simp [F,fluxReadout,flux]
    refine ⟨?_,hanti.injOn.mono Ioo_subset_Icc_self,?_⟩
    · simpa only [ha,hb] using hanti.mapsTo_Ioo
    · intro s hss
      obtain ⟨z,hz,hval⟩ := intermediate_value_Icc' hab.le hF (show s ∈ Icc (F b) (F a) by
        rw [ha,hb]; exact Ioo_subset_Icc_self hss)
      change F z = s at hval
      refine ⟨z,⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩,hval⟩
      · intro e
        rw [← e,ha] at hval
        exact (ne_of_lt hss.2) hval.symm
      · intro e
        rw [e,hb] at hval
        exact (ne_of_gt hss.1) hval.symm
  · have hmono : StrictMonoOn F (Icc a b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc a b) hF
      rw [interior_Icc]
      intro z hz
      exact (hd z hz).deriv.symm ▸ hs z hz
    have ha : F a = 0 := by simp [F,fluxReadout,flux]
    have hb : F b = flux alpha a b := rfl
    refine ⟨?_,hmono.injOn.mono Ioo_subset_Icc_self,?_⟩
    · simpa only [ha,hb] using hmono.mapsTo_Ioo
    · intro s hss
      obtain ⟨z,hz,hval⟩ := intermediate_value_Icc hab.le hF (show s ∈ Icc (F a) (F b) by
        rw [ha,hb]; exact Ioo_subset_Icc_self hss)
      change F z = s at hval
      refine ⟨z,⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩,hval⟩
      · intro e
        rw [← e,ha] at hval
        exact (ne_of_gt hss.1) hval.symm
      · intro e
        rw [e,hb] at hval
        exact (ne_of_lt hss.2) hval.symm

private theorem signed_flux_open {alpha : ℝ → ℝ} {a b : ℝ} {positive : Bool}
    (hI : IntervalIntegrable alpha volume a b) (hc : ContinuousOn alpha (Ioo a b))
    (hs : ∀ z ∈ Ioo a b, residualSign (alpha z) positive) :
    ∀ U : Set ℝ, IsOpen U → U ⊆ Ioo a b → IsOpen (fluxReadout alpha a b positive '' U) := by
  intro U hU hu
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro s ⟨z,hz,rfl⟩
  let F := fluxReadout alpha a b positive
  have hne : alpha z ≠ 0 := by
    have hr := hs z (hu hz)
    cases positive
    · exact (show alpha z < 0 from hr).ne
    · exact (show 0 < alpha z from hr).ne'
  have h := fluxReadout_strict_derivative hI hc hs z (hu hz)
  rw [← h.map_nhds_eq hne]
  exact Filter.image_mem_map (hU.mem_nhds hz)

def UnitFluxData (alpha : ℝ → ℝ) (a b : ℝ) (positive : Bool) :=
  {e : PartialHomeomorph ℝ ℝ // e.source = Ioo a b ∧ e.target = Ioo 0 (flux alpha a b) ∧
    (∀ z ∈ Ioo a b, e z = fluxReadout alpha a b positive z)}

theorem signed_flux_parameter {alpha : ℝ → ℝ} {a b : ℝ} {positive : Bool}
    (hab : a < b) (hI : IntervalIntegrable alpha volume a b)
    (hc : ContinuousOn alpha (Ioo a b))
    (hs : ∀ z ∈ Ioo a b, residualSign (alpha z) positive) :
    Nonempty (UnitFluxData alpha a b positive) := by
  let F := fluxReadout alpha a b positive
  have hBij := fluxReadout_bijective hab hI hc hs
  have hOpen := signed_flux_open hI hc hs
  let e := hBij.injOn.toPartialEquiv F (Ioo a b)
  have ht : e.target = Ioo 0 (flux alpha a b) := hBij.image_eq
  let g := PartialHomeomorph.ofContinuousOpenRestrict e
    (by exact (fluxReadout_continuous hab.le hI positive).mono Ioo_subset_Icc_self)
    (by
      intro V hV
      obtain ⟨U,hU,rfl⟩ := isOpen_induced_iff.mp hV
      have he : e.source.restrict e '' (Subtype.val ⁻¹' U : Set e.source) = F '' (U ∩ Ioo a b) := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact ⟨x.val,⟨hx,x.property⟩,rfl⟩
        · rintro ⟨x,hx,rfl⟩
          exact ⟨⟨x,hx.2⟩,hx.1,rfl⟩
      rw [he]
      exact hOpen _ (hU.inter isOpen_Ioo) inter_subset_right)
    isOpen_Ioo
  exact ⟨⟨g,rfl,ht,fun _ _ => rfl⟩⟩

theorem unit_flux_inverse_deriv {alpha : ℝ → ℝ} {a b : ℝ} {positive : Bool}
    (hI : IntervalIntegrable alpha volume a b) (hc : ContinuousOn alpha (Ioo a b))
    (hs : ∀ z ∈ Ioo a b, residualSign (alpha z) positive)
    (e : UnitFluxData alpha a b positive) {s : ℝ} (ht : s ∈ Ioo 0 (flux alpha a b)) :
    HasDerivAt e.val.symm (alpha (e.val.symm s))⁻¹ s := by
  have ht' : s ∈ e.val.target := by rw [e.property.2.1]; exact ht
  have hz' := e.val.map_target ht'
  have hz : e.val.symm s ∈ Ioo a b := by simpa only [e.property.1] using hz'
  have hn : alpha (e.val.symm s) ≠ 0 := by
    have h := hs _ hz
    have h' : 0 < alpha (e.val.symm s) ∨ alpha (e.val.symm s) < 0 := by
      rcases positive with _ | _
      · exact Or.inr h
      · exact Or.inl h
    exact h'.elim (fun k => k.ne') (fun k => k.ne)
  apply e.val.hasDerivAt_symm ht' hn
  exact (fluxReadout_derivative hI hc hs _ hz).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) (fun z hz => e.property.2.2 z hz))

end

end PaperI.CommonNullAssignment
