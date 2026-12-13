import PaperILean.CorridorBandMaterialization
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The analytic open pieces acquire finite endpoint limits and genuine
coframe arcs in the original outer domain. -/

namespace PaperI.CorridorBands

open Set Filter MeasureTheory
open scoped Topology ENNReal
open PaperI.BoundedCharacteristic
open Classical

noncomputable section

abbrev OneDerivativeSign (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  (∀ z ∈ s, 0 ≤ deriv f z) ∨ (∀ z ∈ s, deriv f z ≤ 0)

theorem oneDerivativeSign_of_polarity {f : ℝ → ℝ} {s : Set ℝ} (sign : Bool)
    (h : ∀ z ∈ s, if sign then 0 ≤ deriv f z else deriv f z < 0) : OneDerivativeSign f s := by
  cases sign
  · exact Or.inr fun z hz => (h z hz).le
  · exact Or.inl h

private theorem analyticOnNhd_deriv_sign_mono {f : ℝ → ℝ} {a b : ℝ}
    (h : AnalyticOnNhd ℝ f (Ioo a b)) (hs : OneDerivativeSign f (Ioo a b)) :
    MonotoneOn f (Ioo a b) ∨ AntitoneOn f (Ioo a b) := by
  have hd : DifferentiableOn ℝ f (interior (Ioo a b)) := by
    rw [isOpen_Ioo.interior_eq]
    exact fun z hz => (h z hz).differentiableAt.differentiableWithinAt
  rcases hs with hs | hs
  · exact Or.inl (monotoneOn_of_deriv_nonneg (convex_Ioo _ _) h.continuousOn hd
      (fun z hz => hs z (interior_subset hz)))
  · exact Or.inr (antitoneOn_of_deriv_nonpos (convex_Ioo _ _) h.continuousOn hd
      (fun z hz => hs z (interior_subset hz)))

structure ClosedSide (a b T : ℝ) (f : ℝ → ℝ) where
  extend : ℝ → ℝ
  agrees : EqOn extend f (Ioo a b)
  continuous : ContinuousOn extend (Icc a b)
  bounded : ∀ z ∈ Icc a b, |extend z| ≤ T
  derivative : ∀ z ∈ Ioo a b, HasDerivAt extend (deriv f z) z
  sign : OneDerivativeSign extend (Ioo a b)

theorem analyticClosedSide {f : ℝ → ℝ} {a b T : ℝ} (hab : a < b)
    (h : AnalyticOnNhd ℝ f (Ioo a b)) (hs : OneDerivativeSign f (Ioo a b))
    (hb : ∀ z ∈ Ioo a b, |f z| ≤ T) : Nonempty (ClosedSide a b T f) := by
  let e := extendFrom (Ioo a b) f
  have he : EqOn e f (Ioo a b) := fun z hz => extendFrom_extends h.continuousOn z hz
  have hc : ContinuousOn e (Icc a b) := extendFrom_Ioo_continuousOn_Icc_of_bounded_monotone
    hab h.continuousOn hb (analyticOnNhd_deriv_sign_mono h hs)
  have hd : ∀ z ∈ Ioo a b, HasDerivAt e (deriv f z) z := fun z hz =>
    interval_derivative_realize_of_extension he hz (h z hz).differentiableAt.hasDerivAt
  refine ⟨⟨e,he,hc,?_,hd,?_⟩⟩
  · have hm : MapsTo e (Ioo a b) (Icc (-T) T) := fun z hz =>
      abs_le.mp ((he hz).symm ▸ hb z hz)
    have hclose := hm.closure_of_continuousOn (by rwa [closure_Ioo hab.ne])
    rw [closure_Ioo hab.ne,isClosed_Icc.closure_eq] at hclose
    exact fun z hz => abs_le.mpr (hclose hz)
  · rcases hs with hs | hs
    · exact Or.inl fun z hz => (hd z hz).deriv.symm ▸ hs z hz
    · exact Or.inr fun z hz => (hd z hz).deriv.symm ▸ hs z hz

theorem graphArc_eq_image {a b : ℝ} {f : ℝ → ℝ} :
    graphArc a b f = corridorSide a f '' Ioo 0 (b-a) := by
  ext p
  constructor
  · rintro ⟨hz,hy⟩
    have he : a+(p.2-a)=p.2 := by ring
    exact ⟨p.2-a,⟨by linarith [hz.1],by linarith [hz.2]⟩,
      Prod.ext (by change f (a+(p.2-a)) = p.1; rw [he,← hy]) he⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨show a+t ∈ Ioo a b from ⟨by linarith [ht.1],by linarith [ht.2]⟩,rfl⟩

theorem horizontalArc_eq_image {z l r : ℝ} :
    horizontalArc z l r = corridorEnd z l '' Ioo 0 (r-l) := by
  ext p
  constructor
  · rintro ⟨hz,hy⟩
    exact ⟨p.1-l,⟨by linarith [hy.1],by linarith [hy.2]⟩,
      Prod.ext (by change l+(p.1-l)=p.1; ring) hz.symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨rfl,⟨by change l<l+t; linarith [ht.1],by change l+t<r; linarith [ht.2]⟩⟩

structure ActualBandArc (C E : Set Plane) (d : Plane → ℝ) where
  path : ℝ → Plane
  duration : ℝ
  time_pos : 0 < duration
  piece : C = path '' Ioo 0 duration
  outer : MapsTo path (Icc 0 duration) E
  ac : ACPath path duration
  integrable : IntervalIntegrable (coframeSpeed d path) volume 0 duration

theorem ActualBandArc.packing {ι : Type} [DecidableEq ι] {C E : Set Plane} {d : Plane → ℝ}
    (h : ActualBandArc C E d) {center : ι → Plane} {L : Finset ι} {ρ K : ℝ}
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hcenter : ∀ i ∈ L, center i ∈ C)
    (hlocal : ∀ i ∈ L, ((L.filter fun j => IntrinsicReach E d (center i) (center j) (4*ρ)).card : ℝ) ≤ K) :
    (L.card : ℝ) ≤ K * (1 + coframeLength d h.path h.duration / ρ) := by
  apply arc_label_count hρ hK h.ac h.outer h.integrable h.time_pos.le ?_ hlocal
  intro i hi
  have hh := hcenter i hi
  rw [h.piece] at hh
  exact image_mono Ioo_subset_Icc_self hh

private theorem graphArc_coframe_integrable {a b : ℝ} {f : ℝ → ℝ} {E : Set Plane} {d : Plane → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ z ∈ Ioo a b, HasDerivAt f (deriv f z) z)
    (hI : IntervalIntegrable (deriv f) volume a b) (hc : ContinuousOn d E)
    (hE : MapsTo (corridorSide a f) (Icc 0 (b-a)) E) :
    IntervalIntegrable (coframeSpeed d (corridorSide a f)) volume 0 (b-a) := by
  have h₂ : 0 ≤ b-a := sub_nonneg.mpr hab.le
  have htrans : MapsTo (fun t : ℝ => a+t) (Icc 0 (b-a)) (Icc a b) := by
    intro t ht
    change a+t ∈ Icc a b
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hc₂ : ContinuousOn (fun t : ℝ => a+t) (Icc 0 (b-a)) :=
    (continuous_const.add continuous_id).continuousOn
  have hγ : ContinuousOn (corridorSide a f) (Icc 0 (b-a)) :=
    (hf.comp hc₂ htrans).prodMk hc₂
  have hfield : IntervalIntegrable (fun t => d (corridorSide a f t)) volume 0 (b-a) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h₂]; exact hc.comp hγ hE)
  have hI' : IntervalIntegrable (fun t => deriv f (a+t)) volume 0 (b-a) := by
    convert hI.comp_add_left a using 1
    all_goals ring
  have hEq : coframeSpeed d (corridorSide a f) =ᵐ[volume.restrict (uIoc 0 (b-a))]
      (fun t => |deriv f (a+t)-d (corridorSide a f t)|+1) := by
    change ∀ᵐ t ∂volume.restrict (uIoc 0 (b-a)), _
    rw [uIoc_of_le h₂,← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun t ht => by simp [coframeSpeed,(corridorSide_deriv hd ht).deriv]
  have hone : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (b-a) :=
    continuous_const.intervalIntegrable _ _
  have hA := (hI'.sub hfield).abs.add hone
  rw [intervalIntegrable_iff] at hA ⊢
  exact hA.congr hEq.symm

theorem actualGraphArc {a b T : ℝ} {f : ℝ → ℝ} {E A : Set Plane} {d : Plane → ℝ}
    (hab : a < b) (h : AnalyticOnNhd ℝ f (Ioo a b)) (hs : OneDerivativeSign f (Ioo a b))
    (hb : ∀ z ∈ Ioo a b, |f z| ≤ T) (hA : graphArc a b f ⊆ A)
    (hAE : closure A ⊆ E) (hd : ContinuousOn d E) : Nonempty (ActualBandArc (graphArc a b f) E d) := by
  obtain ⟨F⟩ := analyticClosedSide hab h hs hb
  have he : graphArc a b f = graphArc a b F.extend := by
    ext p
    constructor <;> rintro ⟨hz,hy⟩
    · exact ⟨hz,hy.trans (F.agrees hz).symm⟩
    · exact ⟨hz,hy.trans (F.agrees hz)⟩
  have hpos : 0 < b-a := sub_pos.mpr hab
  have hγ : ContinuousOn (corridorSide a F.extend) (Icc 0 (b-a)) := by
    have h₂ : ContinuousOn (fun t : ℝ => a+t) (Icc 0 (b-a)) :=
      (continuous_const.add continuous_id).continuousOn
    have h₃ : MapsTo (fun t : ℝ => a+t) (Icc 0 (b-a)) (Icc a b) := by
      intro t ht
      change a+t ∈ Icc a b
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact (F.continuous.comp h₂ h₃).prodMk h₂
  have hcl : closure (Ioo (0:ℝ) (b-a)) = Icc 0 (b-a) := closure_Ioo hpos.ne
  have hmaps : MapsTo (corridorSide a F.extend) (Ioo 0 (b-a)) A := by
    have hsub := hA
    rw [he,graphArc_eq_image] at hsub
    exact fun t ht => hsub (mem_image_of_mem _ ht)
  have houter : MapsTo (corridorSide a F.extend) (Icc 0 (b-a)) E := by
    have hclos := hmaps.closure_of_continuousOn (hcl.symm ▸ hγ)
    rw [hcl] at hclos
    exact fun t ht => hAE (hclos ht)
  have hD (z : ℝ) (hz : z ∈ Ioo a b) : HasDerivAt F.extend (deriv F.extend z) z :=
    (F.derivative z hz).deriv.symm ▸ F.derivative z hz
  have hi := intervalIntegrable_deriv_of_one_sign hab.le F.continuous hD F.sign
  refine ⟨⟨corridorSide a F.extend,b-a,hpos,he.trans graphArc_eq_image,houter,
    acPath_corridorSide hab.le F.continuous hD hi,graphArc_coframe_integrable hab F.continuous hD hi hd houter⟩⟩

theorem actualHorizontalArc {z l r : ℝ} {E A : Set Plane} {d : Plane → ℝ}
    (hlr : l < r) (hA : horizontalArc z l r ⊆ A) (hAE : closure A ⊆ E) :
    Nonempty (ActualBandArc (horizontalArc z l r) E d) := by
  have hpos := sub_pos.mpr hlr
  have hcl : closure (Ioo (0:ℝ) (r-l)) = Icc 0 (r-l) := closure_Ioo hpos.ne
  have hC : Continuous (corridorEnd z l) := (continuous_const.add continuous_id).prodMk continuous_const
  have hM : MapsTo (corridorEnd z l) (Ioo 0 (r-l)) A := fun t ht =>
    hA (horizontalArc_eq_image.symm ▸ mem_image_of_mem _ ht)
  have hout : MapsTo (corridorEnd z l) (Icc 0 (r-l)) E := by
    have hclos := hM.closure_of_continuousOn hC.continuousOn
    rw [hcl] at hclos
    exact fun t ht => hAE (hclos ht)
  refine ⟨⟨corridorEnd z l,r-l,hpos,horizontalArc_eq_image,hout,corridorEnd_acPath z l _,?_⟩⟩
  have hEq : coframeSpeed d (corridorEnd z l) = fun _ => 1 := funext (corridorEnd_coframeSpeed d z l)
  rw [hEq]
  exact continuous_const.intervalIntegrable _ _

end

end PaperI.CorridorBands
