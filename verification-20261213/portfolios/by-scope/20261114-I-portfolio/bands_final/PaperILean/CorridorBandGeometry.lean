import PaperILean.CorridorIntrinsicPacking
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The actual open corridor and its ordinary area and four boundary arcs. -/

namespace PaperI.CorridorBands

open Set MeasureTheory
open scoped ENNReal
open PaperI.BoundedCharacteristic

noncomputable section

def graphCorridor (a b : ℝ) (l r : ℝ → ℝ) : Set Plane :=
  {p | p.2 ∈ Ioo a b ∧ p.1 ∈ Ioo (l p.2) (r p.2)}

def closedGraphCorridor (a b : ℝ) (l r : ℝ → ℝ) : Set Plane :=
  {p | p.2 ∈ Icc a b ∧ p.1 ∈ Icc (l p.2) (r p.2)}

theorem graphCorridor_isOpen {a b : ℝ} {l r : ℝ → ℝ}
    (hl : ContinuousOn l (Ioo a b)) (hr : ContinuousOn r (Ioo a b)) :
    IsOpen (graphCorridor a b l r) := by
  let s : Set Plane := Prod.snd ⁻¹' Ioo a b
  have hs : IsOpen s := isOpen_Ioo.preimage continuous_snd
  have hm : MapsTo Prod.snd s (Ioo a b) := fun _ h => h
  have hleft : ContinuousOn (fun p : Plane => p.1 - l p.2) s :=
    continuous_fst.continuousOn.sub (hl.comp continuous_snd.continuousOn hm)
  have hright : ContinuousOn (fun p : Plane => r p.2 - p.1) s :=
    (hr.comp continuous_snd.continuousOn hm).sub continuous_fst.continuousOn
  have h := (hleft.isOpen_inter_preimage hs (isOpen_Ioi (a := (0 : ℝ)))).inter
    (hright.isOpen_inter_preimage hs (isOpen_Ioi (a := (0 : ℝ))))
  convert h using 1
  ext p
  simp only [graphCorridor,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Ioo,mem_Ioi,
    sub_pos,s]
  tauto

def graphCorridorInterpolation (l r : ℝ → ℝ) (p : Plane) : Plane :=
  ((1 - p.1) * l p.2 + p.1 * r p.2, p.2)

theorem closedGraphCorridor_eq_image {a b : ℝ} {l r : ℝ → ℝ}
    (hle : ∀ z ∈ Icc a b, l z ≤ r z) :
    closedGraphCorridor a b l r = graphCorridorInterpolation l r '' (Icc 0 1 ×ˢ Icc a b) := by
  ext p
  rcases p with ⟨y,z⟩
  constructor
  · rintro ⟨hz,hy⟩
    by_cases h : l z = r z
    · have hy' : y = l z := le_antisymm (h.symm ▸ hy.2) hy.1
      exact ⟨(0,z),⟨by norm_num,hz⟩,by simp [graphCorridorInterpolation,hy']⟩
    · have hpos : 0 < r z - l z := sub_pos.mpr (lt_of_le_of_ne (hle z hz) h)
      let t := (y - l z) / (r z - l z)
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hy.1) hpos.le,
          (div_le_one hpos).2 (sub_le_sub_right hy.2 _)⟩
      refine ⟨(t,z),⟨ht,hz⟩,Prod.ext ?_ rfl⟩
      simp only [graphCorridorInterpolation]
      have he : t * (r z - l z) = y - l z := div_mul_cancel₀ _ hpos.ne'
      linarith [show (1-t) * l z + t * r z = l z + t * (r z - l z) by ring]
  · rintro ⟨⟨t,z'⟩,⟨ht,hz⟩,he⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ht
    injection he with hy hzz
    change z' = z at hzz
    subst z'
    change ((1 - t) * l z + t * r z) = y at hy
    refine ⟨hz,?_⟩
    have hh := hle z hz
    exact ⟨by nlinarith [mul_nonneg ht'.1 (sub_nonneg.mpr hh)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr ht'.2) (sub_nonneg.mpr hh)]⟩

theorem graphCorridor_eq_image {a b : ℝ} {l r : ℝ → ℝ}
    (hlt : ∀ z ∈ Ioo a b, l z < r z) :
    graphCorridor a b l r = graphCorridorInterpolation l r '' (Ioo 0 1 ×ˢ Ioo a b) := by
  ext p
  rcases p with ⟨y,z⟩
  constructor
  · rintro ⟨hz,hy⟩
    have hpos : 0 < r z - l z := sub_pos.mpr (hlt z hz)
    let t := (y - l z) / (r z - l z)
    have ht : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (sub_pos.mpr hy.1) hpos,
        (div_lt_one hpos).2 (sub_lt_sub_right hy.2 _)⟩
    refine ⟨(t,z),⟨ht,hz⟩,Prod.ext ?_ rfl⟩
    simp only [graphCorridorInterpolation]
    have he : t * (r z - l z) = y - l z := div_mul_cancel₀ _ hpos.ne'
    linarith [show (1-t) * l z + t * r z = l z + t * (r z - l z) by ring]
  · rintro ⟨⟨t,z'⟩,⟨ht,hz⟩,he⟩
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ht
    injection he with hy hzz
    change z' = z at hzz
    subst z'
    change ((1 - t) * l z + t * r z) = y at hy
    refine ⟨hz,?_⟩
    have hh := hlt z hz
    exact ⟨by nlinarith [mul_pos ht'.1 (sub_pos.mpr hh)],
      by nlinarith [mul_pos (sub_pos.mpr ht'.2) (sub_pos.mpr hh)]⟩

theorem closure_graphCorridor {a b : ℝ} {l r : ℝ → ℝ} (hab : a < b)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hlt : ∀ z ∈ Ioo a b, l z < r z) (hle : ∀ z ∈ Icc a b, l z ≤ r z) :
    closure (graphCorridor a b l r) = closedGraphCorridor a b l r := by
  have hc : ContinuousOn (graphCorridorInterpolation l r) (Icc 0 1 ×ˢ Icc a b) := by
    have hs : MapsTo Prod.snd (Icc (0 : ℝ) 1 ×ˢ Icc a b) (Icc a b) := fun _ hp => hp.2
    have hL : ContinuousOn (fun p : Plane => l p.2) (Icc 0 1 ×ˢ Icc a b) :=
      hl.comp continuous_snd.continuousOn hs
    have hR : ContinuousOn (fun p : Plane => r p.2) (Icc 0 1 ×ˢ Icc a b) :=
      hr.comp continuous_snd.continuousOn hs
    exact (((continuous_const.continuousOn.sub continuous_fst.continuousOn).mul hL).add
      (continuous_fst.continuousOn.mul hR)).prodMk continuous_snd.continuousOn
  have hcl : closure (Ioo (0 : ℝ) 1 ×ˢ Ioo a b) = Icc 0 1 ×ˢ Icc a b := by
    rw [closure_prod_eq,closure_Ioo (by norm_num),closure_Ioo hab.ne]
  rw [graphCorridor_eq_image hlt,closedGraphCorridor_eq_image hle]
  have hclosed : IsClosed (graphCorridorInterpolation l r '' (Icc 0 1 ×ˢ Icc a b)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hc).isClosed
  apply Subset.antisymm
  · exact closure_minimal (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) hclosed
  rw [← hcl] at hc ⊢
  exact hc.image_closure

def corridorSide (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : Plane := (f (a + t),a + t)

def corridorEnd (z : ℝ) (l : ℝ) (t : ℝ) : Plane := (l + t,z)

theorem frontier_graphCorridor {a b : ℝ} {l r : ℝ → ℝ} (hab : a < b)
    (hl : ContinuousOn l (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hlt : ∀ z ∈ Ioo a b, l z < r z) (hle : ∀ z ∈ Icc a b, l z ≤ r z) :
    frontier (graphCorridor a b l r) =
      ((corridorSide a l '' Icc 0 (b-a) ∪ corridorSide a r '' Icc 0 (b-a)) ∪
        (corridorEnd a (l a) '' Icc 0 (r a-l a) ∪ corridorEnd b (l b) '' Icc 0 (r b-l b))) := by
  have hO := graphCorridor_isOpen (hl.mono Ioo_subset_Icc_self) (hr.mono Ioo_subset_Icc_self)
  rw [frontier,hO.interior_eq,closure_graphCorridor hab hl hr hlt hle]
  ext p
  rcases p with ⟨y,z⟩
  simp only [closedGraphCorridor,graphCorridor,mem_diff,mem_setOf_eq,mem_union,
    mem_image,mem_Icc,mem_Ioo,Prod.mk.injEq,corridorSide,corridorEnd]
  constructor
  · rintro ⟨⟨⟨haz,hzb⟩,⟨hly,hyr⟩⟩,hNot⟩
    have hz : 0 ≤ z-a ∧ z-a ≤ b-a := ⟨by linarith,by linarith⟩
    by_cases hza : z = a
    · subst z
      exact Or.inr (Or.inl ⟨y-l a,⟨by linarith,by linarith⟩,by ring,rfl⟩)
    by_cases hzz : z = b
    · subst z
      exact Or.inr (Or.inr ⟨y-l b,⟨by linarith,by linarith⟩,by ring,rfl⟩)
    have hz' : a+ (z-a) = z := by ring
    have hzI : a < z ∧ z < b := ⟨lt_of_le_of_ne haz (Ne.symm hza),lt_of_le_of_ne hzb hzz⟩
    have hy : l z = y ∨ r z = y := by
      by_cases hl : l z = y
      · exact Or.inl hl
      · by_cases hr : r z = y
        · exact Or.inr hr
        · exact (hNot ⟨hzI,lt_of_le_of_ne hly hl,lt_of_le_of_ne hyr (Ne.symm hr)⟩).elim
    exact Or.inl (hy.imp (fun hy => ⟨z-a,hz,by rw [hz',hy],hz'⟩)
      (fun hy => ⟨z-a,hz,by rw [hz',hy],hz'⟩))
  · have hzI (t : ℝ) (ht : 0 ≤ t ∧ t ≤ b-a) : a+t ∈ Icc a b :=
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rintro ((⟨t,ht,rfl,rfl⟩ | ⟨t,ht,rfl,rfl⟩) | (⟨t,ht,rfl,rfl⟩ | ⟨t,ht,rfl,rfl⟩))
    · exact ⟨⟨hzI t ht,le_rfl,hle _ (hzI t ht)⟩,fun H => (lt_irrefl _) H.2.1⟩
    · exact ⟨⟨hzI t ht,hle _ (hzI t ht),le_rfl⟩,fun H => (lt_irrefl _) H.2.2⟩
    · exact ⟨⟨⟨le_rfl,hab.le⟩,by linarith [ht.1],by linarith [ht.2]⟩,
        fun H => (lt_irrefl _) H.1.1⟩
    · exact ⟨⟨⟨hab.le,le_rfl⟩,by linarith [ht.1],by linarith [ht.2]⟩,
        fun H => (lt_irrefl _) H.1.2⟩

theorem graphCorridor_volume_bound {a b w₀ : ℝ} {l r : ℝ → ℝ} (hw₀ : 0 ≤ w₀)
    (hl : ContinuousOn l (Ioo a b)) (hr : ContinuousOn r (Ioo a b))
    (hw : ∀ z ∈ Ioo a b, r z - l z ≤ 4*w₀) :
    volume (graphCorridor a b l r) ≤ ENNReal.ofReal (4*(b-a)*w₀) := by
  have ho := graphCorridor_isOpen hl hr
  rw [show (volume : Measure Plane) = (volume : Measure ℝ).prod volume from rfl,
    Measure.prod_apply_symm ho.measurableSet]
  have hpre (z : ℝ) : (fun y => (y,z)) ⁻¹' graphCorridor a b l r =
      if z ∈ Ioo a b then Ioo (l z) (r z) else ∅ := by
    classical
    ext y
    change (z ∈ Ioo a b ∧ y ∈ Ioo (l z) (r z)) ↔ _
    by_cases h : z ∈ Ioo a b <;> simp only [h, if_true, if_false, true_and, false_and, mem_empty_iff_false]
  calc
    _ ≤ ∫⁻ z, (Ioo a b).indicator (fun _ => ENNReal.ofReal (4*w₀)) z := by
      apply lintegral_mono
      intro z
      change volume ((fun y => (y,z)) ⁻¹' graphCorridor a b l r) ≤ _
      rw [hpre]
      split_ifs with hz
      · rw [indicator_of_mem hz,Real.volume_Ioo]
        exact ENNReal.ofReal_le_ofReal (hw z hz)
      · simp [indicator_of_not_mem hz]
    _ = _ := by
      rw [lintegral_indicator_const measurableSet_Ioo,Real.volume_Ioo, ← ENNReal.ofReal_mul]
      · congr 1
        ring
      · positivity

end

end PaperI.CorridorBands
