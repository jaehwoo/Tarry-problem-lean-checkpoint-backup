import SignedSheets
import ActualTangents
import LocalVolume
import LocalPath

/-! I917, I924 and I1200–1217. Use the same representative, right
normalization and certified box for area and both frame comparisons. -/
noncomputable section
namespace PaperI.Incidence
open Set MeasureTheory FullParentCore FullParentCore.Planar BoundedCharacteristic
open CommonNullAssignment ThinSource CorridorBands ShortProjectionCaps
open PaperII.QuarticConnection (tangentFrame)
open scoped Matrix Matrix.L2OpNorm ENNReal
namespace LocalModel

variable {P δ : ℝ} {C Cf L : ℕ} {E : Set Plane} {c d v : Plane → ℝ} {p q : Plane}

theorem radius_speed (Cf : ℕ) (hP : 2 ≤ P) :
    (P^Cf+2)*(P^(Cf+3))⁻¹ ≤ 1/2 := by
  have h1 := one_le_two.trans hP
  have h8 : 8 ≤ P^3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hP 3)
  rw [mul_inv_le_iff₀ (zero_lt_one.trans_le (one_le_pow₀ h1)),pow_add]
  linarith only [one_le_pow₀ h1 (n:=Cf),
    mul_le_mul_of_nonneg_left h8 (zero_le_one.trans (one_le_pow₀ h1 (n:=Cf)))]

theorem patch_inside (hP : 2 ≤ P)
    (B : CertifiedBox P δ (P^5) C Cf E d v (tangentFrame c d) p) :
    patch p (d p) (P^(Cf+3))⁻¹ ⊆ intrinsicNeighborhood E d p 1 := by
  rintro q ⟨⟨hl,hu⟩,hz,hz'⟩
  have h0 := zero_le_one.trans (one_le_two.trans hP)
  let w := (P^(Cf+3))⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (pow_nonneg h0 _)
  have h₁ : |q.1-p.1-d p*(q.2-p.2)| ≤ w :=
    abs_le.mpr ⟨by linarith only [hl,hw], by unfold w; linarith only [hu]⟩
  have h₂ : |q.2-p.2| ≤ w :=
    abs_le.mpr ⟨by linarith only [hz,hw], by unfold w; linarith only [hz']⟩
  apply short_segment B.isOpen_carrier B.carrier_subset B.buffer (one_le_pow₀ (one_le_two.trans hP))
  intro t ht
  exact seg_speed h₁ h₂ (radius_speed Cf hP)
    ((slope_diff c d p _).trans (B.frame_comparison p B.mem_carrier _ ht))

theorem reach_inside (hP : 2 ≤ P)
    (B : CertifiedBox P δ (P^5) C Cf E d v (tangentFrame c d) p)
    (hr : IntrinsicReach E d p q (4*1)) : q ∈ B.carrier := by
  apply reach_stays_in_box B.isOpen_carrier B.mem_carrier B.buffer
  obtain ⟨T,hT,γ,hac,hs,ht,_,hlen⟩ := hr
  have hp5 : 4*1 ≤ P^5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hP 5)
  exact ⟨T,hT,γ,hac,hs,ht,fun _ _ => mem_univ _,hlen.trans_le (ENNReal.ofReal_le_ofReal hp5)⟩

theorem fixed_norm {g h r s : Frame} (hP : 2 ≤ P) (hr : ‖r‖ ≤ P^L) (hs : ‖s‖ ≤ P^L)
    (hp : tangentFrame c d p = originalUpperAffineComp g r)
    (hq : tangentFrame c d q = originalUpperAffineComp h s)
    (hb : relativeFrameNorm (tangentFrame c d) p q ≤ P^Cf) :
    matrixRelativeNorm (originalAffineHomogeneousMatrix g) (originalAffineHomogeneousMatrix h)
      ≤ P^((7+L*3)+Cf+(7+L*3)) := by
  rw [pow_add P (7+L*3+Cf),pow_add P (7+L*3) Cf]
  unfold relativeFrameNorm at hb
  rw [hp,hq] at hb
  exact original_transfer g h r s (homogeneous_power hP hr).1 (homogeneous_power hP hs).2 hb

end LocalModel
open LocalModel

noncomputable def SheetPlan.local_models {k m : ℕ} (S : SheetPlan k m) (c : S.Color)
    (hQE : PublishedRealSemialgebraicity) {fixed : ℕ → Frame} (Y : KeySelection S.colors fixed)
    (labels : Finset ℕ) (p : Params k) {P δ : ℝ} {ratePow Cf : ℕ}
    (hP : 2 ≤ P) (hH : seedHeight (seedAt p) = P^S.L)
    (boxes : ∀ q ∈ (S.family c hQE).A p, CertifiedBox P δ (P^5) ratePow Cf
      ((S.family c hQE).E p) ((S.family c hQE).slope p) ((S.family c hQE).rate p)
      (tangentFrame ((S.family c hQE).root p) ((S.family c hQE).slope p)) q) :
    BandModelNeighborhoods (originalActiveNullLabels (S.family c hQE) labels (Y.rep c)
      (fun p i => keyActive S.colors c p (fixed i)) p)
      (Y.rep c p) (originalAffineHomogeneousMatrix ∘ fixed)
      ((S.family c hQE).E p) ((S.family c hQE).slope p)
      P 0 ((Cf+3)+(Cf+3)) ((7+S.L*3)+Cf+(7+S.L*3)) := by
  classical
  let w := (P^(Cf+3))⁻¹
  have h1 := one_le_two.trans hP
  have hw : 0 < w := inv_pos.mpr (zero_lt_one.trans_le (one_le_pow₀ h1))
  have hu : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  let A := S.family c hQE
  let b := fun i => patch (Y.rep c p i) (A.slope p (Y.rep c p i)) w
  refine ⟨1,w*w,P^((7+S.L*3)+Cf+(7+S.L*3)),b,one_pos,mul_pos hw hw,?_,?_,?_,le_rfl,?_,?_,?_,?_,?_⟩
  · simp
  · unfold w
    rw [mul_inv,inv_inv,pow_add P (Cf+3) (Cf+3)]
  · exact hP.trans (le_self_pow₀ h1 (by omega))
  · intro i hi
    exact patch_inside hP (boxes _ (Finset.mem_filter.mp hi).2.2)
  · exact fun _ _ => patch_measurable _ _ _
  · intro i _
    exact (patch_area _ _ _ hw.le).symm.le
  · intro i _
    unfold b
    rw [patch_area _ _ _ hw.le]
    exact ENNReal.ofReal_le_ofReal ((mul_le_one₀ hu hw.le hu).trans (one_le_pow₀ h1))
  · intro i hi j hj hr
    obtain ⟨_,hki,hpi⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,hkj,_⟩ := Finset.mem_filter.mp hj
    let B := boxes _ hpi
    have hq := reach_inside hP B hr
    have hri := (Y.selected c p i hki).1
    have hrj := (Y.selected c p j hkj).1
    rw [hH] at hri hrj
    have hei := KeySelection.tangent S.colors c p Y i hki
    have hej := KeySelection.tangent S.colors c p Y j hkj
    exact ⟨fixed_norm hP hri hrj hei hej (B.frame_comparison _ B.mem_carrier _ hq),
      fixed_norm hP hrj hri hej hei (B.frame_comparison _ hq _ B.mem_carrier)⟩

#print axioms SheetPlan.local_models
end PaperI.Incidence
