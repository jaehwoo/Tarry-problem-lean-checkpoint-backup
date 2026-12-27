import AFixed

/-! A bounded left factor is conjugated through the fixed-a box. No
additional parameter is charged for that factor. -/
noncomputable section
open PaperI PaperI.OriginalNets
open PaperII.FChart (axis prodCost orderedFactor orderedRadius)
open scoped Classical ENNReal
namespace PaperII.AChart

variable {P K β G t B H U W C : ℝ} {m : ℕ} {Y : Set (CoefficientSpace 4)}

theorem fixed_cover (hH : 1 ≤ H) (hu : 1 ≤ U) (hw : 1 ≤ W) (hb : 1 ≤ B)
    (hC : 1 ≤ C) (hcost : 3888*(orderedFactor B)^5 ≤ C) (ht : orderedRadius B ≤ P^t)
    (hG : 0 < G) (hh : Frames m P K β C G H U W B Y) :
    FChart.SampleCover m P K t β C G (H^2*U^2*W*(max H (U*W))^2) 1 Y := by
  let M := max H (U*W)
  have hM : 1 ≤ M := hH.trans (le_max_left _ _)
  have hcap : U*W ≤ M := le_max_right _ _
  have hb' := zero_le_one.trans hb
  have hc : 1 ≤ orderedFactor B := by
    unfold orderedFactor prodCost
    exact hb.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
      (by positivity)) (by positivity)) (by positivity))
  obtain ⟨levels,hf⟩ := hh
  choose S hn hs nr using fun i => fixed_a_mesh hH hu hw hcap hc (levels i)
  let N := H^2*U^2*W*M^2
  have hn0 : 0 ≤ N := by unfold N; positivity
  refine ⟨hG,hn0,zero_le_one,{0},⌊C*N⌋₊,fun _ => S,?_,
    Nat.floor_le (by positivity),?_,?_⟩
  · simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using hC
  · intro _ i
    apply Nat.le_floor
    exact (hn i).trans (mul_le_mul_of_nonneg_right hcost hn0)
  intro J hJ
  obtain ⟨l,p,hwin,halt,hl,hp,hbox⟩ := hf J hJ
  have hR : B ≤ orderedRadius B := le_add_of_nonneg_right (by unfold prodCost; positivity)
  refine ⟨0,Finset.mem_singleton_self _,p,hwin,⟨hp.trans (hR.trans ht),?_⟩,halt⟩
  intro i
  obtain ⟨x,y,⟨a,b,c,d,e,f,hq⟩,hy,he⟩ := hbox i
  have hx : Tube H U W M B x := ⟨a,b,c,d,e,f⟩
  have h₁ := tube_mul hH hu hw hcap hb' hb' (tube_bounded hH hu hw hM hl) hx
  have h₂ := tube_bounded hH hu hw hM (originalUpperAffineInv_norm_bound l B hb' hl)
  have h₃ := tube_mul hH hu hw hcap (by unfold prodCost; positivity) (by positivity) h₁ h₂
  have h₄ : originalUpperAffineComp (originalUpperAffineComp l x)
      (originalUpperAffineInv l) 0 = levels i := by
    simp [originalUpperAffineComp,originalUpperAffineInv,hq]
  obtain ⟨g,hg,u,hgu,hou⟩ := nr i _ h₃ h₄
  refine ⟨g,hg,originalUpperAffineComp u (originalUpperAffineComp l y),?_,
    ((prod_bound hou (prod_bound hl hy)).trans (le_add_of_nonneg_left hb')).trans ht⟩
  rw [he,← originalUpperAffineComp_assoc g u,← hgu,
    originalUpperAffineComp_assoc (originalUpperAffineComp l x),
    ← originalUpperAffineComp_assoc (originalUpperAffineInv l) l,
    (originalUpperAffineComp_inv l).1,zero_comp]

#print axioms fixed_cover
end PaperII.AChart
