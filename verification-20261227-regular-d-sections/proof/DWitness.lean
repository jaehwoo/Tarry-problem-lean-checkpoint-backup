import DSection
import DLeftSheet

/-! Construct the actual original net samples and the comparison tuple
from stopped rates. In particular the anchor block on the left is zero. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.SharpNet
namespace PaperII.DChart

theorem witness_of_rates {Z : CoefficientSpace 4} {f : ℝ → Gp}
    {K c k : ℕ} {A P H σ δ u w : ℝ} {r : Row} (hP : 2 ≤ P) (hH : 1 ≤ H)
    (h : DTrace (P^k) H Z σ f) (hd : 0 < δ) (hroom : δ*4 ≤ H/2)
    (hreg : r.regime (P^c) H u w)
    (hr : SampleRates K c A P H r u w (fun t => f (δ*t))) :
    LeftWitness (gridChoice r u w σ δ) K k (9+3*c) (c+2) A P H Z := by
  let x := fun t => f (δ*t)
  obtain ⟨v,b,e,db,de,hx,hv,hb,hclose⟩ := hr
  have hz : ‖x 0‖ ≤ 1/2 := by simpa only [x,mul_zero] using h.initial
  have hW : 1 ≤ max 1 w := le_max_left _ _
  have hfit := path_box_pow x v hx hz hH (le_max_left _ _) hW hP hv
  have hmin := rate_nodes (x:=moved x b e) (zero_lt_one.trans_le hH)
    (zero_lt_one.trans_le (r.band_one hreg)) (zero_lt_one.trans_le hW) (moved_zero x b e)
    (fun t ht => moved_deriv (hx t ht) (hb t ht).2.2.1 (hb t ht).2.2.2) hclose
  let l := moving (x 0) (b 0) (e 0)
  let p : Fin r.cert.m → Gp := fun i => moved x b e i.val
  refine ⟨l,originalGrid r x,p,original_window h r hd hroom,rfl,?_,hmin,?_,?_⟩
  · intro i
    have hi := node_room r i
    refine ⟨hfit _ hi,?_⟩
    change f (δ*((i.val:ℝ)+1)) 3 = σ*((i.val:ℝ)+1)*δ
    rw [h.level _ ⟨mul_nonneg hd.le hi.1,(mul_le_mul_of_nonneg_left hi.2 hd.le).trans hroom⟩]
    ring
  · have h0 := hb 0 ⟨le_rfl,by norm_num⟩
    change ‖originalUpperAffineComp l (moved x b e ((0:ℕ):ℝ))‖ ≤ _
    rw [Nat.cast_zero,moved_zero]
    have hl : originalUpperAffineComp l 0 = l := by
      funext j
      fin_cases j <;> simp [originalUpperAffineComp]
    rw [hl]
    exact moving_bound hP hz h0.1 h0.2.1
  · intro i
    let t := (i.val:ℝ)+1
    have ht := hb t (node_room r i)
    refine Or.inl ⟨gauge (b t) (e t),?_,(gauge_bound ht.1 ht.2.1).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ P) (by omega))⟩
    change x t = originalUpperAffineComp
      (originalUpperAffineComp l (moved x b e ((i.val+1:ℕ):ℝ))) _
    rw [Nat.cast_add,Nat.cast_one]
    exact (moved_comp x b e t).symm

theorem rates_to_cover {U : Set (CoefficientSpace 4)} {K c k e : ℕ} {A P Q H : ℝ}
    (hP : 2 ≤ P) (hQ : P ≤ Q) (hH : 1 ≤ H) (hc : 1 ≤ c) (he : c ≤ e)
    (spacing : Row → ℝ)
    (h : ∀ Z ∈ U, ∃ σ f, DTrace (P^k) H Z σ f ∧ ShortRates K c A P H spacing f) :
    LeftCover K k (9+3*c+c+c) e (c+2) (A+2) P Q H U := by
  apply left_cover_of_pointwise hP hQ hH hc he
  refine ⟨spacing,?_⟩
  intro Z hZ
  obtain ⟨σ,f,ht,r,u,w,hd,hh,hu,hw,hu',hw',hg,hr⟩ := h Z hZ
  exact ⟨gridChoice r u w σ (spacing r),σ,ht.sign,fun _ => rfl,hu,hw,hu',hw',hg,
    witness_of_rates hP hH ht hd hh hg hr⟩

#print axioms witness_of_rates
#print axioms rates_to_cover
end PaperII.DChart
