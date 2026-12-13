import PaperILean.CollarWidths

/-! Analytic finite-jet argument for the I2540 shear once the jets are
written in their normalized ribbon coordinates. -/

namespace PaperI.WideRibbon

open PaperI.CollarNet
open scoped Topology
noncomputable section

abbrev Plane := ℝ × ℝ

def shear (e : ℝ → ℝ) (x : Plane) : Plane := (x.1 + e x.2, x.2)

private theorem fstNorm : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ (1 : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  simpa only [one_mul] using le_max_left ‖x.1‖ ‖x.2‖

private theorem sndNorm : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ (1 : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  simpa only [one_mul] using le_max_right ‖x.1‖ ‖x.2‖

private theorem compAtZero {N : ℕ} {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {g : E → F}
    (hf : ContDiffAt ℝ N f 0) (hg : ContDiffAt ℝ N g 0) (h0 : g 0=0) :
    ContDiffAt ℝ N (f ∘ g) 0 := (show ContDiffAt ℝ N f (g 0) by rwa [h0]).comp 0 hg

private theorem shearJet {N : ℕ} {e : ℝ → ℝ} {B : ℝ}
    (he : ContDiffAt ℝ N e 0) (he0 : e 0=0) (hB : 0 ≤ B) (hj : JetLE N e 0 B) :
    shear e 0=0 ∧ ContDiffAt ℝ N (shear e) 0 ∧ JetLE N (shear e) 0 (B+2) := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf : ContDiffAt ℝ N F 0 := F.contDiff.contDiffAt
  have hs : ContDiffAt ℝ N S 0 := S.contDiff.contDiffAt
  have hn : ContDiffAt ℝ N (e ∘ S) 0 := compAtZero he hs (map_zero S)
  have hes : ContDiffAt ℝ N e (S 0) := by simpa only [map_zero] using he
  have hjs : JetLE N e (S 0) B := by simpa only [map_zero] using hj
  have hj' : JetLE N (e ∘ S) 0 B := JetLE.pre S hes hjs sndNorm
  have hF : JetLE N F 0 1 := JetLE.linear fstNorm
  have ha : JetLE N (fun x : Plane => F x+(e ∘ S) x) 0 (1+B) := JetLE.add hf hn hF hj'
  have hb : JetLE N S 0 1 := JetLE.linear sndNorm
  refine ⟨by simp [shear, he0],?_,?_⟩
  · change ContDiffAt ℝ N (fun x : Plane => (F x+(e ∘ S) x,S x)) 0
    exact (hf.add hn).prodMk hs
  · change JetLE N (fun x : Plane => (F x+(e ∘ S) x,S x)) 0 (B+2)
    exact JetLE.prodMk (hf.add hn) hs (ha.mono (by linarith)) (hb.mono (by linarith))

/-- Bounded scalar jets, including the curvature scalar, preserve the same
width after a bounded centered normalized shear. -/
theorem shear_bounded_normalized_jet {N : ℕ} {e : ℝ → ℝ} {f : Plane → ℝ} {A B : ℝ}
    (he : ContDiffAt ℝ N e 0) (he0 : e 0=0) (hB : 0 ≤ B) (hje : JetLE N e 0 B)
    (hf : ContDiffAt ℝ N f 0) (hjf : JetLE N f 0 A) :
    ContDiffAt ℝ N (f ∘ shear e) 0 ∧
      JetLE N (f ∘ shear e) 0 (partitionBound N * A * (B+2)^N) := by
  obtain ⟨h0,hs,hjs⟩ := shearJet he he0 hB hje
  have hfs : ContDiffAt ℝ N f (shear e 0) := by rwa [h0]
  have hjfs : JetLE N f (shear e 0) A := by rwa [h0]
  exact ⟨compAtZero hf hs h0,JetLE.comp hs hfs hjs hjfs (by linarith : 1≤B+2)⟩

private theorem direction_le {N n : ℕ} {f : Plane → ℝ} {A : ℝ} (h : JetLE N f 0 A)
    (hn : n ≤ N) (v : Fin n → Bool) : |axisJet f n v| ≤ A := by
  have hh := (iteratedFDeriv ℝ n f 0).le_opNorm (axis ∘ v)
  have hh' : |axisJet f n v| ≤ ‖iteratedFDeriv ℝ n f 0‖ := by
    simpa [axisJet, Real.norm_eq_abs] using hh
  exact hh'.trans (h n hn)

private theorem pure_longitudinal_mixed_zero {N n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ N f 0) (hn : n ≤ N) (v : Fin n → Bool) (i : Fin n) (hi : v i = false) :
    axisJet (f ∘ (ContinuousLinearMap.snd ℝ ℝ ℝ)) n v = 0 := by
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  unfold axisJet
  rw [linear_pre_iterated S hf hn, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact (iteratedFDeriv ℝ n f 0).map_coord_zero i (by simp [S,hi])

/-- Centered parent phase in units of `w`: the pure longitudinal component
has size `A*H` and the remainder size `A`. The shear fixes longitudinal
coordinates exactly. Every jet with a horizontal derivative therefore
retains size proportional to `A`, with no `H` factor. -/
theorem shear_parent_normalized_jet {N : ℕ} {e p : ℝ → ℝ} {r : Plane → ℝ} {A B H : ℝ}
    (he : ContDiffAt ℝ N e 0) (he0 : e 0=0) (hB : 0 ≤ B) (hje : JetLE N e 0 B)
    (hp : ContDiffAt ℝ N p 0) (hr : ContDiffAt ℝ N r 0) (hH : 1 ≤ H)
    (hjp : JetLE N p 0 (A*H)) (hjr : JetLE N r 0 A) :
    let f := fun x : Plane => p x.2+r x
    let C := partitionBound N * A * (B+2)^N
    (∀ n ≤ N, ∀ v : Fin n → Bool, |axisJet (f ∘ shear e) n v| ≤ (A+C)*H) ∧
    (∀ n ≤ N, ∀ v : Fin n → Bool, (∃ i, v i=false) → |axisJet (f ∘ shear e) n v| ≤ C) := by
  let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hs : ContDiffAt ℝ N (p ∘ S) 0 := compAtZero hp S.contDiff.contDiffAt (map_zero S)
  have hps : ContDiffAt ℝ N p (S 0) := by simpa only [map_zero] using hp
  have hjs' : JetLE N p (S 0) (A*H) := by simpa only [map_zero] using hjp
  have hjs : JetLE N (p ∘ S) 0 (A*H) := JetLE.pre S hps hjs' sndNorm
  obtain ⟨hrc,hjrc⟩ := shear_bounded_normalized_jet he he0 hB hje hr hjr
  dsimp only
  have hadd (n : ℕ) (hn : n≤N) (v : Fin n → Bool) :
      axisJet ((fun x : Plane => p x.2+r x) ∘ shear e) n v =
        axisJet (p ∘ S) n v + axisJet (r ∘ shear e) n v := by
    change axisJet (fun x : Plane => (p ∘ S) x + (r ∘ shear e) x) n v = _
    unfold axisJet
    rw [iteratedFDeriv_add_apply' (hs.of_le (coe_order_le hn)) (hrc.of_le (coe_order_le hn)),
        ContinuousMultilinearMap.add_apply]
  constructor
  · intro n hn v
    rw [hadd n hn v]
    refine (abs_add_le _ _).trans ((add_le_add (direction_le hjs hn v) (direction_le hjrc hn v)).trans ?_)
    have hrem : 0 ≤ partitionBound N * A * (B+2)^N :=
      (norm_nonneg _).trans (hjrc 0 (Nat.zero_le _))
    rw [add_mul]
    exact add_le_add_left (le_mul_of_one_le_right hrem hH) _
  · intro n hn v hv
    obtain ⟨i,hi⟩ := hv
    rw [hadd n hn v, pure_longitudinal_mixed_zero hp hn v i hi, zero_add]
    exact direction_le hjrc hn v

end
end PaperI.WideRibbon
