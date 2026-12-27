import YAnchored
import YOriginal

/-! II987–1028. Choose the perturbation margins before the chart
scale, and use the same level-selected tuple for both the original
coordinate windows and the comparison with the sampling determinant. -/
noncomputable section
open Set PaperI PaperI.OriginalNets
open PaperII.DChart (Rel diagonalState RightMove)
open PaperII.AChart (Model AxisBounds)
open PaperII.AChart.Triangular
namespace PaperII.YChart

theorem sampling : ∃ k : Model → ℕ, ∀ a : ℕ, ∃ n : ℕ, Sampling k a n := by
  obtain ⟨k,hk⟩ := PaperII.AChart.stable_windows
  refine ⟨k,?_⟩
  intro a
  obtain ⟨n,hn⟩ := PaperII.DChart.moved_gram a
  refine ⟨n,?_⟩
  intro P β hP hβ m h₁ u₁ v₁ w₁ B E x y z Δ hh hU hV hW hB hE hx hy hz hΔ
  intro H U V W K J p f s σ R δ q i ε hf hp hs h4 hR hR' hH hu hv hw h₀ hb hd h₅ hδ he hc hrr
  have hε : 0 < ε := by unfold ε; positivity
  have h1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith : 1 ≤ P))
  have hσ : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,hf.sign,Real.sqrt_one]
  have hw' : |σ*s| = s := by rw [abs_mul,hσ,one_mul,abs_of_pos hs]
  have hnz := abs_pos.mp (hs.trans_eq hw'.symm)
  obtain ⟨g,r,l,hl,hg,hr⟩ := hp.anchored hR hH hu hv hw
    (by linarith only [he,h1]) (by linarith only [hs,hw',h4]) h₀ hb hd h₅
  have hrel := fun t ht => (hr t ht).1
  have hinit (j) : |f 0 j| ≤ 1/2 := (norm_le_pi_norm (f 0) j).trans hf.initial
  obtain ⟨T,hT,hq⟩ := choose_times hnz hε h1 hδ he hg hrel (hinit 3) hc
  refine ⟨picked m f s T,picked_window m hf hs h4 hT,?_,rfl,?_⟩
  · obtain ⟨x',y',z',hfac⟩ := PaperII.AChart.signed_threshold m
      hh hU hV hW hB hx hy hz hΔ
    have hxyz : ∀ j, (![x,y,z] : Fin 3 → ℝ) j ≠ 0 := by
      intro j
      fin_cases j <;> simp [x',y',z']
    have hnorm := hg.diagonal (inverseAxes x y z) (fun j => inv_ne_zero (hxyz j))
    have hwindow := shifted_window m hε h1 hE hnorm (hrr r hrel) hT
    have hdet := PaperII.AChart.signed_minor m x' y' z' _ l
      (hk m P hP E hE _ hwindow) hfac
    rw [normalized_nodes m x' y' z' g T l] at hdet
    exact Or.inr ⟨_,hdet,hn P β hP hβ _ _
      (picked_moves m hT hg.1 hR' hl (fun t ht => (hr t ht).2.2.2))⟩
  intro j
  have hm : m.m ≤ 4 := by cases m <;> decide
  have hj : j.val+1 ≤ 3 := by omega
  have h := hr _ (hT.2 (j.val+1) hj).1
  have hi : i = 4 ∨ i = 3 := hc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  refine ⟨h.2.1,?_⟩
  change |f (s*T (j.val+1)) i - _| ≤ _
  rw [h.2.2.1 i hi,hq _ hj,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  exact hinit i

#print axioms sampling
end PaperII.YChart
