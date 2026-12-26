import WindowFrame
import WindowMid
import WindowMargin

/-! S125 and S595–673. Only membership in the containing enlargement
is required. No active-cutoff or phase-selection restriction is used. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open Retained Matrix

def stopped (H K b : ℝ) : Set Raw :=
  {J | Window H K J ∧ (b ≤ 1/4 → FullStop (1/16) J) ∧
    (1/4 < b → ShortStop (1/16) J)}

theorem thickening (A L B : ℝ) (ha : 0 < A) :
    ∃ d H : ℝ, 0 < d ∧ 0 < H ∧ 4*B+1 ≤ H/4 ∧
    ∀ {T : Finset Label} {M h b K : ℝ} {k : Label},
      Enlarged T M (1/4) h A → k ∈ keep T M (1/4) h b → 2 ≤ K →
      ∀ J : Raw, sym J → inside L K h k J →
      ‖J‖ ≤ max A L * K ∧ ‖J.2‖ ≤ max A L ∧
      ∀ Y : Raw, ‖Y-J‖ ≤ d → Y ∈ stopped H K b := by
  obtain ⟨d,hd,hd',hbuf⟩ := uniform_buffer A
  let C := max A L
  let H := max (4*(4*B+1)) (max (A+1) (Real.sqrt 2*(C+1)))
  have hC : A ≤ C := le_max_left _ _
  have hH : A+1 ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH' : Real.sqrt 2*(C+1) ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨d,H,hd,by linarith,?_,?_⟩
  · have e : 4*(4*B+1) ≤ H := le_max_left _ _
    linarith
  intro T M h b K k he hk hK J hj hi
  have hp : 0 < K := by linarith
  obtain ⟨hn,hf,hs⟩ := he _ _ hk _ _ hj.1 hj.2 (Or.inl hi.2)
  have hh : ‖J.2‖ ≤ C := (high_le _).trans (hn.trans hC)
  have hl : ‖J.1‖ ≤ C*K := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (ha.le.trans hC) hp.le)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_le_sqrt_sum_sq J.1 i).trans (hi.1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le))
  refine ⟨max_le hl (hh.trans (le_mul_of_one_le_right (ha.le.trans hC) (by linarith))),hh,?_⟩
  intro Y hy
  obtain ⟨hy₀,hy₁,hy₂⟩ := hbuf J.2 Y.2 hn ((le_max_right ‖(Y-J).1‖ ‖(Y-J).2‖).trans hy)
  refine ⟨⟨?_,hy₀.trans hH⟩,fun u => hy₁ (le_trans (by norm_num) (hf u)),fun u => hy₂ (le_trans (by norm_num) (hs u))⟩
  have hlin : ‖Y.1-J.1‖ ≤ d := (le_max_left ‖(Y-J).1‖ ‖(Y-J).2‖).trans hy
  have hy' : ‖Y.1‖ ≤ (C+1)*K := by
    have hh' : ‖Y.1‖ ≤ ‖J.1‖ + ‖Y.1-J.1‖ := by simpa using norm_add_le J.1 (Y.1-J.1)
    linarith
  have h := coordinateL2Norm_le_of_component_bound Y.1 ((C+1)*K)
    ((norm_nonneg _).trans hy') (fun i => by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm Y.1 i).trans hy')
  rw [Fintype.card_fin,Nat.cast_ofNat,← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right hH' hp.le)

#print axioms thickening
end PaperI.PlanarPacket.Projected


/-! S595–674. Uniform in all scales and all frequencies. Membership
is tested on the actual raw jets of the rotating physical frames. -/
noncomputable section
namespace PaperI.PlanarPacket.Projected
open Set Retained

def omega (ann : Set (Fin 9 → ℝ)) (x : BinaryVec) (B : BinaryQuad)
    (L K h : ℝ) (k : Label) : Set (Fin 9 → ℝ) :=
  ann ∩ {ξ | inside L K h k (planarRawBinaryJetCoordinates ξ x B)}

theorem window_overlap
    (qe : PublishedRealSemialgebraicity) (pc : PublishedPrincipalMinorCriterion)
    (L A B σ : ℝ) (ha : 0 < A) (hb : 0 ≤ B) (hσ : 0 < σ) :
    ∃ D E : ℝ, 0 < D ∧ 0 < E ∧
    ∀ {ι : Type} [Fintype ι] {T : Finset Label} {M h : ℝ}
      (δ τ K ζ : ℝ) (k : Label) (ann : Set (Fin 9 → ℝ)) (ξ : Fin 9 → ℝ)
      (θ : ι → ℝ) (m : ι → Fin 2 → ℤ),
      Enlarged T M (1/4) h A → k ∈ keep T M (1/4) h (δ/τ) →
      0 < τ → τ ≤ 1 → δ ≤ τ → 2 ≤ K → 0 < ζ → ζ ≤ 1 →
      (∀ i, θ i ∈ Icc 0 (2*Real.pi)) →
      (∀ i j, θ i ≠ θ j → σ*τ ≤ |θ i - θ j|) →
      (∀ i j, θ i = θ j → m i = m j → i = j) →
      (∀ i, ‖actualCenter δ τ (θ i) ζ (m i)‖ ≤ B) →
      (∀ i, ξ ∈ omega ann (actualCenter δ τ (θ i) ζ (m i))
        (actualFrame δ τ (θ i)) L K h k) →
      (Fintype.card ι : ℝ) ≤ D * K^E / ζ^3 := by
  obtain ⟨d,H,hd,hH,hM,hth⟩ := thickening A L (2*B) ha
  obtain ⟨t,D,E,_,_,hD,hE,hc⟩ := coupled_uniform qe pc
    (ha.trans_le (le_max_left A L)) (show 0 ≤ 2*B by positivity)
    (by norm_num : (0:ℝ) < 1/16) hH hM hσ hd
  refine ⟨D,E,hD,hE,?_⟩
  intro ι _ T M h δ τ K ζ k ann ξ θ m he hk ht ht' hδ hK hζ hζ' hθ hs hi hp hw
  let s (i : ι) := θ i / τ
  let J (i : ι) := jet ξ τ (planarOrbitDiagonal δ τ) (state τ (s i) (mesh ζ (m i))) (s i)
  have hj (i) : sym (J i) := orbit_symmetry ξ τ (planarOrbitDiagonal δ τ) _ _
  have hu (i) : inside L K h k (J i) := by
    unfold J s
    rw [actual_jet _ _ _ _ _ _ ht]
    exact (hw i).2
  refine hc ξ (planarOrbitDiagonal δ τ) δ τ K ζ (stopped H K (δ/τ)) s m
    ht ht' hδ hK hζ hζ' (fun i => actual_period ht (hθ i))
    (fun i j hij => actual_separation ht (hs i j (mt (actual_eq ht).mpr hij)))
    (fun i j hij => hi i j ((actual_eq ht).mp hij))
    (fun i => actual_ranges (hp i)) (fun i => hth he hk hK _ (hj i) (hu i))
    (fun _ i j _ => cell_midpoint he hk (hj i) (hj j) (hu i).2 (hu j).2)
    (fun _ hfull _ hy => ⟨hy.1,hy.2.1 hfull⟩)
    (fun _ hshort _ hy => ⟨hy.1,hy.2.2 hshort⟩)

#print axioms window_overlap
end PaperI.PlanarPacket.Projected
