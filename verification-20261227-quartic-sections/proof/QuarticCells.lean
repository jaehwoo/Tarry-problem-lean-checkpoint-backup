import QuarticPigeon

/-! II2933–2966. For each original coefficient choose a band by
pigeonholing the retained whole transverse cells. The coefficient
bounds are only needed for a fixed fraction threshold and a fixed band,
so the selector itself need not be measurable. -/
noncomputable section
open PaperI PaperII.LowDegrees MeasureTheory
open scoped Classical ENNReal
namespace PaperII.Quartic

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def band (ν : Measure Y) (U : Set X) (V : ℤ → X → Set Y) (i : ℤ) (S q : ℝ) : Set X :=
  {F | F ∈ U ∧ ENNReal.ofReal (S*q) ≤ ν (V i F)}

private theorem fraction_bounds {x ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hc' : c ≤ 1) (hx : 1 ≤ x) : 0 < c*x^(-ε) ∧ c*x^(-ε) ≤ 1 := by
  have hx' : 0 < x := by linarith
  exact ⟨by positivity, (mul_le_of_le_one_right hc.le
    (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hε.le))).trans hc'⟩

theorem from_cells (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ (μ : Measure X) (ν : Measure Y) (E G : Set X)
      (D : X → Set Y) (R T : ℤ → X → Set Y) (S A C : ℝ) (k : ℤ),
      let K := shell k
      0 < S → 0 ≤ C → ε*C ≤ 1/2 → c^(-C) ≤ A →
      (∀ F ∈ E \ G, ENNReal.ofReal (ρ*S) ≤ ν (D F) ∧ D F ⊆ ⋃ i, R i F ∪ T i F) →
      (∀ F ∈ E \ G, ∀ i, (R i F ∪ T i F).Nonempty → 1 ≤ shell i*K) →
      (∀ F ∈ E \ G, ∀ i, (T i F).Nonempty → shell i ≤ A) →
      μ G ≤ ENNReal.ofReal (A * S^(-(38:ℝ)) * K^(-(2:ℝ))) →
      (∀ i, 1 ≤ shell i*K → ∀ q : ℝ, 0 < q → q ≤ 1 →
        μ (band ν (E \ G) R i S q) ≤ ENNReal.ofReal
          (A * S^(-(38:ℝ)) * (q^(-C) * (K^(-(4:ℝ)) * (shell i*K)^(-(9:ℝ)))))) →
      (∀ i, 1 ≤ shell i*K → shell i ≤ A → ∀ q : ℝ, 0 < q → q ≤ 1 →
        μ (band ν (E \ G) T i S q) ≤ ENNReal.ofReal
          (A * S^(-(38:ℝ)) * (q^(-C) * (K^(-(2:ℝ)) * shell i^(7:ℝ)))) ) →
      Certificates μ E S K A := by
  obtain ⟨d,hd,hchoose⟩ := amplitude_certificate ε ρ hε hρ
  let c := min d 1
  have hc : 0 < c := lt_min hd one_pos
  have hc' : c ≤ 1 := min_le_right _ _
  refine ⟨c,hc,hc',?_⟩
  intro μ ν E G D R T S A C k K hS hC he ha hgood hl hu hg hr ht
  let U := E \ G
  let q := fun i => c*(shell i*K)^(-ε)
  let slope := fun n => band ν U R (n-k) S (q (n-k))
  let curve := fun i => band ν U T i S (q i)
  have hk : 0 < K := shell_pos k
  have hq (i : ℤ) : 0 < q i := mul_pos hc (Real.rpow_pos_of_pos (mul_pos (shell_pos _) hk) _)
  have hne (i : ℤ) (V : Set Y) (hvol : ENNReal.ofReal (S*q i) ≤ ν V) : V.Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty.mp hh,measure_empty] at hvol
    exact (not_lt_of_ge hvol) (ENNReal.ofReal_pos.mpr (mul_pos hS (hq i)))
  refine ⟨G,slope,curve,ε,C,c,hε,hC,he,hc,ha,?_,hg,?_,?_⟩
  · intro F hF
    by_cases hG : F ∈ G
    · exact Or.inl (Or.inl hG)
    have hf : F ∈ U := ⟨hF,hG⟩
    obtain ⟨hm,hcover⟩ := hgood F hf
    obtain ⟨i,_,hcase⟩ := hchoose ν S K (D F) (fun i => R i F) (fun i => T i F)
      hS hk hm hcover (hl F hf)
    have hle : ENNReal.ofReal (S*q i) ≤ ENNReal.ofReal (S*(d*(shell i*K)^(-ε))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (min_le_left d 1) (Real.rpow_nonneg (mul_pos (shell_pos i) hk).le _)) hS.le)
    rcases hcase with hcase|hcase
    · left
      right
      exact Set.mem_iUnion.mpr ⟨i+k,by
        unfold slope
        rw [add_sub_cancel_right]
        exact ⟨hf,hle.trans hcase⟩⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i,hf,hle.trans hcase⟩)
  · intro n hn
    obtain ⟨F,hf,hvol⟩ := hn
    have hx := hl F hf (n-k) ((hne (n-k) (R (n-k) F) hvol).mono Set.subset_union_left)
    have hnk : shell (n-k)*K = shell n := by
      change (2:ℝ)^(n-k)*(2:ℝ)^k = (2:ℝ)^n
      rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),sub_add_cancel]
    have hbound := (fraction_bounds hε hc hc' hx).2
    have h := hr (n-k) hx (q (n-k)) (hq _) hbound
    refine ⟨hnk ▸ hx, q (n-k), ?_, ?_⟩
    · unfold q
      rw [hnk]
    · rw [hnk] at h
      exact h
  · intro i hi
    obtain ⟨F,hf,hvol⟩ := hi
    have hv := hne i (T i F) hvol
    have hx := hl F hf i (hv.mono Set.subset_union_right)
    have hy := hu F hf i hv
    exact ⟨hx,hy,q i,le_rfl,ht i hx hy _ (hq i) (fraction_bounds hε hc hc' hx).2⟩

#print axioms from_cells
end PaperII.Quartic
