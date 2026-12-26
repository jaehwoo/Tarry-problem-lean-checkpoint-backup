import OrbitLayerCount

/-! S607–617. The fixed-angle displacement controls a signed lattice
square even if the normalized centers themselves are unbounded. -/
noncomputable section
open Set
namespace PaperI.PlanarPacket

theorem mesh_square {ι : Type} [Fintype ι] {ζ M : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hM : 0 ≤ M) (m : ι → Fin 2 → ℤ) (hinj : Function.Injective m)
    (hp : ∀ i j k, |ζ * m i k - ζ * m j k| ≤ M) :
    (Fintype.card ι : ℝ) ≤ ((2*M+1)/ζ)^2 := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he =>
    letI := he
    simp only [Fintype.card_eq_zero, Nat.cast_zero]
    exact sq_nonneg _
  | inr hn =>
    obtain ⟨o⟩ := hn
    let v := fun k i => m i k - m o k
    have hv (k : Fin 2) (i : ι) : |ζ * v k i| ≤ M := by
      simpa only [v,Int.cast_sub,mul_sub] using hp i o k
    let L (k : Fin 2) := Finset.univ.image (v k)
    have hL (k : Fin 2) : ((L k).card:ℝ) ≤ (2*M+1)/ζ := by
      apply layer_count _ hζ hζ1 hM
      intro r hr
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
      exact hv k i
    let f : ι → ℤ × ℤ := fun i => (v 0 i, v 1 i)
    have hf : Function.Injective f := by
      intro i j hij
      apply hinj
      funext k
      fin_cases k
      · exact sub_left_inj.mp (congrArg Prod.fst hij)
      · exact sub_left_inj.mp (congrArg Prod.snd hij)
    have hc : Fintype.card ι ≤ (L 0).card * (L 1).card := by
      rw [← Finset.card_univ,← Finset.card_product]
      apply Finset.card_le_card_of_injOn f _ hf.injOn
      intro i hi
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hi,Finset.mem_image_of_mem _ hi⟩
    rw [sq]
    exact le_trans (by exact_mod_cast hc :
      (Fintype.card ι : ℝ) ≤ ((L 0).card:ℝ) * ((L 1).card:ℝ))
      (mul_le_mul (hL 0) (hL 1) (by positivity) (by positivity))

theorem bounded_angle_count {ι : Type} [Fintype ι] {τ τ₀ σ ζ M : ℝ}
    (h₀ : 0 < τ₀) (hτ : τ₀ ≤ τ) (hσ : 0 < σ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hM : 0 ≤ M) (s : ι → ℝ) (m : ι → Fin 2 → ℤ)
    (ha : ∀ i, s i ∈ Icc 0 (planarOrbitPeriod τ))
    (hsep : ∀ i j, s i ≠ s j → σ ≤ |s i - s j|)
    (hinj : ∀ i j, s i = s j → m i = m j → i = j)
    (hp : ∀ i j, s i = s j → ∀ k, |ζ * m i k - ζ * m j k| ≤ M) :
    (Fintype.card ι : ℝ) ≤ (2*(planarOrbitPeriod τ₀ / σ)+1)*((2*M+1)/ζ)^2 := by
  let n := fun i => ⌊s i / σ⌋
  have hperiod := planarOrbitPeriod_pos τ₀ h₀
  have hn (i : ι) : |(1:ℝ) * n i| ≤ planarOrbitPeriod τ₀ / σ := by
    have h := Int.floor_nonneg.mpr (div_nonneg (ha i).1 hσ.le)
    rw [one_mul,abs_of_nonneg (show (0:ℝ) ≤ n i by exact_mod_cast h)]
    apply (Int.floor_le _).trans
    apply div_le_div_of_nonneg_right _ hσ.le
    exact (ha i).2.trans (div_le_div_of_nonneg_left (by positivity) h₀ hτ)
  have he (i j : ι) (hij : n i = n j) : s i = s j := by
    have h := Int.abs_sub_lt_one_of_floor_eq_floor hij
    rw [← sub_div, abs_div, abs_of_pos hσ, div_lt_one hσ] at h
    exact Classical.byContradiction fun hne => (not_lt_of_ge (hsep i j hne)) h
  refine (sum_long_layers n zero_lt_one le_rfl (by positivity) (sq_nonneg ((2*M+1)/ζ)) hn ?_).trans_eq ?_
  · intro k _
    refine mesh_square hζ hζ1 hM (fun i : {i // n i = k} => m i.val) ?_ ?_
    · intro i j hij
      exact Subtype.ext (hinj _ _ (he _ _ (i.property.trans j.property.symm)) hij)
    · intro i j
      exact hp _ _ (he _ _ (i.property.trans j.property.symm))
  · rw [div_one]

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.mesh_square
#print axioms PaperI.PlanarPacket.bounded_angle_count
