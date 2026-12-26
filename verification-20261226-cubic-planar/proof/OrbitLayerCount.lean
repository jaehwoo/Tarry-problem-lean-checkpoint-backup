import PacketLayer

/-! S663 and S673. Sum the actual rectangle estimate on each signed
long-coordinate layer. The remaining area premise is uniform on the
enlarged stopped set and one lifted period. -/
noncomputable section
open MeasureTheory Matrix Set
namespace PaperI.PlanarPacket

theorem sum_long_layers {ι : Type} [Fintype ι] {ζ B U : ℝ} (m : ι → ℤ)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (hb : ∀ i, |ζ * m i| ≤ B)
    (hu : ∀ k : ℤ, |ζ * k| ≤ B → (Fintype.card {i // m i = k} : ℝ) ≤ U) :
    (Fintype.card ι : ℝ) ≤ ((2*B+1)/ζ)*U := by
  classical
  let L := Finset.univ.image m
  have hL (k : ℤ) (hk : k ∈ L) : |ζ * k| ≤ B := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact hb i
  have hs := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := L) (g := m)
    (fun i hi => Finset.mem_image_of_mem m hi) (fun _ => (1:ℝ))
  calc
    (Fintype.card ι : ℝ) = ∑ k ∈ L, (Fintype.card {i // m i = k} : ℝ) := by
      simpa [Fintype.card_subtype] using hs.symm
    _ ≤ ∑ _k ∈ L, U := Finset.sum_le_sum (fun k hk => hu k (hL k hk))
    _ = (L.card : ℝ)*U := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (layer_count L hζ hζ1 hB hL) hU

theorem cap_count_from_area {C B σ d : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (hσ : 0 < σ) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ι : Type} [Fintype ι]
      (ξ : Fin 9 → ℝ) (D : BinaryQuad) (τ K ζ A : ℝ) (W : Set Raw)
      (s : ι → ℝ) (m : ι → Fin 2 → ℤ),
      0 < τ → τ ≤ 1 → 1 ≤ K → 0 < ζ → ζ ≤ 1 → 0 ≤ A →
      (∀ i, s i ∈ Icc 0 (planarOrbitPeriod τ)) →
      (∀ i j, s i ≠ s j → σ ≤ |s i - s j|) →
      (∀ i j, s i = s j → m i = m j → i = j) →
      (∀ i, let J := jet ξ τ D (state τ (s i) (mesh ζ (m i))) (s i)
            |ζ * m i 1| ≤ B ∧ |τ*(ζ*m i 0)| ≤ B ∧
            ‖J‖ ≤ C*K ∧ ‖J.2‖ ≤ C ∧ ∀ y : Raw, ‖y-J‖ ≤ d → y ∈ W) →
      (∀ b : ℝ, |b| ≤ B → ∀ a : ℝ,
        volume {p : ℝ × ℝ | (|τ*p.1| ≤ B+1 ∧ layerJet ξ τ D b p.1 p.2 ∈ W) ∧
          p.2 ∈ Icc a (a + planarOrbitPeriod τ)} ≤ ENNReal.ofReal A) →
      (Fintype.card ι : ℝ) ≤ ((2*B+1)/ζ)*((3*A)*K^2/(c*ζ)^2) := by
  obtain ⟨c,hc,hl⟩ := cap_layer_from_volume hC hB hσ hd
  refine ⟨c,hc,?_⟩
  intro ι _ ξ D τ K ζ A W s m ht hu hK hζ hζ1 hA ha hsep hinj hJ hvol
  refine sum_long_layers (fun i => m i 1) hζ hζ1 hB (by positivity)
    (fun i => (hJ i).1) ?_
  intro k hk
  refine hl ξ D τ K ζ A (ζ*k) W (fun i : {i // m i 1 = k} => s i.val)
    (fun i => m i.val 0) ht hu hK hζ hζ1 hA hk (fun i => ha i.val)
    (fun i j => hsep i.val j.val) ?_ ?_ (hvol (ζ*k) hk)
  · intro i j h1 h2
    apply Subtype.ext
    apply hinj i.val j.val h1
    funext r
    fin_cases r
    · exact h2
    · exact i.property.trans j.property.symm
  · intro i
    have he : mesh ζ (m i.val) = ![ζ*m i.val 0, ζ*k] := by
      funext r
      fin_cases r <;> simp [mesh,i.property]
    have h := (hJ i.val).2
    rw [he] at h
    exact h

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.sum_long_layers
#print axioms PaperI.PlanarPacket.cap_count_from_area
