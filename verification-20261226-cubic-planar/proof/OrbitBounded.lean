import OrbitShort
import OrbitAnglePacking

/-! S607–617. Bounded eccentricity in a single higher-jet cell. The
stopping test is at the midpoint, as guaranteed by stopping on the
enlarged cell. No rank in the angular variable is assumed. -/
noncomputable section
open Set
namespace PaperI.PlanarPacket

def midpointStop (c δ τ : ℝ) (J J' : Raw) : Prop :=
  (δ / τ ≤ 1/4 → c ≤ descendingSingularValues (pairMap J J') 1) ∧
  (1/4 < δ / τ → c ≤ binaryShortContractionNorm (midQ J J') J.2.2)

/-- C bounds the raw coordinates after division by K. B bounds the
physical coordinate in the long direction. The constant is chosen
before δ, τ, K, the frequency, the mesh and the particular finite family. -/
theorem bounded_eccentricity {C B c τ₀ σ : ℝ} (hC : 0 < C)
    (hB : 0 ≤ B) (hc : 0 < c) (h₀ : 0 < τ₀) (hσ : 0 < σ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type} [Fintype ι]
      (ξ : Fin 9 → ℝ) (D : BinaryQuad) (δ τ K ζ : ℝ)
      (s : ι → ℝ) (m : ι → Fin 2 → ℤ),
      τ₀ ≤ τ → 1 ≤ K → 0 < ζ → ζ ≤ 1 →
      (∀ i, s i ∈ Icc 0 (planarOrbitPeriod τ)) →
      (∀ i j, s i ≠ s j → σ ≤ |s i - s j|) →
      (∀ i j, s i = s j → m i = m j → i = j) →
      (∀ i, |(δ / τ) * (ζ * m i 1)| ≤ B) →
      let J := fun i => jet ξ τ D (state τ (s i) (mesh ζ (m i))) (s i)
      (∀ i, ‖J i‖ ≤ C*K) →
      (∀ i j, s i = s j → midpointStop c δ τ (J i) (J j)) →
      (Fintype.card ι : ℝ) ≤ L * K^2 / ζ^2 := by
  let M := 6*C/c + 4*((2+8*B)*C)/c + 8*B
  have hm : 0 < M := by unfold M; positivity
  let F := 2*(planarOrbitPeriod τ₀ / σ)+1
  have hf : 0 < F := by
    have hp := planarOrbitPeriod_pos τ₀ h₀
    unfold F
    positivity
  refine ⟨F*(2*M+1)^2,by positivity,?_⟩
  intro ι _ ξ D δ τ K ζ s m hτ hK hζ hζ1 ha hsep hinj hphys J hj hs
  have ht := h₀.trans_le hτ
  have hk : 0 < K := by linarith
  have hdist (i j : ι) (hij : s i = s j) (k : Fin 2) :
      |ζ * m i k - ζ * m j k| ≤ M*K := by
    have hj' := hj j
    have hp := hs j i hij.symm
    unfold J at hp hj'
    rw [← hij] at hp hj'
    rcases le_or_gt (δ / τ) (1/4) with h|h
    · have he := pair_displacement hc ξ D τ (s i) ht (mesh ζ (m j)) (mesh ζ (m i))
        hj' (hj i) (hp.1 h) k
      refine he.trans ?_
      rw [show 6*(C*K)/c = 6*C/c*K by ring]
      apply mul_le_mul_of_nonneg_right _ hk.le
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ 4*((2+8*B)*C)/c)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hx (r : ι) : |ζ * m r 1| ≤ 4*B := by
        have he := hphys r
        rw [abs_mul,abs_of_pos (by linarith : 0 < δ / τ)] at he
        linarith [mul_le_mul_of_nonneg_right h.le (abs_nonneg (ζ * m r 1))]
      have hy : |ζ * m i 1 - ζ * m j 1| ≤ 8*B := by
        apply (abs_sub _ _).trans
        linarith [hx i,hx j]
      fin_cases k
      · have he := short_displacement hc (by positivity : 0 ≤ 8*B) ξ D τ (s i) ht
          (mesh ζ (m j)) (mesh ζ (m i)) hj' (hj i) hy (hp.2 h)
        refine he.trans ?_
        rw [show 4*((2+8*B)*(C*K))/c = 4*((2+8*B)*C)/c*K by ring]
        apply mul_le_mul_of_nonneg_right _ hk.le
        exact (le_add_of_nonneg_left (by positivity : 0 ≤ 6*C/c)).trans
          (le_add_of_nonneg_right (by positivity))
      · exact hy.trans ((le_add_of_nonneg_left (by positivity : 0 ≤
          6*C/c + 4*((2+8*B)*C)/c)).trans (le_mul_of_one_le_right hm.le hK))
  apply (bounded_angle_count h₀ hτ hσ hζ hζ1 (mul_pos hm hk).le s m ha hsep hinj hdist).trans
  calc
    _ ≤ F * (((2*M+1)*K)/ζ)^2 := by
      apply mul_le_mul_of_nonneg_left _ hf.le
      apply pow_le_pow_left₀ (by positivity)
      apply div_le_div_of_nonneg_right _ hζ.le
      linarith
    _ = _ := by ring

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.bounded_eccentricity

/-! S595–674. Reduction of the full coupled count to the two remaining
continuous bounds, with explicit test-window and physical hypotheses. -/
noncomputable section
open MeasureTheory Set
namespace PaperI.PlanarPacket

theorem coupled_from_measure {C B c τ₀ σ d : ℝ} (hC : 0 < C)
    (hB : 0 ≤ B) (hc : 0 < c) (h₀ : 0 < τ₀) (hσ : 0 < σ) (hd : 0 < d) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ι : Type} [Fintype ι]
      (ξ : Fin 9 → ℝ) (D : BinaryQuad) (δ τ K ζ A : ℝ) (W : Set Raw)
      (s : ι → ℝ) (m : ι → Fin 2 → ℤ),
      0 < τ → τ ≤ 1 → 1 ≤ K → 0 < ζ → ζ ≤ 1 → 1 ≤ A →
      (∀ i, s i ∈ Icc 0 (planarOrbitPeriod τ)) →
      (∀ i j, s i ≠ s j → σ ≤ |s i - s j|) →
      (∀ i j, s i = s j → m i = m j → i = j) →
      (∀ i, |δ * (ζ * m i 0)| ≤ B ∧ |(δ / τ) * (ζ * m i 1)| ≤ B) →
      let J := fun i => jet ξ τ D (state τ (s i) (mesh ζ (m i))) (s i)
      (∀ i, ‖J i‖ ≤ C*K ∧ ‖(J i).2‖ ≤ C ∧ ∀ y : Raw, ‖y-J i‖ ≤ d → y ∈ W) →
      (τ₀ ≤ τ → ∀ i j, s i = s j → midpointStop c δ τ (J i) (J j)) →
      (τ < τ₀ → δ / τ ≤ 1/4 → ∀ a : ℝ,
        μ {p | jet ξ τ D p.1 p.2 ∈ W ∧ p.2 ∈ Icc a (a + planarOrbitPeriod τ)}
          ≤ ENNReal.ofReal A) →
      (τ < τ₀ → 1/4 < δ / τ → ∀ b : ℝ, |b| ≤ 4*B → ∀ a : ℝ,
        volume {p : ℝ × ℝ | (|τ*p.1| ≤ 4*B+1 ∧ layerJet ξ τ D b p.1 p.2 ∈ W) ∧
          p.2 ∈ Icc a (a + planarOrbitPeriod τ)} ≤ ENNReal.ofReal A) →
      (Fintype.card ι : ℝ) ≤ L * A * K^3 / ζ^3 := by
  obtain ⟨L,hL,hl⟩ := bounded_eccentricity hC hB hc h₀ hσ
  obtain ⟨u,hu,hu'⟩ := below_cap_from_volume hC hσ hd
  obtain ⟨v,hv,hv'⟩ := cap_count_from_area hC (by positivity : 0 ≤ 4*B) hσ hd
  let U := 3/u^3
  let V := (2*(4*B)+1)*3/v^2
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V; positivity
  let T := L+U+V
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T,hT,?_⟩
  intro ι _ ξ D δ τ K ζ A W s m ht ht' hk hz hz' ha hs hsep hinj hphys J hj hmid hvol harea
  have hA : 0 < A := by linarith
  have hK : 0 < K := by linarith
  have h23 : K^2 ≤ K^3 := pow_le_pow_right₀ hk (by decide)
  rcases le_or_gt τ₀ τ with h|h
  · apply (hl ξ D δ τ K ζ s m h hk hz hz' hs hsep hinj (fun i => (hphys i).2)
      (fun i => (hj i).1) (hmid h)).trans
    have h1 : L ≤ T*A := (by unfold T; linarith : L ≤ T).trans
      (le_mul_of_one_le_right hT.le ha)
    apply div_le_div₀ (by positivity) (mul_le_mul h1 h23 (by positivity) (by positivity))
      (by positivity)
    simpa [pow_succ] using (mul_le_of_le_one_right (sq_nonneg ζ) hz')
  rcases le_or_gt (δ / τ) (1/4) with he|he
  · apply (hu' ξ D τ K ζ A W s m ht ht' hk hz hz' hA.le hs hsep hinj hj (hvol h he)).trans
    rw [show 3*A*K^3/(u*ζ)^3 = U*A*K^3/ζ^3 by unfold U; ring]
    have h1 : U ≤ T := by unfold T; linarith
    gcongr
  · have hscale (x : ℝ) (hx : |δ / τ * x| ≤ B) : |x| ≤ 4*B := by
      rw [abs_mul,abs_of_pos (by linarith : 0 < δ/τ)] at hx
      linarith [mul_le_mul_of_nonneg_right he.le (abs_nonneg x)]
    have hx (i : ι) : |τ * (ζ * m i 0)| ≤ 4*B := by
      apply hscale
      rw [← mul_assoc,div_mul_cancel₀ _ ht.ne']
      exact (hphys i).1
    apply (hv' ξ D τ K ζ A W s m ht ht' hk hz hz' hA.le hs hsep hinj
      (fun i => ⟨hscale _ (hphys i).2,hx i,hj i⟩) (harea h he)).trans
    rw [show ((2*(4*B)+1)/ζ)*((3*A)*K^2/(v*ζ)^2) = V*A*K^2/ζ^3 by unfold V; ring]
    have h1 : V ≤ T := by unfold T; linarith
    gcongr

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.coupled_from_measure
