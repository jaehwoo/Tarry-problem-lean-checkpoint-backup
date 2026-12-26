import PacketLayer

/-! S607–612. Two states in one orientation. Midpoint stopping controls
the actual displacement, including cancellation of the linear difference. -/
noncomputable section
open Matrix
namespace PaperI.PlanarPacket

def midQ (J J' : Raw) : BinaryQuad :=
  fun i j => (J.2.1 i j + J'.2.1 i j)/2

def pairMap (J J' : Raw) :=
  binaryContractionMatrix (midQ J J') J.2.2

theorem translate_pair (J : Raw) (v : BinaryVec)
    (hC : BinaryCubicSymmetric J.2.2) :
    let J' := move J (v,0)
    J'.2.2 = J.2.2 ∧
    pairMap J J' *ᵥ v =
      Sum.elim (J'.1-J.1) (fun ij : Fin 2 × Fin 2 => J'.2.1 ij.1 ij.2 - J.2.1 ij.1 ij.2) := by
  intro J'
  have e : motion (v,0) = 1 := by
    ext i j
    simp [motion]
  constructor
  · funext i j k
    simp [J',move,e,binaryAffineJetAction,Matrix.one_apply]
  unfold pairMap
  rw [binaryContractionMatrix_mulVec]
  funext r
  rcases r with i|⟨i,j⟩
  · change (midQ J J' *ᵥ v) i = J'.1 i - J.1 i
    simp [J',midQ,move,e,binaryAffineJetAction,Matrix.one_apply,
      Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    all_goals
      fin_cases i <;> simp [hC.2] <;> ring
  · change binaryContract J.2.2 v i j = J'.2.1 i j - J.2.1 i j
    simp [J',move,e,binaryAffineJetAction,Matrix.one_apply,binaryContract]

theorem same_angle_pair (ξ : Fin 9 → ℝ) (D : BinaryQuad) (τ s : ℝ) (hτ : 0 < τ)
    (m m' : BinaryVec) :
    let J := jet ξ τ D (state τ s m) s
    let J' := jet ξ τ D (state τ s m') s
    J'.2.2 = J.2.2 ∧
    pairMap J J' *ᵥ (m'-m) =
      Sum.elim (J'.1-J.1) (fun ij : Fin 2 × Fin 2 => J'.2.1 ij.1 ij.2 - J.2.1 ij.1 ij.2) := by
  intro J J'
  have e : J' = move J (m'-m,0) := by
    have h := orbit_right ξ τ hτ D (state τ s m) (m'-m) s 0
    rw [add_zero,show rightShift τ (m'-m) 0 = (m'-m,0) by
      ext <;> simp [rightShift,planarNormalizedOrbitMatrix_zero]] at h
    unfold state at h
    rw [Matrix.mulVec_sub,add_sub_cancel] at h
    exact h
  rw [e]
  exact translate_pair J _ (orbit_symmetry ξ τ D (state τ s m) s).2

theorem pair_displacement {C c : ℝ} (hc : 0 < c)
    (ξ : Fin 9 → ℝ) (D : BinaryQuad) (τ s : ℝ) (hτ : 0 < τ) (m m' : BinaryVec) :
    let J := jet ξ τ D (state τ s m) s
    let J' := jet ξ τ D (state τ s m') s
    ‖J‖ ≤ C → ‖J'‖ ≤ C →
    c ≤ descendingSingularValues (pairMap J J') 1 →
    ∀ i, |m' i - m i| ≤ 6*C/c := by
  intro J J' h h' hs i
  have hC := (norm_nonneg _).trans h
  have e := (same_angle_pair ξ D τ s hτ m m').2
  change pairMap J J' *ᵥ (m'-m) = _ at e
  have hr (r : Fin 2 ⊕ (Fin 2 × Fin 2)) :
      |(pairMap J J' *ᵥ (m'-m)) r| ≤ 2*C := by
    rw [e, two_mul,← Real.norm_eq_abs]
    have hd : ‖J'-J‖ ≤ C+C := (norm_sub_le _ _).trans (add_le_add h' h)
    rcases r with j|⟨j,k⟩
    · exact (norm_le_pi_norm (J'-J).1 j).trans ((norm_fst_le _).trans hd)
    · exact (norm_le_pi_norm ((J'-J).2.1 j) k).trans
        ((norm_le_pi_norm _ j).trans ((norm_fst_le _).trans ((norm_snd_le _).trans hd)))
  have hu : coordinateL2Norm (pairMap J J' *ᵥ (m'-m)) ≤ 6*C := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ ∑ _r : Fin 2 ⊕ (Fin 2 × Fin 2), (2*C)^2 := by
        apply Finset.sum_le_sum
        intro r _
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hr r) 2
      _ ≤ _ := by norm_num; nlinarith [sq_nonneg C]
  have hv : |m' i - m i| ≤ coordinateL2Norm (m'-m) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun j => ((m'-m) j)^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [le_div_iff₀ hc,mul_comm]
  exact (mul_le_mul_of_nonneg_left hv hc.le).trans
    ((binary_singular_lower (midQ J J') J.2.2 (m'-m) hs).trans hu)

end PaperI.PlanarPacket
#print axioms PaperI.PlanarPacket.same_angle_pair
#print axioms PaperI.PlanarPacket.pair_displacement
