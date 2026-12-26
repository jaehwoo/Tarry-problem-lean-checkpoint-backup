import WindowFrame

/-! Supplement S387–390 and S595–602. On the actual finite library, the
two length indices are unique for each axis pair. The angular lift uses
the original half-open grid, including the case of equal semiaxes. -/
open PaperI.PlanarReconstruction Set Matrix
noncomputable section
namespace PaperI.PlanarPacket.Projected

private theorem angular_gap {j k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hne : j ≠ k) :
    Δ ≤ |(j:ℝ)*Δ - k*Δ| := by
  rw [← sub_mul,abs_mul,abs_of_pos hΔ]
  suffices h : 1 ≤ |(j:ℝ) - k| from le_mul_of_one_le_left hΔ.le h
  rcases lt_or_gt_of_ne hne with hj|hk
  · rw [abs_sub_comm]
    have : (j:ℝ)+1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hj
    exact le_trans (by linarith) (le_abs_self _)
  · have : (k:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hk
    exact le_trans (by linarith) (le_abs_self _)

theorem axis_geometry {κ η R ζ a b : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hR : 2 ≤ R)
    (hg : SourceCatalogueGeometry κ η R ζ) (ha : 0 < a) (hab : a ≤ b) :
    let L := κ/(2*R)
    let h := η/240
    let F := catalogueAxisFibre L h ζ a b
    let θ := catalogueAngle L h
    (∀ i ∈ F, θ i ∈ Icc 0 (2*Real.pi)) ∧
    (∀ i ∈ F, ∀ j ∈ F, θ i ≠ θ j → (η/480)*(a/b) ≤ |θ i - θ j|) ∧
    (∀ i ∈ F, ∀ j ∈ F, θ i = θ j → i.2.2 = j.2.2 → i = j) ∧
    (∀ i ∈ F, ‖catalogueCenter L h h ζ i‖ ≤ 3) ∧
    (∀ i ∈ F, catalogueFrame L h h i = actualFrame a (a/b) (θ i)) ∧
    (∀ i ∈ F, catalogueCenter L h h ζ i = actualCenter a (a/b) (θ i) ζ i.2.2) := by
  classical
  intro L h F θ
  have hL : 0 < L := by have : 0 < R := by linarith
                        unfold L
                        positivity
  have hh : 0 < h := by unfold h; positivity
  have hb := ha.trans_le hab
  have ht := div_pos ha hb
  have hΔ := angular_spacing_positive h (a/b) hh ht
  have mem {i : LibraryIndex} (hi : i ∈ F) : i ∈ libraryIndices L h h ζ :=
    (Finset.mem_filter.mp hi).1
  have ax {i : LibraryIndex} (hi : i ∈ F) : catalogueAxes L h i = (a,b) :=
    (Finset.mem_filter.mp hi).2
  have ang {i : LibraryIndex} (hi : i ∈ F) :
      θ i = (i.2.1:ℝ) * angularSpacing h (a/b) := by
    unfold θ catalogueAngle
    rw [ax hi]
    rfl
  have ph {i : LibraryIndex} (hi : i ∈ F) : catalogueCenter L h h ζ i ∈ physicalWindow :=
    (hg.1 i (mem hi)).2.2.2.2.2.2.2.2
  have frame (i : LibraryIndex) (hi : i ∈ F) :
      catalogueFrame L h h i = actualFrame a (a/b) (θ i) := by
    have hf : catalogueFrame L h h i =
        libraryMatrix (catalogueAxes L h i).1 (catalogueAxes L h i).2 (θ i) :=
      (hg.1 i (mem hi)).2.2.2.1
    rw [hf, ax hi]
    have he : axes a b = planarOrbitDiagonal a (a/b) := by
      unfold planarOrbitDiagonal
      rw [show a/(a/b) = b by field_simp]
      ext j k
      fin_cases j <;> fin_cases k <;> rfl
    change rotation (θ i) * axes a b = _
    rw [he]
    rfl
  refine ⟨?_,?_,?_,?_,frame,?_⟩
  · intro i hi
    have hm : i.2.1 ∈ angularIndices h ((catalogueAxes L h i).1/(catalogueAxes L h i).2) :=
      (hg.1 i (mem hi)).2.2.2.2.2.2.1
    rw [ax hi] at hm
    have hj : i.2.1 < angularCount h (a/b) := Finset.mem_range.mp hm
    have hN : 0 < (angularCount h (a/b):ℝ) :=
      Nat.cast_pos.mpr (angularCount_pos h (a/b) hh ht)
    rw [ang hi]
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hΔ.le,?_⟩
    calc
      _ ≤ (angularCount h (a/b):ℝ) * angularSpacing h (a/b) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hΔ.le
      _ = 2*Real.pi := mul_div_cancel₀ _ hN.ne'
  · intro i hi j hj hne
    have hp : (a,b) ∈ sourceCatalogueAxisPairs κ η R ζ :=
      Finset.mem_image.mpr ⟨i,mem hi,ax hi⟩
    have hsp : h*(a/b)/2 ≤ angularSpacing h (a/b) := (hg.2.1 _ hp).1
    rw [ang hi, ang hj] at hne ⊢
    have hn : i.2.1 ≠ j.2.1 := fun e => hne (by rw [e])
    refine le_trans ?_ (hsp.trans (angular_gap hΔ hn))
    unfold h
    exact le_of_eq (by ring)
  · intro i hi j hj he hm
    have ha' := (ax hi).trans (ax hj).symm
    have hp : i.1 = j.1 := actual_semiaxis_pair_unique L h hL hh i.1 j.1
      (congrArg Prod.fst ha') (congrArg Prod.snd ha')
    rw [ang hi, ang hj] at he
    have hj' : i.2.1 = j.2.1 := Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hΔ.ne' he)
    obtain ⟨p,n,z⟩ := i
    obtain ⟨p',n',z'⟩ := j
    change p = p' at hp
    change n = n' at hj'
    change z = z' at hm
    subst p' n' z'
    rfl
  · intro i hi
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨(show (-3:ℝ) ≤ -2 by norm_num).trans ((ph hi).1 j),(ph hi).2 j⟩
  · intro i hi
    rw [catalogueCenter, latticePoint, frame i hi, actualCenter]
    change ζ • (actualFrame a (a/b) (θ i) *ᵥ integerPlane i.2.2) =
      actualFrame a (a/b) (θ i) *ᵥ (ζ • integerPlane i.2.2)
    rw [Matrix.mulVec_smul]

#print axioms axis_geometry
end PaperI.PlanarPacket.Projected
