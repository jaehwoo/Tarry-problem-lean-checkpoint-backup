import PaperILean.PlanarStoppedJetCells

/-! S708 and S595–602. The retained cells depend on the semiaxes,
not on the phase. Their two enlargements have one common upper bound
in the ordered tensor norms, and the appropriate positive margin.
The full test applies at equality of the long side with 1/4. -/
noncomputable section
open PaperI
namespace PaperI.PlanarPacket.Retained

abbrev Label := Fin 7 → ℤ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def stop (d : ℝ) (p : PlanarHigherJetCoordinates) :=
  if d ≤ 1/4 then planarHigherJetFullStopValue p else planarHigherJetShortStopValue p

def keep (T : Finset Label) (M c h d : ℝ) : Finset Label := by
  classical
  exact T.filter (fun k => ∃ p ∈ planarHigherJetBox M, p ∈ planarHigherJetCell h k ∧ c ≤ stop d p)

theorem keep_iff {T : Finset Label} {M c h d : ℝ} {k : Label} :
    k ∈ keep T M c h d ↔ k ∈ T ∧
      ∃ p ∈ planarHigherJetBox M, p ∈ planarHigherJetCell h k ∧ c ≤ stop d p := by
  classical
  exact Finset.mem_filter

theorem unique_owner {T : Finset Label} {M c ε h : ℝ}
    (ht : PlanarStoppedJetCellProperties M c ε h T)
    (d : ℝ) (p : PlanarHigherJetCoordinates) (hb : p ∈ planarHigherJetBox M)
    (hs : c ≤ stop d p) :
    ∃! k, k ∈ keep T M c h d ∧ p ∈ planarHigherJetCell h k := by
  obtain ⟨k,⟨hk,hp⟩,hu⟩ := ht.2.2.1 p hb
  exact ⟨k,⟨keep_iff.mpr ⟨hk,p,hb,hp,hs⟩,hp⟩,
    fun l hl => hu l ⟨(keep_iff.mp hl.1).1,hl.2⟩⟩

theorem upper (B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ p ∈ planarHigherJetBox B,
      binaryMatrixHSNorm (planarHigherJetQ p) + binaryCubicHSNorm (planarHigherJetC p) ≤ A := by
  have h : Continuous (fun p : PlanarHigherJetCoordinates =>
      binaryMatrixHSNorm (planarHigherJetQ p) + binaryCubicHSNorm (planarHigherJetC p)) := by
    simpa [Function.comp_def, planarHigherJetParam] using
      (continuous_binaryQuantMatrixNorm.add continuous_binaryQuantCubicNorm).comp
        continuous_planarHigherJetParam
  obtain ⟨A,hA⟩ := ((planarHigherJetBox_isCompact B).image h).bddAbove
  exact ⟨max 1 A, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun p hp => (hA ⟨p,hp,rfl⟩).trans (le_max_right _ _)⟩

def Enlarged (T : Finset Label) (M c h A : ℝ) : Prop :=
  ∀ (d : ℝ) (k : Label), k ∈ keep T M c h d → ∀ Q : Mat, ∀ C : BinaryCubic,
    Q.IsSymm → BinaryCubicSymmetric C →
    (planarHigherJetEncode Q C ∈ planarHigherJetCell3 h k ∨
      planarHigherJetEncode Q C ∈ planarHigherJetCell9 h k) →
    binaryMatrixHSNorm Q + binaryCubicHSNorm C ≤ A ∧
    (d ≤ 1/4 → c/2 ≤ descendingSingularValues (binaryContractionMatrix Q C) 1) ∧
    (1/4 < d → c/2 ≤ binaryShortContractionNorm Q C)

theorem enlarged {T : Finset Label} {M c ε h : ℝ} (hh : 0 < h)
    (ht : PlanarStoppedJetCellProperties M c ε h T) :
    ∃ A : ℝ, 0 < A ∧ Enlarged T M c h A := by
  obtain ⟨A,hA,hu⟩ := upper (M + 5*h)
  refine ⟨A,hA,?_⟩
  intro d k hk Q C hQ hC he
  obtain ⟨hk,p,hpb,hpc,hs⟩ := keep_iff.mp hk
  have h9 := he.elim (fun x => planarHigherJetCell3_subset_cell9 h hh k x) id
  have hf := ht.2.2.2.2.2.2.1 k hk
  have ht' := ht.2.2.2.2.2.2.2 k hk
  refine ⟨?_,?_,?_⟩
  · have hb : planarHigherJetEncode Q C ∈ planarHigherJetBox (M + 5*h) := by
      rw [mem_planarHigherJetBox_iff]
      intro i
      have hp := (mem_planarHigherJetBox_iff M p).mp hpb i
      have hd := planarHigherJetCell9_coordinate_difference h hh k p _ hpc h9 i
      exact (abs_le.mpr (by
        constructor <;> linarith [(abs_le.mp hp).1,(abs_le.mp hp).2,
          (abs_le.mp hd).1,(abs_le.mp hd).2]))
    have ha := hu _ hb
    rwa [planarHigherJetQ_encode Q C hQ,planarHigherJetC_encode Q C hC] at ha
  · intro hd
    rw [stop,if_pos hd] at hs
    have hq := hf ⟨p,hpb,hpc,hs⟩ _ he
    rwa [planarHigherJetFullStopValue_encode Q C hQ hC] at hq
  · intro hd
    rw [stop,if_neg (not_le.mpr hd)] at hs
    have hq := ht' ⟨p,hpb,hpc,hs⟩ _ he
    rwa [planarHigherJetShortStopValue_encode Q C hQ hC] at hq

#print axioms unique_owner
#print axioms upper
#print axioms enlarged
end PaperI.PlanarPacket.Retained
