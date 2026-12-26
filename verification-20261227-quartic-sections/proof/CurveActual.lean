import CurvePoint
import CurveSlot
import CurveComparison
import CurveBody
import IncRegStopThreshold

/-! Paper I, I1375–1385 and I3247–3254. Paper II, II5160.
The original label, its scaled RQ bin and the assignment all stay fixed.
The cutoff is on the received piece itself, including the unscaled case. -/
noncomputable section
open PaperI PaperI.OriginalNets PaperI.GlobalChart PaperI.RegularSectionDifferential
namespace PaperII.CurveSection

def OccupiedCutoff {k r B : ℕ} {K M U D : ℝ}
    {F : ∀ b : Five k, Family b K M r B U} (A : Universal F D) (P : ℝ) (E : ℕ) : Prop :=
  ∀ {L θ : ℝ} {hL : 0 < L} {d : CoarseShapeIndex L hL}
    {j : AffineIndex (FineShapeIndex L 1 θ d.val)}
    {ℓ : Fin 3 → ℝ} {c : PhysicalSpace} {x : Gp} {A' : Matrix (Fin 3) (Fin 3) ℝ},
    IncFrame.Data ℓ c (coarseIndexFrame L θ hL ⟨d,j⟩).val x A' →
    0 < θ → θ ≤ 1 → ∀ (Q : CoefficientSpace k) (z : Piece F),
    input (FollowLabel.diagonalState ℓ Q) x ∈ Allocation.receive A z →
    GlobalChart.length z ≤ P^E / d.val 1

theorem occupied_cutoff (qe : PublishedRealSemialgebraicity) (k : ℕ) (hk : 2 ≤ k) (w n : ℕ) :
    ∃ E : ℕ, ∀ {r B m : ℕ} {P M U D : ℝ}
      {F : ∀ b : Five k, Family b (P^w) M r B U} {A : Universal F D} {C : Five k → ℝ},
      2 ≤ P → 1 ≤ r → AllSamples A m → ComparisonBound k r (P^w) U C (P^n) →
      OccupiedCutoff A P E := by
  obtain ⟨E,h⟩ := point_cutoff qe k hk w n
  refine ⟨E,?_⟩
  intro r B m P M U D F A C hP hr hprep hb L θ hL d j ℓ c x A' hf hθ hθ1 Q z hz
  have hd := (coarseDyadicShapes_admissible L hL d.val d.property).2.2
  have hP1 : 1 ≤ P := by linarith
  unfold GlobalChart.length
  cases he : level z with
  | none => exact (one_le_div (hd 1).1).mpr ((hd 1).2.2.trans (one_le_pow₀ hP1))
  | some e =>
    obtain ⟨u,hu,hstop,v,hv,hact⟩ := slot_witness hprep (one_le_pow₀ hP1) hr hb
      (FollowLabel.diagonalState ℓ Q) x z hz he
    exact h P ((2:ℝ)^e) d.val _ v hP (by positivity) (hd 0).1 (shape_order d) (hd 2).2.2
      hstop hv hact (physical_comparison hf hθ hθ1 hP Q u (hu.trans (by norm_num)))

theorem regular_assignment
    (hCAD : PublishedCylindricalInitialBandDecomposition)
    (hCell : PublishedFiniteConnectedCover) (hQE : PublishedRealSemialgebraicity)
    (k m r a d v γ l : ℕ) (t β : ℝ) (Z : Agenda k)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 1 ≤ a) :
    ∃ T : Parameters k, ∃ c E : ℕ, 0 < T.width ∧ a ≤ T.rank ∧ T.rank ≤ T.grid ∧
      0 ≤ T.volumePower ∧ 0 ≤ T.pooledPower ∧
      ∀ P δ : ℝ, 2 ≤ P → 0 < δ → δ ≤ 1 →
      let ε := RQBins.scaled δ l
      ∃ (F : Charts T r a P ε) (A : Universal F (P^a)),
        Result T Z r (m-1) a d v γ t β P ε F A ∧
        BinCounts (ρ := RQBins.Bin ε) A P δ γ T.piecePower c ∧ OccupiedCutoff A P E ∧
        ∀ {ι : Type} (q : ι → RQBins.Bin ε) (g : ι → Gp) (Q : CoefficientSpace k),
          let S := fun i => FollowLabel.diagonalState (RQBins.bigScale (δ:=δ) (l:=l) i) Q
          ∀ z, AugmentedTranslationStopped P (augmentedPullback (S (q z)) (g z)) →
            (P^a)⁻¹ ≤ augmentedOrbitSingularValues k (augmentedPullback (S (q z)) (g z)) 4 →
            ∃! i, receiveBin A q (fun j => input (S (q j)) (g j)) i z := by
  obtain ⟨T,c,hwidth,h1,h2,h3,h4,hh⟩ :=
    regularPiecesAndFixedNets_scaled hCAD hCell hQE k m r a d v γ l t β Z hm hr ha
  obtain ⟨E,ho⟩ := occupied_cutoff hQE k hk T.grid T.chartPower
  refine ⟨T,c,E,hwidth,h1,h2,h3,h4,?_⟩
  intro P δ hP hd hd1
  obtain ⟨F,A,hresult,hcounts,hcover⟩ := (hh P δ hP hd hd1).2
  refine ⟨F,A,hresult,hcounts,ho (P:=P) hP hr hresult.prepared hresult.compare,?_⟩
  intro ι q g Q S z hs h5
  exact hcover q S g (fun _ => rfl) z (IncReg.stop_pow (by linarith) ha hs) h5

#print axioms occupied_cutoff
#print axioms regular_assignment
end PaperII.CurveSection
