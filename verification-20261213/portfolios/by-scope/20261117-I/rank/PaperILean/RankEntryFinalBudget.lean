import PaperILean.RankEntryUniformSheet
import PaperILean.RankEntryNormalizedBounds
import PaperILean.RankEntryPhysicalStop

/-! Put all degree-uniform geometric losses first. Only then select the
requested proximity accuracy and the fifth singular value threshold. -/

namespace PaperI.RankEntryFinalBudget

open RankEntryPowerBudget RankEntrySpatialGraph RankEntryUniformSheet

noncomputable def frameWindow (k : ℕ) (C Q : ℝ) : ℝ := C*Q^(k+2)

noncomputable def stoppedWindow (k : ℕ) (Cs P T : ℝ) : ℝ :=
  let V := Cs*(3*(1+T))^(2*k)
  P*(V+1+6*T)*(V*(3*T))

theorem uniform_final_budgets (hCauchy : PublishedPolydiscCauchyEstimates)
    (k B : ℕ) {C D E Cs : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hE : 1 ≤ E) (hCs : 1 ≤ Cs) :
    ∃ A : ℕ, ∃ J : ℕ → ℕ, ∀ P : ℝ, 2 ≤ P →
      let Q := P^B
      let T := frameWindow k C Q
      let H := inverseRadius k Q
      T ≤ P^A ∧ stoppedWindow k Cs P T ≤ P^A ∧ H ≤ P^A ∧ 4*Q ≤ P^A ∧
      D*Q^(2*k+6) ≤ P^A ∧ E*Q^((2*k)*(k+2)+2*k+7) ≤ P^A ∧
      ∀ N : ℕ, cauchyConstant hCauchy N*H^N+2*T ≤ P^(J N) := by
  let Q : ℝ → ℝ := fun P => P^B
  let T : ℝ → ℝ := fun P => frameWindow k C (Q P)
  let H : ℝ → ℝ := fun P => inverseRadius k (Q P)
  let V : ℝ → ℝ := fun P => Cs*(3*(1+T P))^(2*k)
  have hQ : PowerEnvelope Q := RankEntryPowerBudget.pow variable_envelope B
  have hT : PowerEnvelope T := RankEntryPowerBudget.mul (constant (zero_le_one.trans hC))
    (RankEntryPowerBudget.pow hQ (k+2))
  have hH : PowerEnvelope H := inverseRadius_envelope k B
  have hV : PowerEnvelope V := RankEntryPowerBudget.mul (constant (zero_le_one.trans hCs))
    (RankEntryPowerBudget.pow (RankEntryPowerBudget.mul (constant (by norm_num))
      (RankEntryPowerBudget.add (constant (by norm_num)) hT)) (2*k))
  have hW : PowerEnvelope (fun P => stoppedWindow k Cs P (T P)) :=
    RankEntryPowerBudget.mul (RankEntryPowerBudget.mul variable_envelope
      (RankEntryPowerBudget.add (RankEntryPowerBudget.add hV (constant (by norm_num)))
        (RankEntryPowerBudget.mul (constant (by norm_num)) hT)))
      (RankEntryPowerBudget.mul hV (RankEntryPowerBudget.mul (constant (by norm_num)) hT))
  have hPiv : PowerEnvelope (fun P => 4*Q P) := RankEntryPowerBudget.mul (constant (by norm_num)) hQ
  have hRel : PowerEnvelope (fun P => D*(Q P)^(2*k+6)) := RankEntryPowerBudget.mul
    (constant (zero_le_one.trans hD)) (RankEntryPowerBudget.pow hQ (2*k+6))
  have hDef : PowerEnvelope (fun P => E*(Q P)^((2*k)*(k+2)+2*k+7)) := RankEntryPowerBudget.mul
    (constant (zero_le_one.trans hE)) (RankEntryPowerBudget.pow hQ _)
  have hJet (N : ℕ) : PowerEnvelope (fun P => cauchyConstant hCauchy N*(H P)^N+2*(T P)) :=
    RankEntryPowerBudget.add (RankEntryPowerBudget.mul
      (constant (zero_le_one.trans (cauchyConstant_one hCauchy N))) (RankEntryPowerBudget.pow hH N))
      (RankEntryPowerBudget.mul (constant (by norm_num)) hT)
  obtain ⟨_,aT,haT⟩ := hT
  obtain ⟨_,aW,haW⟩ := hW
  obtain ⟨_,aH,haH⟩ := hH
  obtain ⟨_,aP,haP⟩ := hPiv
  obtain ⟨_,aR,haR⟩ := hRel
  obtain ⟨_,aD,haD⟩ := hDef
  choose J hJ using fun N => (hJet N).2
  let A := aT+aW+aH+aP+aR+aD
  refine ⟨A,J,?_⟩
  intro P hP
  have hp : 1 ≤ P := by linarith
  refine ⟨(haT P hP).trans (pow_le_pow_right₀ hp (by dsimp [A]; omega)),
    (haW P hP).trans (pow_le_pow_right₀ hp (by dsimp [A]; omega)),
    (haH P hP).trans (pow_le_pow_right₀ hp (by dsimp [A]; omega)),
    (haP P hP).trans (pow_le_pow_right₀ hp (by dsimp [A]; omega)),
    (haR P hP).trans (pow_le_pow_right₀ hp (by dsimp [A]; omega)),
    (haD P hP).trans (pow_le_pow_right₀ hp (by dsimp [A]; omega)),
    fun N => hJ N P hP⟩

end PaperI.RankEntryFinalBudget
