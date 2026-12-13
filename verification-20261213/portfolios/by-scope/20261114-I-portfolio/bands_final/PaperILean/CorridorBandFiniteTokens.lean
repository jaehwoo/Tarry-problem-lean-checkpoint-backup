import PaperILean.CorridorBandJointProfile

/-! Fixed descriptions of the active finite width/residual indices. -/

namespace PaperI.CorridorBands

noncomputable section

abbrev BandToken (N J : ℕ) := (Unit ⊕ Bool) ⊕
  (Fin N × (Unit ⊕ (Bool ⊕ (Bool × Fin J))))

def bandTokenIndex {N J : ℕ} : BandToken N J → WidthResidualIndex
  | .inl (.inl _) => .small .low
  | .inl (.inr s) => .small (.high s)
  | .inr (n,.inl _) => .large n .low
  | .inr (n,.inr (.inl s)) => .large n (.high s)
  | .inr (n,.inr (.inr (s,j))) => .large n (.medium s j)

theorem bandTokenIndex_injective {N J : ℕ} : Function.Injective (@bandTokenIndex N J) := by
  have hu (x y : Unit) : x = y := Subsingleton.elim _ _
  rintro (((u | s) | ⟨n,(u | (s | ⟨s,j⟩))⟩)) (((v | t) | ⟨m,(v | (t | ⟨t,k⟩))⟩)) <;>
    simp only [bandTokenIndex,WidthResidualIndex.small.injEq,WidthResidualIndex.large.injEq,
      ResidualIndex.high.injEq,ResidualIndex.medium.injEq,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,Prod.mk.injEq,Fin.val_inj,hu,imp_self,and_true] <;> tauto

def bandTokenActive (N J : ℕ) : WidthResidualIndex → Prop
  | .small (.medium _ _) => False
  | .small _ => True
  | .large n (.medium _ j) => n < N ∧ j < J
  | .large n _ => n < N

theorem bandToken_covers {N J : ℕ} (i : WidthResidualIndex)
    (h : bandTokenActive N J i) : ∃ b : BandToken N J, bandTokenIndex b = i := by
  rcases i with b | ⟨n,b⟩
  · cases b with
    | low => exact ⟨.inl (.inl ()),rfl⟩
    | high s => exact ⟨.inl (.inr s),rfl⟩
    | medium => exact h.elim
  · cases b with
    | low => exact ⟨.inr (⟨n,h⟩,.inl ()),rfl⟩
    | high s => exact ⟨.inr (⟨n,h⟩,.inr (.inl s)),rfl⟩
    | medium s j => exact ⟨.inr (⟨n,h.1⟩,.inr (.inr (s,⟨j,h.2⟩))),rfl⟩

theorem bandToken_card_le {N J : ℕ} : Fintype.card (BandToken N J) ≤ 5*(N+1)*(J+1) := by
  simp only [BandToken,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_bool,
    Fintype.card_fin]
  nlinarith [Nat.zero_le (N*J)]

def bandTokenGate {N J : ℕ} : BandToken N J → CorridorGate
  | .inl (.inl _) => .smallLow
  | .inl (.inr s) => .smallHigh s
  | .inr (_, .inl _) => .largeLow
  | .inr (_, .inr (.inl s)) => .largeHigh s
  | .inr (_, .inr (.inr (s,_))) => .largeMedium s

def bandTokenCutoffs {N J : ℕ} (wstar c C τ T : ℝ) : BandToken N J → Fin 7 → ℝ
  | .inl _ => ![wstar,0,0,0,0,0,0]
  | .inr (n,b) =>
    let w₀ := wstar * 2^n.val
    let lo := residualLow c w₀ T
    let hi := residualHigh C w₀ τ
    let j : ℕ := match b with
      | .inr (.inr (_,j)) => j
      | _ => 0
    ![wstar,w₀,wstar * 2^(n.val+1),lo,hi,lo*2^j,lo*2^(j+1)]

theorem bandTokenGate_spec {N J : ℕ} (wstar c C τ T w a : ℝ) (token : BandToken N J) :
    gateContains (bandTokenGate token) (bandTokenCutoffs wstar c C τ T token) w a ↔
      widthResidual wstar c C τ T w a (bandTokenIndex token) := by
  rcases token with (u | s) | ⟨n,(u | (s | ⟨s,j⟩))⟩ <;>
    simp only [bandTokenGate,bandTokenIndex,bandTokenCutoffs,gateContains,widthResidual,
      smallResidual,largeResidual,dyadicWindow,Matrix.cons_val,Fin.zero_eta] <;> tauto

theorem bandToken_partition {P τ C₀ c C T : ℝ} (hP : 1 ≤ P) (hτ : 1 ≤ τ)
    (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hc' : c ≤ 1/4) (hC : 2 ≤ C) (hT : 2 ≤ T)
    {k : ℝ} (hk : c⁻¹+C ≤ P^k) :
    ∃ N J : ℕ,
      (N : ℝ) ≤ (2+C₀)*P*(1+Real.log T)/Real.log 2 ∧
      (J : ℝ) ≤ (3+max C₀ k+max 0 k)*P*(1+Real.log T)/Real.log 2 ∧
      ∀ w a : ℝ, w ≤ T → ∃! token : BandToken N J,
        gateContains (bandTokenGate token) (bandTokenCutoffs (widthCutoff P τ C₀) c C τ T token) w a := by
  obtain ⟨N,J,hN,hJ,hrange⟩ := widthResidual_active_finite_ranges hP hτ hC₀ hc hc' hC hT hk
  refine ⟨N+1,J+1,hN,hJ,?_⟩
  intro w a hw
  let wstar := widthCutoff P τ C₀
  have hwstar : 0 < wstar := mul_pos (Real.rpow_pos_of_pos (by linarith) _) (by linarith)
  obtain ⟨i,hi,hU⟩ := widthResidual_existsUnique (C := C) (τ := τ) hwstar hc hc' hT hw a
  have hvalid : bandTokenActive (N+1) (J+1) i := by
    cases i with
    | small b => cases b <;> first | trivial | exact hi.2
    | large n b =>
      have h := hrange w a hw n b hi
      cases b with
      | low => exact h.1
      | high => exact h.1
      | medium s j => exact ⟨h.1,h.2 s j rfl⟩
  obtain ⟨token,hToken⟩ := bandToken_covers i hvalid
  refine ⟨token,(bandTokenGate_spec ..).mpr (hToken ▸ hi),?_⟩
  intro t ht
  apply bandTokenIndex_injective
  rw [hToken]
  exact hU _ ((bandTokenGate_spec ..).mp ht)

end

end PaperI.CorridorBands
