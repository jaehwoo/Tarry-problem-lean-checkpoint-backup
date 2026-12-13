import PaperILean.VerticalRibbonActualWidths

noncomputable section
namespace PaperI.VerticalRibbon

open MvPolynomial WideRibbon

def seedOrderInclusion {k J : ℕ} (hj : k≤J) (a : SeedOrder k) : SeedOrder J :=
  match a with
  | .inl a => .inl a
  | .inr a => .inr (a.castLE (Nat.sub_le_sub_right hj 1))

theorem seedOrderInclusion_derivative {k J : ℕ} (h : k≤J) (a : SeedOrder k) :
    derivativeOrder (seedOrderInclusion h a)=derivativeOrder a := by
  cases a <;> rfl

theorem seedOrderInclusion_count {k J : ℕ} (h : k≤J) (a : SeedOrder k) :
    countOrder (seedOrderInclusion h a)=countOrder a := by
  cases a <;> rfl

def truncateSeedTag {k J : ℕ} (h : k≤J) (a : SeedOrder J → ℤ) : SeedOrder k → ℤ :=
  fun b => a (seedOrderInclusion h b)

theorem truncateSeedTag_mem {k J : ℕ} (h : k≤J) {M c L : ℝ} {a : SeedOrder J → ℤ}
    (ha : a∈seedGrid J M c L) :
    truncateSeedTag h a∈seedGrid k M c L := by
  rw [seedGrid,Fintype.mem_piFinset] at ha ⊢
  intro b
  have hb := ha (seedOrderInclusion h b)
  simpa only [gridRadius,seedOrderInclusion_count,truncateSeedTag] using hb

theorem truncateSeedTag_derivative {k J : ℕ} (h : k≤J) (c W L t : ℝ)
    (a : SeedOrder J → ℤ) :
    ∀ n≤k, iteratedDeriv n (fun s : ℝ => eval (fun _ : Fin 1 => s)
          (fixedWideSeedPolynomial c W L (truncateSeedTag h a) t)) 0 =
        iteratedDeriv n (fun s : ℝ => eval (fun _ : Fin 1 => s)
          (fixedWideSeedPolynomial c W L a t)) 0 := by
  intro n hn
  simp_rw [fixedWideSeedPolynomial_eval,CollarNet.taylor_raw,if_pos hn,if_pos (hn.trans h)]
  by_cases hn0 : n=0
  · subst n
    rw [fixedSeedDerivative_zero,fixedSeedDerivative_zero]
  · obtain ⟨i,hi⟩ : ∃ i : SeedOrder k, derivativeOrder i=n := by
      by_cases hOne : n=1
      · exact ⟨.inl (),hOne.symm⟩
      · exact ⟨.inr ⟨n-2,by omega⟩,show n-2+2=n by omega⟩
    have hj := seedOrderInclusion_derivative h i
    conv_lhs => rw [← hi,fixedSeedDerivative_value]
    conv_rhs => rw [← hi,← hj,fixedSeedDerivative_value]
    rw [hj]
    unfold rounded truncateSeedTag mesh
    rw [hj]

end PaperI.VerticalRibbon
