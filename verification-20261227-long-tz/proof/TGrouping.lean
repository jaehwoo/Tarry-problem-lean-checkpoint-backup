import FGeometry
import TFrame

/-! II926–945. Enumerate the occupied dyadic keys and clock signs.
The representative comes from the same coefficient family. The two
tests on the paired branch use a single key. -/
noncomputable section
open PaperI
open PaperII.DChart (index)
namespace PaperII.FChart

def tag (H : ℝ) (q : RefRates → Branch) (p : RefRates) :=
  (q p).key (p.U H) (p.v H) (p.r H)

variable {H B : ℝ}

theorem tag_bounds (hH : 1 ≤ H) (hB : 1 ≤ B) (q : RefRates → Branch) (p : RefRates)
    (ha : (q p).Allowed H B (p.U H) (p.v H) (p.r H)) :
    (tag H q p).2.1 ≤ index (B*H^2) ∧ (tag H q p).2.2 ≤ index (B*H^2) := by
  have hc : B*H ≤ B*H^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans hH) hH)
      (zero_le_one.trans hB)
  have bound {t : ℝ} (ht : t ≤ B*H^2) : index t ≤ index (B*H^2) :=
    Nat.log_mono_right (Nat.floor_mono ht)
  have hu := bound ha.U_cap
  have hv := bound (ha.v_cap.trans hc)
  have hr := bound (ha.r_cap.trans hc)
  unfold tag
  cases q p <;> simp only [Branch.key] <;> constructor <;>
    first | exact hu | exact hv | exact hr | exact Nat.zero_le _

private theorem clock_pair {σ : ℝ} (hs : σ*σ = 1) : σ ∈ ({1,-1} : Finset ℝ) := by
  have he : (σ-1)*(σ+1) = 0 := by nlinarith only [hs]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases mul_eq_zero.mp he with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linarith only [h])

theorem finite_grouping (hH : 1 ≤ H) (hB : 1 ≤ B) (Y : Set (CoefficientSpace 4))
    (A : RefRates → ℝ → CoefficientSpace 4 → Prop) (q : RefRates → Branch)
    (hY : ∀ J ∈ Y, ∃ p σ, A p σ J)
    (ha : ∀ p σ J, A p σ J → σ*σ = 1 ∧ (q p).Allowed H B (p.U H) (p.v H) (p.r H)) :
    ∃ (n : ℕ) (g : Fin n → RefRates) (s : Fin n → ℝ),
      (∀ i, ∃ J, A (g i) (s i) J) ∧
      (∀ b, ((Finset.univ.filter fun i => tag H q (g i) = b).card : ℝ) ≤ 2) ∧
      Y ⊆ ⋃ i, {J | ∃ p, A p (s i) J ∧ tag H q p = tag H q (g i)} := by
  classical
  let S : Set ((Branch × ℕ × ℕ) × ℝ) :=
    {z | ∃ p, tag H q p = z.1 ∧ ∃ J ∈ Y, A p z.2 J}
  let R := Finset.range (index (B*H^2) + 1)
  let T : Finset ((Branch × ℕ × ℕ) × ℝ) :=
    (Finset.univ ×ˢ (R ×ˢ R)) ×ˢ {1,-1}
  have hfin : S.Finite := by
    refine T.finite_toSet.subset ?_
    rintro ⟨z,σ⟩ ⟨p,hp,J,_,hJ⟩
    change tag H q p = z at hp
    subst z
    obtain ⟨hs,hq⟩ := ha p σ J hJ
    obtain ⟨h1,h2⟩ := tag_bounds hH hB q p hq
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1),
        Finset.mem_range.mpr (Nat.lt_succ_of_le h2)⟩⟩,clock_pair hs⟩
  letI := hfin.fintype
  let n := Fintype.card S
  let φ : Fin n ≃ S := (Fintype.equivFin S).symm
  let s (i : Fin n) := (φ i).val.2
  have rep (i : Fin n) : ∃ p, tag H q p = (φ i).val.1 ∧ ∃ J, A p (s i) J := by
    obtain ⟨p,hp,J,_,hJ⟩ := (φ i).property
    exact ⟨p,hp,J,hJ⟩
  choose g hg hA using rep
  refine ⟨n,g,s,hA,?_,?_⟩
  · intro b
    let I := Finset.univ.filter fun i => tag H q (g i) = b
    have hin : I.card ≤ ({1,-1} : Finset ℝ).card := by
      apply Finset.card_le_card_of_injOn s
      · intro i _
        obtain ⟨J,hJ⟩ := hA i
        exact clock_pair (ha _ _ _ hJ).1
      · intro i hi j hj he
        apply φ.injective
        apply Subtype.ext
        refine Prod.ext ?_ he
        exact (hg i).symm.trans (((Finset.mem_filter.mp hi).2.trans
          (Finset.mem_filter.mp hj).2.symm).trans (hg j))
    have h2 : I.card ≤ 2 := hin.trans (by norm_num)
    exact_mod_cast h2
  · intro J hJ
    obtain ⟨p,σ,hp⟩ := hY J hJ
    have hz : (tag H q p,σ) ∈ S := ⟨p,rfl,J,hJ,hp⟩
    obtain ⟨i,hi⟩ := φ.surjective ⟨(tag H q p,σ),hz⟩
    have hs : s i = σ := congrArg (fun z : S => z.val.2) hi
    have ht : (φ i).val.1 = tag H q p := congrArg (fun z : S => z.val.1) hi
    exact Set.mem_iUnion.mpr ⟨i,p,hs.symm ▸ hp, (ht.symm.trans (hg i).symm)⟩

#print axioms tag_bounds
#print axioms clock_pair
#print axioms finite_grouping
end PaperII.FChart
