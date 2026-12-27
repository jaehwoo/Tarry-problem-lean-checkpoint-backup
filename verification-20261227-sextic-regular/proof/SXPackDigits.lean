import SXPackBase

/-! Split the packed integer into three parts about the required digit.
The upper bound for the discarded low digits uses the mass, rather
than a count of the possible lower exponents. -/
namespace PaperII.SVChart.Pack
open PaperI

theorem split_term {e f : ExponentTriple} {B : ℕ} (a : ℕ) (hB : 1 ≤ B)
    (he : bounded 6 e) (hf : bounded 6 f) :
    ∃ l h : ℕ, B * (a * B ^ weight f) =
      l + B ^ (weight e + 1) * ((if f = e then a else 0) + B*h) ∧
      l ≤ a * B ^ weight e := by
  have hiff := unique hf he
  rcases lt_trichotomy (weight f) (weight e) with h|h|h
  · refine ⟨B * (a * B ^ weight f),0,by simp [mt hiff.mpr h.ne],?_⟩
    rw [show B * (a * B ^ weight f) = a * B ^ (weight f + 1) by rw [pow_succ]; ring]
    exact Nat.mul_le_mul_left a (pow_le_pow_right₀ hB h)
  · have := hiff.mp h
    subst f
    exact ⟨0,0,by simp [pow_succ]; ring, Nat.zero_le _⟩
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show weight e + 1 ≤ weight f from h)
    refine ⟨0,a * B^j,?_,Nat.zero_le _⟩
    rw [if_neg (mt hiff.mpr h.ne'),hj,pow_add B (weight e + 1)]
    ring

theorem split_digit {e : ExponentTriple} {B : ℕ} (p : List NTerm) (hB : 1 ≤ B)
    (he : bounded 6 e) (hp : ∀ a ∈ p, bounded 6 a.1) :
    ∃ l h : ℕ, B * val B p = l + B^(weight e + 1) * (coeff e p + B*h) ∧
      l ≤ val 1 p * B ^ weight e := by
  induction p with
  | nil => exact ⟨0,0,by simp [val,coeff],by simp⟩
  | cons t p ih =>
    rcases t with ⟨f,a⟩
    obtain ⟨l,h,heq,hl⟩ := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    obtain ⟨r,k,hr,hkr⟩ := split_term a hB he (show bounded 6 f from hp (f,a) List.mem_cons_self)
    refine ⟨r+l,k+h,?_,?_⟩
    · rw [val,coeff,mul_add B (a * B ^ weight f),hr,heq]
      ring
    · simpa only [val,one_pow,mul_one,add_mul] using Nat.add_le_add hkr hl

theorem digit_eval {e : ExponentTriple} {B : ℕ} (p : List NTerm) (hB : 1 ≤ B)
    (he : bounded 6 e) (hp : ∀ a ∈ p, bounded 6 a.1) (hm : val 1 p < B) :
    B * val B p / B ^ (weight e + 1) % B = coeff e p := by
  obtain ⟨l,h,heq,hl⟩ := split_digit p hB he hp
  have hlow : l < B ^ (weight e + 1) := by
    rw [pow_succ']
    exact hl.trans_lt (Nat.mul_lt_mul_of_pos_right hm (by positivity))
  have hc : coeff e p < B := (coeff_le e p).trans_lt hm
  rw [heq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hlow,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]

def B : ℕ := 2^54

theorem scale_bound (g : Fin 6 → ℕ) (j : Fin 83) (h : ∀ i, g i ≤ 100) :
    product 1 (nFactors g (inputIndex j)) < B := by
  have bounds : ∀ p ∈ nFactors g (inputIndex j), val 1 p ≤ 306 := by
    intro p hp
    simp only [nFactors, List.mem_append, List.mem_replicate] at hp
    rcases hp with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;> simp only [val,one_pow,mul_one] <;>
      linarith [h 0,h 1,h 2,h 3,h 4,h 5]
  have len : (nFactors g (inputIndex j)).length ≤ 6 := by
    simp only [nFactors,List.length_append,List.length_replicate]
    exact (show ∀ i : Fin 83, ((inputIndex i).val 0).val + ((inputIndex i).val 1).val +
        ((inputIndex i).val 2).val ≤ 6 from by decide +kernel) j
  have major (ps : List (List NTerm)) (hs : ∀ p ∈ ps, val 1 p ≤ 306) :
      product 1 ps ≤ 306^ps.length := by
    induction ps with
    | nil => simp [product]
    | cons p ps ih =>
      rw [product,List.length_cons,pow_succ']
      exact Nat.mul_le_mul (hs p List.mem_cons_self) (ih (fun x hx => hs _ (List.mem_cons_of_mem _ hx)))
  exact ((major _ bounds).trans (pow_le_pow_right₀ (by decide) len)).trans_lt
    (by decide +kernel : 306^6 < B)

theorem bounded_product (g : Fin 6 → ℕ) (j : Fin 83) :
    ∀ a ∈ expand (nFactors g (inputIndex j)), bounded 6 a.1 := by
  have bounds : ∀ p ∈ nFactors g (inputIndex j), ∀ a ∈ p, bounded 1 a.1 := by
    intro p hp a ha
    simp only [nFactors, List.mem_append, List.mem_replicate] at hp
    rcases hp with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    · rcases ha with rfl | rfl | rfl | rfl <;> simp [bounded]
    · rcases ha with rfl | rfl | rfl <;> simp [bounded]
    · rcases ha with rfl | rfl <;> simp [bounded]
  have len : (nFactors g (inputIndex j)).length ≤ 6 := by
    simp only [nFactors,List.length_append,List.length_replicate]
    exact (show ∀ i : Fin 83, ((inputIndex i).val 0).val + ((inputIndex i).val 1).val +
        ((inputIndex i).val 2).val ≤ 6 from by decide +kernel) j
  intro a ha
  have hh := bounded_expand _ bounds _ ha
  unfold bounded at hh ⊢
  omega

def packedEntry (g : Fin 6 → ℕ) (ν μ : MonomialIndex 6) : ℕ :=
  let fs := nFactors g μ
  6^(6-fs.length) * (B * product B fs / B^(weight (indexTriple ν) + 1) % B)

theorem packedEntry_eq (g : Fin 6 → ℕ) (ν : MonomialIndex 6) (j : Fin 83)
    (h : ∀ i, g i ≤ 100) :
    packedEntry g ν (inputIndex j) = nEntry g ν (inputIndex j) := by
  let fs := nFactors g (inputIndex j)
  have he : bounded 6 (indexTriple ν) := by
    unfold bounded indexTriple
    exact ⟨Nat.le_of_lt_succ (ν.val 0).isLt,Nat.le_of_lt_succ (ν.val 1).isLt,
      Nat.le_of_lt_succ (ν.val 2).isLt⟩
  have hm : val 1 (expand fs) < B := (val_expand _ _).trans_lt (scale_bound _ _ h)
  have hs := digit_eval _ (by decide : 1 ≤ B) he (bounded_product g j) hm
  rw [val_expand,coeff_expand] at hs
  exact congrArg (fun u => 6^(6-fs.length) * u) hs

#print axioms split_term
#print axioms split_digit
#print axioms digit_eval
#print axioms scale_bound
#print axioms bounded_product
#print axioms packedEntry_eq
end PaperII.SVChart.Pack
