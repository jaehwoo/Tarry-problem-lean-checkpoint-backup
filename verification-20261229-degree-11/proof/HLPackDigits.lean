import HLPackBase
import HEEntries
import HLPacking

/-! Split the packed integer into three parts about the required digit.
The upper bound for the discarded low digits uses the mass, rather
than a count of the possible lower exponents. -/
namespace PaperII.Finite11.Pack
open PaperI PaperII.SVChart
open PaperII.Finite78.LU (B digit)

theorem split_term {e f : ExponentTriple} {B : ℕ} (a : ℕ) (hB : 1 ≤ B)
    (he : bounded 11 e) (hf : bounded 11 f) :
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
    (he : bounded 11 e) (hp : ∀ a ∈ p, bounded 11 a.1) :
    ∃ l h : ℕ, B * val B p = l + B^(weight e + 1) * (coeff e p + B*h) ∧
      l ≤ val 1 p * B ^ weight e := by
  induction p with
  | nil => exact ⟨0,0,by simp [val,coeff],by simp⟩
  | cons t p ih =>
    rcases t with ⟨f,a⟩
    obtain ⟨l,h,heq,hl⟩ := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
    obtain ⟨r,k,hr,hkr⟩ := split_term a hB he (show bounded 11 f from hp (f,a) List.mem_cons_self)
    refine ⟨r+l,k+h,?_,?_⟩
    · rw [val,coeff,mul_add B (a * B ^ weight f),hr,heq]
      ring
    · simpa only [val,one_pow,mul_one,add_mul] using Nat.add_le_add hkr hl

theorem digit_eval {e : ExponentTriple} {B : ℕ} (p : List NTerm) (hB : 1 ≤ B)
    (he : bounded 11 e) (hp : ∀ a ∈ p, bounded 11 a.1) (hm : val 1 p < B) :
    B * val B p / B ^ (weight e + 1) % B = coeff e p := by
  obtain ⟨l,h,heq,hl⟩ := split_digit p hB he hp
  have hlow : l < B ^ (weight e + 1) := by
    rw [pow_succ']
    exact hl.trans_lt (Nat.mul_lt_mul_of_pos_right hm (by positivity))
  have hc : coeff e p < B := (coeff_le e p).trans_lt hm
  rw [heq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hlow,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]

variable {k : ℕ}

theorem scale_bound (g : Fin 6 → ℕ) (μ : MonomialIndex k) (len : (Finite78.nFactors g μ).length ≤ 11) (h : ∀ i, g i ≤ 100) :
    product 1 (Finite78.nFactors g μ) < B := by
  have bounds : ∀ p ∈ Finite78.nFactors g μ, val 1 p ≤ 306 := by
    intro p hp
    simp only [Finite78.nFactors, List.mem_append, List.mem_replicate] at hp
    rcases hp with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;> simp only [val,one_pow,mul_one] <;>
      linarith [h 0,h 1,h 2,h 3,h 4,h 5]
  have major (ps : List (List NTerm)) (hs : ∀ p ∈ ps, val 1 p ≤ 306) :
      product 1 ps ≤ 306^ps.length := by
    induction ps with
    | nil => simp [product]
    | cons p ps ih =>
      rw [product,List.length_cons,pow_succ']
      exact Nat.mul_le_mul (hs p List.mem_cons_self) (ih (fun x hx => hs _ (List.mem_cons_of_mem _ hx)))
  exact ((major _ bounds).trans (pow_le_pow_right₀ (by decide) len)).trans_lt
    (by decide +kernel : 306^11 < B)

theorem bounded_product (g : Fin 6 → ℕ) (μ : MonomialIndex k) (len : (Finite78.nFactors g μ).length ≤ 11) :
    ∀ a ∈ expand (Finite78.nFactors g μ), bounded 11 a.1 := by
  have bounds : ∀ p ∈ Finite78.nFactors g μ, ∀ a ∈ p, bounded 1 a.1 := by
    intro p hp a ha
    simp only [Finite78.nFactors, List.mem_append, List.mem_replicate] at hp
    rcases hp with ((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩) <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    · rcases ha with rfl | rfl | rfl | rfl <;> simp [bounded]
    · rcases ha with rfl | rfl | rfl <;> simp [bounded]
    · rcases ha with rfl | rfl <;> simp [bounded]
  intro a ha
  have hh := bounded_expand _ bounds _ ha
  unfold bounded at hh ⊢
  omega

theorem product_append (b : ℕ) (ps qs : List (List NTerm)) :
    product b (ps ++ qs) = product b ps * product b qs := by
  induction ps with
  | nil => simp [product]
  | cons p ps ih => simp [product,ih,mul_assoc]

theorem product_replicate (b : ℕ) (p : List NTerm) (n : ℕ) :
    product b (List.replicate n p) = val b p ^ n := by
  induction n with
  | zero => simp [product]
  | succ n ih => rw [List.replicate_succ,product,ih,pow_succ']

theorem product_eq (g : Fin 6 → ℕ) (μ : MonomialIndex k) :
    product B (Finite78.nFactors g μ) = packed g (Finite78.indexTriple μ) := by
  simp only [Finite78.nFactors,product_append,product_replicate,val,weight,packed,Finite78.indexTriple,
    Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,pow_zero,pow_one,add_assoc]

theorem read_digit (g : Fin 6 → ℕ) (ν μ : MonomialIndex k)
    (hk : k ≤ 11) (h : ∀ i, g i ≤ 100) :
    digit (packed g (Finite78.indexTriple μ)) (slot (Finite78.indexTriple ν)) =
       treeN (Finite78.nFactors g μ) (Finite78.indexTriple ν) := by
  let fs := Finite78.nFactors g μ
  have len : fs.length ≤ 11 := by
    simp only [fs,Finite78.nFactors,List.length_append,List.length_replicate]
    have hd := μ.property.2
    rw [totalDegree,Fin.sum_univ_three] at hd
    exact hd.trans hk
  have he : bounded 11 (Finite78.indexTriple ν) := by
    exact ⟨(Nat.le_of_lt_succ (ν.val 0).isLt).trans hk,
      (Nat.le_of_lt_succ (ν.val 1).isLt).trans hk,(Nat.le_of_lt_succ (ν.val 2).isLt).trans hk⟩
  have hm : val 1 (expand fs) < B := (val_expand _ _).trans_lt (scale_bound _ _ len h)
  have hs := digit_eval _ (by decide : 1 ≤ B) he (bounded_product g μ len) hm
  rw [val_expand,coeff_expand,pow_succ',Nat.mul_div_mul_left _ _ (show 0 < B by decide)] at hs
  rw [← product_eq,digit,Nat.shiftRight_eq_div_pow,pow_mul]
  exact hs

theorem scaled_entry (g : Fin 6 → ℕ) (ν μ : MonomialIndex k)
    (hk : k ≤ 11) (h : ∀ i, g i ≤ 100) :
    Finite78.rationalEntry (unscale g) ν μ * 6 ^ totalDegree μ.val =
      (digit (packed g (Finite78.indexTriple μ)) (slot (Finite78.indexTriple ν)) : ℚ) := by
  rw [read_digit _ _ _ hk h,treeN_eq,Finite78.nFactors_eq,← Finite78.treeEntry_eq,mul_comm]
  simp only [Finite78.treeEntry,Finite78.nFactors,List.length_append,List.length_replicate,totalDegree,Fin.sum_univ_three]

#print axioms split_term
#print axioms split_digit
#print axioms digit_eval
#print axioms scale_bound
#print axioms bounded_product
#print axioms product_append
#print axioms product_replicate
#print axioms product_eq
#print axioms read_digit
#print axioms scaled_entry
end PaperII.Finite11.Pack

