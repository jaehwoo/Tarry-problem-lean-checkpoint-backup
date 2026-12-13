import PaperILean.CollarSeedGrid
import PaperILean.CollarCoordinateMap
import Mathlib.Data.Nat.Factorial.BigOperators

namespace PaperI.CollarNet

open Filter Function Set
open scoped BigOperators ContDiff Topology

noncomputable section

def taylor (k : ℕ) (c : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (c j / j.factorial)*s^j

theorem taylor_smooth (k : ℕ) (c : ℕ → ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (taylor k c) := by
  unfold taylor
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_id.pow j)

private theorem deriv_sum_aux {α : Type*} (s : Finset α) (f : α → ℝ→ℝ) (n : ℕ)
    (hf : ∀ j ∈ s, ContDiff ℝ n (f j)) (x : ℝ) :
    iteratedDeriv n (fun x => ∑ j ∈ s, f j x) x = ∑ j ∈ s, iteratedDeriv n (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [iteratedDeriv_eq_iteratedFDeriv]
    by_cases h : n=0
    · subst n; rfl
    · simp [iteratedFDeriv_const_of_ne h]
  | insert j s hj ih =>
    have hS : ∀ r ∈ s, ContDiff ℝ n (f r) := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    simp only [Finset.sum_insert hj]
    exact (iteratedDeriv_add (hf j (Finset.mem_insert_self _ _)).contDiffAt
      (ContDiff.sum hS).contDiffAt).trans (congrArg ((iteratedDeriv n (f j) x) + ·) (ih hS))

private theorem monomial_at_zero (i j : ℕ) (c : ℝ) :
    iteratedDeriv i (fun s : ℝ => (c/j.factorial)*s^j) 0 = if i=j then c else 0 := by
  rw [iteratedDeriv_const_mul ((contDiff_id.pow j).contDiffAt) _,iteratedDeriv_eq_iterate,iter_deriv_pow]
  rcases lt_trichotomy i j with h | rfl | h
  · have hd : j-i ≠ 0 := by omega
    simp [hd,h.ne]
  · rw [Nat.sub_self,pow_zero,mul_one,if_pos rfl]
    have hp : (∏ z ∈ Finset.range i, ((i:ℝ) - z)) = i.factorial := by
      have he : (∏ z ∈ Finset.range i, ((i:ℝ) - z)) =
          ∏ z ∈ Finset.range i, ((i-z : ℕ):ℝ) := by
        apply Finset.prod_congr rfl
        intro z hz
        rw [Nat.cast_sub (Finset.mem_range.mp hz).le]
      rw [he,← Nat.cast_prod,← Nat.descFactorial_eq_prod_range]
      exact_mod_cast Nat.descFactorial_self i
    rw [hp]
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  · have hz : (∏ z ∈ Finset.range i, ((j:ℝ) - z)) = 0 :=
      Finset.prod_eq_zero (f := fun z : ℕ => (j:ℝ)-z) (Finset.mem_range.mpr h) (by simp)
    simp [h.ne',hz]

theorem taylor_raw (k : ℕ) (c : ℕ → ℝ) (i : ℕ) :
    iteratedDeriv i (taylor k c) 0 = if i ≤ k then c i else 0 := by
  classical
  unfold taylor
  have h := deriv_sum_aux (Finset.range (k+1)) (fun (j : ℕ) (s : ℝ) => (c j/j.factorial)*s^j) i
    (fun j _ => contDiff_const.mul (contDiff_id.pow j)) 0
  rw [h]
  simp_rw [monomial_at_zero]
  simp_rw [eq_comm (a:=i)]
  rw [Finset.sum_ite_eq']
  simp [Nat.lt_succ_iff]

theorem taylor_center (k : ℕ) (c : ℕ → ℝ) : taylor k c 0 = c 0 := by
  simpa only [iteratedDeriv_zero, Nat.zero_le, if_true] using taylor_raw k c 0

def aIndex (k : ℕ) : Fin k → SeedIndex k := fun j =>
  if hj : j.val = 0 then .inl () else .inr (.inl ⟨j.val-1,by omega⟩)

def bIndex (k : ℕ) (j : Fin k) : SeedIndex k := .inr (.inr (.inl j))

def dIndex (k : ℕ) (j : Fin (k+1)) : SeedIndex k := Fin.cases
  (.inr (.inr (.inr (.inr (.inl ()))))) (fun j => .inr (.inr (.inr (.inl j)))) j

def vIndex (k : ℕ) (j : Fin (k+1)) : SeedIndex k := .inr (.inr (.inr (.inr (.inr j))))

@[simp] theorem raw_aIndex (k : ℕ) (j : Fin k) : rawOrder (aIndex k j) = j.val+1 := by
  unfold aIndex
  split <;> simp_all [rawOrder] <;> omega

@[simp] theorem raw_bIndex (k : ℕ) (j : Fin k) : rawOrder (bIndex k j) = j.val+1 := rfl

@[simp] theorem raw_dIndex (k : ℕ) (j : Fin (k+1)) : rawOrder (dIndex k j) = j.val := by
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [dIndex,rawOrder]

@[simp] theorem raw_vIndex (k : ℕ) (j : Fin (k+1)) : rawOrder (vIndex k j) = j.val := rfl

@[simp] theorem offset_aIndex (k : ℕ) (j : Fin k) : verticalMeshOffset (aIndex k j) = 0 := by
  unfold aIndex; split <;> rfl

@[simp] theorem offset_bIndex (k : ℕ) (j : Fin k) : verticalMeshOffset (bIndex k j) = 1 := rfl

@[simp] theorem offset_dIndex (k : ℕ) (j : Fin (k+1)) : verticalMeshOffset (dIndex k j) = 0 := by
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [dIndex,verticalMeshOffset]

@[simp] theorem offset_vIndex (k : ℕ) (j : Fin (k+1)) : verticalMeshOffset (vIndex k j) = 0 := rfl

def positiveFamily (k : ℕ) (u : SeedIndex k → ℝ) (idx : Fin k → SeedIndex k) : ℕ → ℝ :=
  fun i => if h : 0 < i ∧ i ≤ k then u (idx ⟨i-1,by omega⟩) else 0

def fullFamily (k : ℕ) (u : SeedIndex k → ℝ) (idx : Fin (k+1) → SeedIndex k) : ℕ → ℝ :=
  fun i => if h : i ≤ k then u (idx ⟨i,Nat.lt_succ_of_le h⟩) else 0

def seedFromCoeffs (k : ℕ) (u : SeedIndex k → ℝ) : Seed where
  a := taylor k (positiveFamily k u (aIndex k))
  b := taylor k (positiveFamily k u (bIndex k))
  d := taylor k (fullFamily k u (dIndex k))
  v := taylor k (fullFamily k u (vIndex k))

def seedToCoeffs (k : ℕ) (S : Seed) (j : SeedIndex k) : ℝ :=
  let f := match j with
  | .inl _ | .inr (.inl _) => S.a
  | .inr (.inr (.inl _)) => S.b
  | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr (.inl _)))) => S.d
  | .inr (.inr (.inr (.inr (.inr _)))) => S.v
  iteratedDeriv (rawOrder j) f 0

@[simp] theorem seedToCoeffs_aIndex (k : ℕ) (S : Seed) (j : Fin k) :
    seedToCoeffs k S (aIndex k j) = iteratedDeriv (j.val+1) S.a 0 := by
  unfold aIndex
  split
  · rename_i h; simp [seedToCoeffs,rawOrder,h]
  · rename_i h; change iteratedDeriv (j.val-1+2) S.a 0 = _
    rw [show j.val-1+2=j.val+1 by omega]

@[simp] theorem seedToCoeffs_bIndex (k : ℕ) (S : Seed) (j : Fin k) :
    seedToCoeffs k S (bIndex k j) = iteratedDeriv (j.val+1) S.b 0 := rfl

@[simp] theorem seedToCoeffs_dIndex (k : ℕ) (S : Seed) (j : Fin (k+1)) :
    seedToCoeffs k S (dIndex k j) = iteratedDeriv j.val S.d 0 := by
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [seedToCoeffs,dIndex,rawOrder]

@[simp] theorem seedToCoeffs_vIndex (k : ℕ) (S : Seed) (j : Fin (k+1)) :
    seedToCoeffs k S (vIndex k j) = iteratedDeriv j.val S.v 0 := rfl

theorem seedFromCoeffs_centered (k : ℕ) (u : SeedIndex k → ℝ) : (seedFromCoeffs k u).Centered := by
  constructor <;> simp [seedFromCoeffs,taylor_center,positiveFamily]

theorem seedFromCoeffs_smooth (k : ℕ) (u : SeedIndex k → ℝ) (n : ℕ) : (seedFromCoeffs k u).Smooth n :=
  ⟨(taylor_smooth ..).contDiffAt,(taylor_smooth ..).contDiffAt,
    (taylor_smooth ..).contDiffAt,(taylor_smooth ..).contDiffAt⟩

theorem seedFromCoeffs_raw_a {k i : ℕ} (u : SeedIndex k → ℝ) (hi : 0 < i) (hik : i ≤ k) :
    iteratedDeriv i (seedFromCoeffs k u).a 0 = u (aIndex k ⟨i-1,by omega⟩) := by
  simp [seedFromCoeffs,positiveFamily,taylor_raw,hi,hik]

theorem seedFromCoeffs_raw_b {k i : ℕ} (u : SeedIndex k → ℝ) (hi : 0 < i) (hik : i ≤ k) :
    iteratedDeriv i (seedFromCoeffs k u).b 0 = u (bIndex k ⟨i-1,by omega⟩) := by
  simp [seedFromCoeffs,positiveFamily,taylor_raw,hi,hik]

theorem seedFromCoeffs_raw_d {k i : ℕ} (u : SeedIndex k → ℝ) (hik : i ≤ k) :
    iteratedDeriv i (seedFromCoeffs k u).d 0 = u (dIndex k ⟨i,Nat.lt_succ_of_le hik⟩) := by
  simp [seedFromCoeffs,fullFamily,taylor_raw,hik]

theorem seedFromCoeffs_raw_v {k i : ℕ} (u : SeedIndex k → ℝ) (hik : i ≤ k) :
    iteratedDeriv i (seedFromCoeffs k u).v 0 = u (vIndex k ⟨i,Nat.lt_succ_of_le hik⟩) := by
  simp [seedFromCoeffs,fullFamily,taylor_raw,hik]

theorem raw_normalized {N : ℕ} {f : ℝ → ℝ} {L M : ℝ} (hL : 1 ≤ L)
    (hs : ContDiffAt ℝ N f 0) (h : ∀ i ≤ N, |iteratedDeriv i f 0| * L^i ≤ M) :
    JetLE N (f ∘ longStretch L) 0 M := by
  intro i hi
  have hfs : ContDiffAt ℝ N f (longStretch L 0) := by simpa only [map_zero]
  rw [linear_pre_iterated (longStretch L) hfs hi,map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  have hnorm : ‖longStretch L‖ ≤ L := by
    unfold longStretch
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hL)]
    exact mul_le_of_le_one_right (zero_le_one.trans hL) ContinuousLinearMap.norm_id_le
  exact (mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ (norm_nonneg _) hnorm i)
    (abs_nonneg _)).trans (h i hi)

/-- Raw estimates of the prepared collar, written without negative powers of
the length by clearing each positive mesh denominator. -/
structure RawPrepared (k : ℕ) (S : Seed) (L M : ℝ) : Prop where
  aFirst : |iteratedDeriv 1 S.a 0| ≤ M
  aHigh : ∀ j ≤ 2*k+1, 2 ≤ j → |iteratedDeriv j S.a 0| * L^j ≤ M*L^2
  bHigh : ∀ j ≤ 2*k, |iteratedDeriv (j+1) S.b 0| * L^j ≤ M
  dZero : |S.d 0| ≤ M
  dHigh : ∀ j ≤ 2*k, |iteratedDeriv (j+1) S.d 0| * L^j ≤ M
  vHigh : ∀ j ≤ 2*k+1, |iteratedDeriv j S.v 0| * L^j ≤ M

theorem rawPrepared_box {k : ℕ} {S : Seed} {L M : ℝ} (hL : 1 ≤ L)
    (h : RawPrepared k S L M) :
    ∀ j, |seedToCoeffs k S j| * L ^ meshOrder j ≤ M * L ^ rangeOrder j := by
  intro j
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  rcases j with a | j
  · simpa [seedToCoeffs,meshOrder,rawOrder,verticalMeshOffset,rangeOrder] using
      mul_le_mul_of_nonneg_right h.aFirst hL₀
  rcases j with a | j
  · have ha : (a:ℕ)+2 ≤ 2*k+1 := by have := a.isLt; omega
    exact h.aHigh ((a:ℕ)+2) ha (by omega)
  rcases j with b | j
  · have hb : (b:ℕ) ≤ 2*k := by have := b.isLt; omega
    change |iteratedDeriv ((b:ℕ)+1) S.b 0| * L^((b:ℕ)+1+1) ≤ M*L^2
    rw [show (b:ℕ)+1+1=(b:ℕ)+2 by omega, pow_add,← mul_assoc]
    exact
      mul_le_mul_of_nonneg_right (h.bHigh _ hb) (pow_nonneg hL₀ 2)
  rcases j with d | j
  · have hd : (d:ℕ) ≤ 2*k := by have := d.isLt; omega
    simpa only [seedToCoeffs,meshOrder,rawOrder,verticalMeshOffset,rangeOrder,Nat.add_zero,pow_succ,mul_assoc,pow_one,pow_zero,one_mul] using
      mul_le_mul_of_nonneg_right (h.dHigh _ hd) hL₀
  rcases j with d | v
  · simpa [seedToCoeffs,meshOrder,verticalMeshOffset,rawOrder,rangeOrder] using h.dZero
  · simpa [seedToCoeffs,meshOrder,rawOrder,verticalMeshOffset,rangeOrder] using
      h.vHigh v.val (by have := v.isLt; omega)

theorem rawPrepared_collar {k : ℕ} {S : Seed} {L M : ℝ} (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hs : S.Smooth (2*k+1)) (h : RawPrepared k S L M)
    (hJ : JetLE (2*k) (fun x : CollarPlane => (S.jac (stretch L x))⁻¹) 0 M) :
    collarPrepared (2*k) S L M := by
  refine ⟨h.bHigh,raw_normalized hL hs.2.2.1 ?_,raw_normalized hL hs.2.2.2 h.vHigh,hJ⟩
  intro i hi
  cases i with
  | zero =>
    simpa only [iteratedDeriv_zero,pow_zero,mul_one] using h.dZero.trans
      (le_mul_of_one_le_right (zero_le_one.trans hM) hL)
  | succ i =>
    have hix : i ≤ 2*k := by omega
    rw [pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.dHigh i hix) (zero_le_one.trans hL)

private theorem rounding_raw {k : ℕ} {u : SeedIndex k → ℝ} {S : Seed} {c L : ℝ}
    (hL : 1 ≤ L)
    (hr : ∀ j, |u j-seedToCoeffs k S j| ≤ mesh c L j) (j : SeedIndex k) :
    |u j-seedToCoeffs k S j| * L ^ rawOrder j ≤ c / L ^ verticalMeshOffset j := by
  have h0 : 0 < L := zero_lt_one.trans_le hL
  have hp : 0 < L^rawOrder j := pow_pos h0 _
  have h := mul_le_mul_of_nonneg_right (hr j) hp.le
  apply h.trans_eq
  unfold mesh meshOrder
  rw [pow_add]
  field_simp
  ring

theorem roundedSeed_perturbation {k N : ℕ} {u : SeedIndex k → ℝ} {S : Seed} {c L : ℝ}
    (hL : 1 ≤ L) (hc : 0 ≤ c)
    (hr : ∀ j, |u j-seedToCoeffs k S j| ≤ mesh c L j) :
    collarPerturbation N (seedFromCoeffs k (u - seedToCoeffs k S)) L c := by
  let Δ := seedFromCoeffs k (u - seedToCoeffs k S)
  have hδ := seedFromCoeffs_smooth k (u - seedToCoeffs k S) (N+1)
  have hδ₀ := seedFromCoeffs_centered k (u - seedToCoeffs k S)
  have hl : 0 ≤ L := zero_le_one.trans hL
  have hcl : 0 ≤ c/L := div_nonneg hc hl
  refine ⟨raw_normalized hL hδ.1 ?_, raw_normalized hL hδ.2.1 ?_,
    raw_normalized hL hδ.2.2.1 ?_, raw_normalized hL hδ.2.2.2 ?_⟩
  · intro i _
    by_cases h₀ : i=0
    · subst i; simpa [Δ,iteratedDeriv_zero,hδ₀.1] using hc
    by_cases hi : i ≤ k
    · rw [seedFromCoeffs_raw_a _ (Nat.pos_of_ne_zero h₀) hi]
      have h := rounding_raw hL hr (aIndex k ⟨i-1,by omega⟩)
      simpa [(show i-1+1=i by omega)] using h
    · simpa [seedFromCoeffs,taylor_raw,if_neg hi] using hc
  · intro i _
    by_cases h₀ : i=0
    · subst i; simpa [Δ,iteratedDeriv_zero,hδ₀.2] using hcl
    by_cases hi : i ≤ k
    · rw [seedFromCoeffs_raw_b _ (Nat.pos_of_ne_zero h₀) hi]
      have h := rounding_raw hL hr (bIndex k ⟨i-1,by omega⟩)
      simpa [(show i-1+1=i by omega)] using h
    · simpa [seedFromCoeffs,taylor_raw,if_neg hi] using hcl
  · intro i _
    by_cases hi : i ≤ k
    · rw [seedFromCoeffs_raw_d _ hi]
      simpa using rounding_raw hL hr (dIndex k ⟨i,Nat.lt_succ_of_le hi⟩)
    · simpa [seedFromCoeffs,taylor_raw,if_neg hi] using hc
  · intro i _
    by_cases hi : i ≤ k
    · rw [seedFromCoeffs_raw_v _ hi]
      simpa using rounding_raw hL hr (vIndex k ⟨i,Nat.lt_succ_of_le hi⟩)
    · simpa [seedFromCoeffs,taylor_raw,if_neg hi] using hc

def SameRaw (k : ℕ) (S T : Seed) : Prop :=
  ∀ i ≤ k, iteratedDeriv i S.a 0 = iteratedDeriv i T.a 0 ∧
    iteratedDeriv i S.b 0 = iteratedDeriv i T.b 0 ∧ iteratedDeriv i S.d 0 = iteratedDeriv i T.d 0 ∧
    iteratedDeriv i S.v 0 = iteratedDeriv i T.v 0

theorem roundedSeed_linear_errors {k : ℕ} (hk : 1 ≤ k) {S : Seed} {u : SeedIndex k → ℝ}
    {L c : ℝ} (hL : 1 ≤ L) (hc : 0 ≤ c)
    (hr : ∀ j, |u j-seedToCoeffs k S j| ≤ mesh c L j) :
    |deriv (seedFromCoeffs k u).a 0-deriv S.a 0| ≤ c ∧
      |deriv (seedFromCoeffs k u).b 0-deriv S.b 0| ≤ c ∧
      |(seedFromCoeffs k u).d 0-S.d 0| ≤ c := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hc' : ∀ j : SeedIndex k, mesh c L j ≤ c := fun j =>
    div_le_self hc (one_le_pow₀ hL)
  have ha := seedFromCoeffs_raw_a u (by decide : 0 < 1) hk
  have hb := seedFromCoeffs_raw_b u (by decide : 0 < 1) hk
  have hd := seedFromCoeffs_raw_d u (Nat.zero_le k)
  rw [iteratedDeriv_one] at ha hb
  rw [iteratedDeriv_zero] at hd
  refine ⟨?_,?_,?_⟩
  · rw [ha]
    have h := (hr (aIndex k ⟨0,by omega⟩)).trans (hc' _)
    simpa [iteratedDeriv_one] using h
  · rw [hb]
    have h := (hr (bIndex k ⟨0,by omega⟩)).trans (hc' _)
    simpa [iteratedDeriv_one] using h
  · rw [hd]
    have h := (hr (dIndex k ⟨0,by omega⟩)).trans (hc' _)
    simpa using h

theorem roundedSeed_sameRaw {k : ℕ} (u : SeedIndex k → ℝ) {S : Seed}
    (hS : S.Smooth k) (hS₀ : S.Centered) :
    SameRaw k (S+seedFromCoeffs k (u-seedToCoeffs k S)) (seedFromCoeffs k u) := by
  let Δ := seedFromCoeffs k (u-seedToCoeffs k S)
  let T := seedFromCoeffs k u
  have hd := seedFromCoeffs_smooth k (u-seedToCoeffs k S) k
  have hΔ₀ := seedFromCoeffs_centered k (u-seedToCoeffs k S)
  have hT₀ := seedFromCoeffs_centered k u
  intro i hi
  have q := coe_order_le hi
  constructor
  · change iteratedDeriv i (S.a+Δ.a) 0=iteratedDeriv i T.a 0
    rw [iteratedDeriv_add (hS.1.of_le q) (hd.1.of_le q)]
    by_cases h₀ : i=0
    · subst i; simp [Δ,T,hS₀.1,hΔ₀.1,hT₀.1]
    · have hs := seedFromCoeffs_raw_a (u-seedToCoeffs k S) (Nat.pos_of_ne_zero h₀) hi
      have ht := seedFromCoeffs_raw_a u (Nat.pos_of_ne_zero h₀) hi
      dsimp only [Δ,T]
      rw [hs,ht,Pi.sub_apply,seedToCoeffs_aIndex]
      simp [show i-1+1=i by omega]
  constructor
  · change iteratedDeriv i (S.b+Δ.b) 0=iteratedDeriv i T.b 0
    rw [iteratedDeriv_add (hS.2.1.of_le q) (hd.2.1.of_le q)]
    by_cases h₀ : i=0
    · subst i; simp [Δ,T,hS₀.2,hΔ₀.2,hT₀.2]
    · have hs := seedFromCoeffs_raw_b (u-seedToCoeffs k S) (Nat.pos_of_ne_zero h₀) hi
      have ht := seedFromCoeffs_raw_b u (Nat.pos_of_ne_zero h₀) hi
      dsimp only [Δ,T]
      rw [hs,ht,Pi.sub_apply,seedToCoeffs_bIndex]
      simp [show i-1+1=i by omega]
  constructor
  · change iteratedDeriv i (S.d+Δ.d) 0=iteratedDeriv i T.d 0
    rw [iteratedDeriv_add (hS.2.2.1.of_le q) (hd.2.2.1.of_le q)]
    dsimp only [Δ,T]
    rw [seedFromCoeffs_raw_d _ hi,seedFromCoeffs_raw_d u hi,Pi.sub_apply,seedToCoeffs_dIndex]
    ring
  · change iteratedDeriv i (S.v+Δ.v) 0=iteratedDeriv i T.v 0
    rw [iteratedDeriv_add (hS.2.2.2.of_le q) (hd.2.2.2.of_le q)]
    dsimp only [Δ,T]
    rw [seedFromCoeffs_raw_v _ hi,seedFromCoeffs_raw_v u hi,Pi.sub_apply,seedToCoeffs_vIndex]
    ring

end
end PaperI.CollarNet
