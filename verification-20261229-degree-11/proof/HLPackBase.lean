import SXVNat

/-! II1455–1457. Encode the three exponents up to eleven by a mixed-radix
substitution. Separation of digits follows from an upper bound for the
sum of all coefficients of the expanded product. All operations below are
exact in the logical kernel. -/
namespace PaperII.Finite11.Pack
open PaperI PaperII.SVChart

def weight (e : ExponentTriple) : ℕ := e.1 + 12 * e.2.1 + 144 * e.2.2
def bounded (n : ℕ) (e : ExponentTriple) : Prop :=
  e.1 ≤ n ∧ e.2.1 ≤ n ∧ e.2.2 ≤ n

theorem unique {e f : ExponentTriple} (he : bounded 11 e) (hf : bounded 11 f) :
    weight e = weight f ↔ e = f := by
  refine ⟨fun h => ?_,congrArg weight⟩
  unfold bounded at he hf
  unfold weight at h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

def val (B : ℕ) : List NTerm → ℕ
  | [] => 0
  | (e,a)::p => a * B ^ weight e + val B p

def coeff (e : ExponentTriple) : List NTerm → ℕ
  | [] => 0
  | (f,a)::p => (if f = e then a else 0) + coeff e p

def liftTerm (f : ExponentTriple) (a : ℕ) (u : NTerm) : NTerm :=
  (addTriple f u.1,a*u.2)

def timesN : List NTerm → List NTerm → List NTerm
  | [],_ => []
  | (f,a)::p, q => q.map (liftTerm f a) ++ timesN p q

def expand : List (List NTerm) → List NTerm
  | [] => [((0,0,0),1)]
  | p::ps => timesN p (expand ps)

def product (B : ℕ) : List (List NTerm) → ℕ
  | [] => 1
  | p::ps => val B p * product B ps

theorem val_append (B : ℕ) (p q : List NTerm) : val B (p ++ q) = val B p + val B q := by
  induction p with
  | nil => simp [val]
  | cons a p ih => rcases a with ⟨e,a⟩; simp [val,ih,add_assoc]

theorem coeff_append (e : ExponentTriple) (p q : List NTerm) :
    coeff e (p ++ q) = coeff e p + coeff e q := by
  induction p with
  | nil => simp [coeff]
  | cons a p ih => rcases a with ⟨f,a⟩; simp [coeff,ih,add_assoc]

theorem val_lift (B a : ℕ) (f : ExponentTriple) (q : List NTerm) :
    val B (q.map (liftTerm f a)) = (a * B ^ weight f) * val B q := by
  induction q with
  | nil => simp [val]
  | cons t p ih =>
    rcases t with ⟨g,b⟩
    change a*b * B ^ weight (addTriple f g) + val B (p.map (liftTerm f a)) = _
    have hw : weight (addTriple f g) = weight f + weight g := by
      unfold weight addTriple; dsimp; ring
    rw [ih,val,hw,pow_add]
    ring

theorem coeff_lift (a : ℕ) (f e : ExponentTriple) (q : List NTerm) :
    coeff e (q.map (liftTerm f a)) =
    if tripleLE f e then a * coeff (subtractTriple e f) q else 0 := by
  induction q with
  | nil => simp [coeff]
  | cons t p ih =>
    rcases t with ⟨g,b⟩
    change (if addTriple f g = e then a*b else 0) + coeff e (p.map (liftTerm f a)) = _
    rw [ih]
    by_cases h : tripleLE f e
    · have hiff : addTriple f g = e ↔ g = subtractTriple e f := by
        simp only [addTriple,subtractTriple,Prod.ext_iff]
        unfold tripleLE at h
        omega
      simp only [if_pos h,hiff,coeff,mul_add]
      split <;> simp
    · have ne : addTriple f g ≠ e := by
        rintro rfl
        exact h ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
      simp [h,ne]

theorem val_times (B : ℕ) (p q : List NTerm) :
    val B (timesN p q) = val B p * val B q := by
  induction p with
  | nil => simp [timesN,val]
  | cons t p ih =>
    rcases t with ⟨f,a⟩
    rw [timesN,val_append,val_lift,ih,val,add_mul]

theorem coeff_times (e : ExponentTriple) (p q : List NTerm) :
    coeff e (timesN p q) = stepN p (fun x => coeff x q) e := by
  induction p with
  | nil => simp [timesN,coeff,stepN]
  | cons t p ih =>
    rcases t with ⟨f,a⟩
    rw [timesN,coeff_append,coeff_lift,ih,stepN]
    by_cases ha : a = 0 <;> simp [ha]

theorem val_expand (B : ℕ) (ps : List (List NTerm)) :
    val B (expand ps) = product B ps := by
  induction ps with
  | nil => simp [expand,product,val,weight]
  | cons p ps ih => rw [expand,product,val_times,ih]

theorem coeff_expand (e : ExponentTriple) (ps : List (List NTerm)) :
    coeff e (expand ps) = treeN ps e := by
  induction ps generalizing e with
  | nil => simp [expand,treeN,coeff,eq_comm]
  | cons p ps ih =>
    rw [expand,treeN,coeff_times]
    exact congrArg (fun f => stepN p f e) (funext ih)

theorem bounded_times {p q : List NTerm} {n : ℕ} (hp : ∀ a ∈ p, bounded 1 a.1)
    (hq : ∀ a ∈ q, bounded n a.1) : ∀ a ∈ timesN p q, bounded (n+1) a.1 := by
  induction p with
  | nil => simp [timesN]
  | cons t p ih =>
    rcases t with ⟨f,a⟩
    rw [timesN]
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      have h₁ : bounded 1 f := hp (f,a) List.mem_cons_self
      have h₂ := hq _ hv
      unfold bounded at h₁ h₂
      simp only [liftTerm,addTriple,bounded]
      omega
    · exact ih (fun b hb => hp b (List.mem_cons_of_mem _ hb)) u h

theorem bounded_expand (ps : List (List NTerm)) (h : ∀ p ∈ ps, ∀ a ∈ p, bounded 1 a.1) :
    ∀ a ∈ expand ps, bounded ps.length a.1 := by
  induction ps with
  | nil => simp [expand,bounded]
  | cons p ps ih =>
    rw [expand,List.length_cons]
    exact bounded_times (h p List.mem_cons_self) (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))

theorem coeff_le (e : ExponentTriple) (p : List NTerm) : coeff e p ≤ val 1 p := by
  induction p with
  | nil => simp [coeff,val]
  | cons t p ih =>
    rcases t with ⟨f,a⟩
    simp only [coeff,val,one_pow,mul_one]
    exact Nat.add_le_add (by split <;> omega) ih


#print axioms unique
#print axioms val_append
#print axioms coeff_append
#print axioms val_lift
#print axioms coeff_lift
#print axioms val_times
#print axioms coeff_times
#print axioms val_expand
#print axioms coeff_expand
#print axioms bounded_times
#print axioms bounded_expand
#print axioms coeff_le
end PaperII.Finite11.Pack
