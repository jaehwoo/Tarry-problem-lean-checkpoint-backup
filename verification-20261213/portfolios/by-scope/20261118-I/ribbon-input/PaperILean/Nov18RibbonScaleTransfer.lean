import PaperILean.VerticalRibbonPhysicalEndpoint

/-! Coordinate windows may vary across the phases in one original assigned piece.
Transfer the actual endpoint and its seed to common comparable coordinate
lengths before integrating coefficient volume. -/

noncomputable section
namespace PaperI.CommonTail
open WideRibbon VerticalRibbon NullSlice StrongAtlasActualConstantColumn
open scoped Topology

structure ComparableRibbonScales (r w H w' H' : ℝ) : Prop where
  one : 1 ≤ r
  wpos : 0 < w
  Hpos : 0 < H
  wp : 0 < w'
  Hp : 0 < H'
  wOld : w ≤ r*w'
  hOld : H ≤ r*H'
  wNew : w' ≤ r*w
  hNew : H' ≤ r*H

private theorem bounded_weight {r a b a' b' : ℝ} {i j N : ℕ}
    (hr : 1≤r) (ha : 0≤a) (hb : 0≤b) (ha' : 0≤a') (hb' : 0≤b')
    (h1 : a'≤r*a) (h2 : b'≤r*b) (hij : i+j≤N) :
    a'^i*b'^j ≤ r^N*(a^i*b^j) := by
  calc
    _ ≤ (r*a)^i*(r*b)^j := mul_le_mul (pow_le_pow_left₀ ha' h1 i)
      (pow_le_pow_left₀ hb' h2 j) (pow_nonneg hb' _) (by positivity)
    _ = r^(i+j)*(a^i*b^j) := by rw [mul_pow,mul_pow,pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hij) (by positivity)

private theorem transfer_row {r a b a' b' z B : ℝ} {i j N : ℕ}
    (X : ComparableRibbonScales r a b a' b') (hz : 0≤z)
    (hij : i+j≤N) (h : z*(a^i*b^j)≤B) :
    z*(a'^i*b'^j)≤r^N*B := by
  have hr : 0≤r := zero_le_one.trans X.one
  calc
    _ ≤ z*(r^N*(a^i*b^j)) := mul_le_mul_of_nonneg_left
      (bounded_weight X.one X.wpos.le X.Hpos.le X.wp.le X.Hp.le X.wNew X.hNew hij) hz
    _ = r^N*(z*(a^i*b^j)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private theorem seed_orders {J : ℕ} (i : SeedOrder J) :
    derivativeOrder i ≤ max 1 J ∧ countOrder i ≤ 2 := by
  rcases i with _|i
  · simp [derivativeOrder,countOrder]
  · have := i.isLt
    change i.val+2≤max 1 J ∧ 2≤2
    omega

private theorem transfer_seed {r w H w' H' M z : ℝ} {J N : ℕ}
    (X : ComparableRibbonScales r w H w' H') (hM : 0≤M) (hz : 0≤z)
    (hN : max 1 J≤N) (i : SeedOrder J)
    (h : z*H^derivativeOrder i≤M*w*H^countOrder i) :
    z*H'^derivativeOrder i≤(r^(N+3)*M)*w'*H'^countOrder i := by
  have hr : 0≤r := zero_le_one.trans X.one
  have h₁ := transfer_row (i:=0) (j:=derivativeOrder i) (N:=N) X hz
    (by simpa using (seed_orders i).1.trans hN) (by simpa using h)
  simp only [pow_zero,one_mul] at h₁
  have h₂ := bounded_weight (i:=1) (j:=countOrder i) (N:=3) X.one X.wp.le X.Hp.le
    X.wpos.le X.Hpos.le X.wOld X.hOld (by have := (seed_orders i).2; omega)
  simp only [pow_one] at h₂
  calc
    _ ≤ r^N*(M*w*H^countOrder i) := h₁
    _ = (r^N*M)*(w*H^countOrder i) := by ring
    _ ≤ (r^N*M)*(r^3*(w'*H'^countOrder i)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by rw [pow_add]; ring

private theorem transfer_prepared {k N : ℕ} {F : CoefficientSpace k} {c : Tangent → ℝ}
    {old : ℝ → ℝ} {r w H w' H' M B : ℝ}
    (X : ComparableRibbonScales r w H w' H') (hN : 2*k≤N) (hN1 : 1≤N)
    (hM : 0≤M) (hB : 0≤B) (h : PreparedWideWidths F c old w H M (B*w) B) :
    PreparedWideWidths F c old w' H' (r^(N+3)*M) ((r^(N+2)*B)*w') (r^(N+2)*B) := by
  have hr : 0≤r := zero_le_one.trans X.one
  have hw := X.wp.le
  have hh := X.Hpos.le
  have hB' : r^N*B≤r^(N+2)*B :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ X.one (by omega)) hB
  refine ⟨h.old_smooth,h.old_centered,?_,?_,h.curvature_smooth,?_,?_,?_⟩
  · intro i
    exact transfer_seed X hM (abs_nonneg _) (by omega : max 1 k≤N) i (h.old_jet i)
  · intro n hn hnk i j hij
    exact (transfer_row X (abs_nonneg _) (hij.trans hN)
      (h.positive_restriction n hn hnk i j hij)).trans hB'
  · intro i j hij
    exact (transfer_row X (abs_nonneg _) (hij.trans hN) (h.curvature i j hij)).trans hB'
  · intro j hj
    have h₁ := transfer_row (i:=0) (j:=j) X (abs_nonneg _) (by omega : 0+j≤N)
      (by simpa using h.parent_pure j hj)
    simp only [pow_zero,one_mul] at h₁
    calc
      _ ≤ r^N*(B*w*H) := h₁
      _ ≤ r^N*(B*(r*w')*(r*H')) := by gcongr <;> first | exact X.wOld | exact X.hOld
      _ = _ := by rw [pow_add]; ring
  · intro i j hi hij
    calc
      _ ≤ r^N*(B*w) := transfer_row X (abs_nonneg _) (hij.trans hN) (h.parent_mixed i j hi hij)
      _ ≤ r^N*(B*(r*w')) := by gcongr; exact X.wOld
      _ = (r^(N+1)*B)*w' := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ X.one (by omega)) hB) X.wp.le

/-- The same native endpoint in comparable coordinate widths with uniform conditioning loss. -/
theorem wide_endpoint_comparable {k m ps pw pp sp b : ℕ} {F : CoefficientSpace k}
    {c : Tangent → ℝ} {old : ℝ → ℝ} {P w H w' H' : ℝ} (hP : 1≤P)
    (X : ComparableRibbonScales (P^b) w H w' H')
    (h : WideEndpointData m F c old P w H ps pw pp sp) :
    WideEndpointData m F c old P w' H' (b*(2*k+4+3)+ps) (b*(2*k+4+2)+pw) pp sp := by
  have hp := transfer_prepared (N:=2*k+4) X (by omega) (by omega)
    (show 0≤P^ps by positivity) (show 0≤P^pw by positivity) h.prepared
  rw [← pow_mul,← pow_add,← pow_mul,← pow_add] at hp
  exact { h with prepared := hp }

/-- The vertical seed coefficient retains its aspect normalization after changing coordinates. -/
theorem vertical_endpoint_comparable {k m ps pw pp sp b : ℕ} {F : CoefficientSpace k}
    {c : Tangent → ℝ} {old : ℝ → ℝ} {P w H w' H' : ℝ} (hP : 1≤P)
    (X : ComparableRibbonScales (P^b) w H w' H')
    (h : VerticalEndpointData m F c old P w H (P^ps*(H/w)) pw pp sp) :
    VerticalEndpointData m F c old P w' H' (P^(b*(2*k+4+5)+ps)*(H'/w'))
      (b*(2*k+4+2)+pw) pp sp := by
  let N := 2*k+4
  let r := P^b
  have hw := X.wpos
  have hh := X.Hpos
  have hNorm : r^(N+3)*(P^ps*(H/w))≤P^(b*(N+5)+ps)*(H'/w') := by
    have hR : 0<r := zero_lt_one.trans_le X.one
    have hFrac : H/w≤r^2*(H'/w') := by
      apply (div_le_iff₀ X.wpos).mpr
      rw [show r^2*(H'/w')*w=(r^2*H'*w)/w' by ring,le_div_iff₀ X.wp]
      calc H*w' ≤ (r*H')*(r*w) := mul_le_mul X.hOld X.wNew X.wp.le
               (mul_nonneg hR.le X.Hp.le)
           _ = _ := by ring
    calc
      _ ≤ r^(N+3)*(P^ps*(r^2*(H'/w'))) := by gcongr
      _ = _ := by rw [pow_add P _ ps,pow_mul]; dsimp [r]; ring_nf
  have hp := transfer_prepared (N:=N) X (by dsimp [N]; omega) (by dsimp [N]; omega)
    (show 0≤P^ps*(H/w) by positivity) (show 0≤P^pw by positivity) h.prepared
  have hWidth : r^(N+2)*P^pw=P^(b*(N+2)+pw) := by rw [pow_add P (b*(N+2)) pw,pow_mul]
  have hSeed (J : ℕ) (hJ : J≤2*(k-m+2)) (i : SeedOrder J) :
      |iteratedDeriv (derivativeOrder i) old 0| * H'^derivativeOrder i ≤
        (P^(b*(N+5)+ps)*(H'/w'))*w'*H'^countOrder i := by
    have h₀ := transfer_seed X (show 0≤P^ps*(H/w) by positivity) (abs_nonneg _)
      (by dsimp [N]; omega : max 1 J≤N) i (h.seedOrders J hJ i)
    exact h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNorm X.wp.le)
      (pow_nonneg X.Hp.le _))
  rw [show (P^b)^(N+2)*P^pw=P^(b*(N+2)+pw) from hWidth] at hp
  refine { h with prepared := {hp with old_jet := ?_}, seedOrders := hSeed }
  intro i
  exact (hp.old_jet i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNorm X.wp.le)
    (pow_nonneg X.Hp.le _))

end PaperI.CommonTail
