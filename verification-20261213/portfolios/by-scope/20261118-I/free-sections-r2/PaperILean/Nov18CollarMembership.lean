import PaperILean.Nov18CollarEndpoint
import PaperILean.Nov18CollarSlice
import PaperILean.Nov18CollarCutoff
import PaperILean.Nov18CollarNative
import PaperILean.Nov18CollarNativeGraphOutput

noncomputable section
namespace PaperI.CollarVolume

open Filter Set MeasureTheory OrderMSlice OrderMIncidence WideRibbon NullSlice
open ParentLift StrongAtlas StrongAtlasActualConstantColumn CollarNet CollarH3 CollarGraph CollarScalar
open scoped Topology

private theorem bounds_join {k D : ℕ} (hD : 6≤D) (j : GraphRows false D ↪ MonomialIndex k)
    (ψ : Tangent → Tangent) (Y : CoefficientSpace k) (w : MonomialIndex k → ℝ) {A B K : ℝ}
    (hA : A≤K) (hB : B≤K) (hw : ∀ i, 0≤w i) (hj : ∀ a, w (j a)=1)
    (hG : ∀ a, |restoreQuadratic hD false j ψ Y (j a)|≤A)
    (hS : ∀ i, i∉range j → |Y i|≤B*w i) :
    ∀ i, |restoreQuadratic hD false j ψ Y i|≤K*w i := by
  intro i
  by_cases h : i∈range j
  · obtain ⟨a,rfl⟩ := h
    rw [hj,mul_one]
    exact (hG a).trans hA
  · have hq : i∉range ((quadraticSlots hD false).trans j) := by
      rintro ⟨a,rfl⟩
      exact h ⟨_,rfl⟩
    rw [restoreQuadratic_other hD false j ψ Y i hq]
    exact (hS i h).trans (mul_le_mul_of_nonneg_right hB (hw i))

def baseRows {k : ℕ} (hk : 6≤k) : Fin 4 ↪ MonomialIndex k :=
  rowIndex .null (by decide : 2≤2) (by omega)
def liftRows {k r : ℕ} (hD : 6≤k-r) : Fin 4 ↪ MonomialIndex k :=
  rowIndex .null (by omega : 2≤r+2) (by omega)

def baseDomain {k : ℕ} (hk : 6≤k) (T : Seed) (L K η δ Bstar : ℝ) :
    Set (FreeCoordinates (rowIndex .null (by decide : 2≤2) (by omega : 2+1≤k))) :=
  let hm := (by decide : 2≤2)
  let hdeg := (by omega : 2+1≤k)
  let r := rowIndex .null hm hdeg
  let j := baseWideGraphSlots k hk
  collarDomain hm hdeg hk (baseRaw k hk T) j (tangentMap T)
    (centeredGraphRoot k ∘ baseParentParameters k)
    (wideOutputBox r hk j K (baseCollarRowWidth k hk L)) η δ Bstar

def liftDomain {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r) (T : Seed) (L K η δ Bstar : ℝ) :
    Set (FreeCoordinates (rowIndex .null (by omega : 2≤r+2) (by omega : (r+2)+1≤k))) :=
  let m := r+2
  let hm := (by dsimp [m]; omega : 2≤m)
  let hdeg := (by dsimp [m]; omega : m+1≤k)
  let p := rowIndex .null hm hdeg
  let j := liftedWideGraphSlots k r hr hrk hD
  collarDomain hm hdeg hD (liftedRaw k r hr hrk hD T) j (tangentMap T)
    (centeredGraphRoot (k-r) ∘ liftedParentParameters k r hr hrk)
    (wideOutputBox p hD j K (liftedCollarRowWidth k r hr hrk hD L)) η δ Bstar

theorem base_domain_at_endpoint {k : ℕ} (hk : 6≤k) (pp sp b : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ {P L H B K : ℝ}, 2≤P → 1≤L → 1≤H → P^pp≤H →
      C*H^(6*k)≤K → B≤K → ∀ (a : SeedIndex k → ℝ), (∀ i, |a i|≤H) →
      let T := seedFromCoeffs k a
      1/2≤T.jac 0 →
      ∀ u : FreeCoordinates (baseRows hk),
      let F := zeroNormal _ u
      ∀ c : Tangent → ℝ, PhysicalEndpoint 2 F c P pp sp →
        ScalarTaylorBounds F c T L B → (P^b)⁻¹≤|seedQuadratic k hk T c| →
        u∈baseDomain hk T L K (P^pp)⁻¹ (P^(b+chi k+pp*((k-2)^2+2)))⁻¹ (P^pp) := by
  obtain ⟨C,hC,hgraph⟩ := base_restored_graph_intervals hk
  refine ⟨C,hC,?_⟩
  intro P L H B K hP hL hH hPe hG hB a ha
  dsimp only
  intro hJ u c hPnt hW hQ
  let T := seedFromCoeffs k a
  let F := zeroNormal (rowIndex .null (by decide : 2≤2) (by omega : 2+1≤k)) u
  have hp : 0<P := by linarith
  have hκ := hPnt.pivot_ne hp
  have hκI : |(originalNormalPhase F 2 0)⁻¹|≤H := by
    rw [abs_inv]
    exact (inv_anti₀ (by positivity) hPnt.κlower).trans (by simpa only [inv_inv] using hPe)
  obtain ⟨hReg,h0,heq⟩ := hPnt.base_root hp
  obtain ⟨hRaw,hDet⟩ := baseRaw_cutoff hk pp b hP (seedFromCoeffs_smooth ..) (seedFromCoeffs_centered ..)
    hJ F c (hPnt.cSmooth.of_le (by exact_mod_cast (show 2≤2*k by omega))) hPnt.cCenter hPnt.cFlat
    hPnt.cZZ hPnt.root hκ hPnt.κupper hQ
  refine ⟨⟨hRaw,hReg⟩,h0,hPnt.κlower,hDet,hPnt.Bnorm,?_,hPnt.mixed_ne (by decide) hp⟩
  apply collar_output_in_box
  apply bounds_join hk _ _ _ _ hG hB (base_width_nonneg hk (by linarith)) (base_width_graph hk L)
  · exact hgraph a hH ha (by linarith) F (hPnt.Bnorm.trans hPe) hκ hκI c hPnt.cCenter hPnt.cFlat hPnt.root
  · exact base_scalar_native hk F c (seedFromCoeffs_smooth ..) (seedFromCoeffs_centered ..) heq hW

theorem lift_domain_at_endpoint {k r : ℕ} (hr : 1≤r) (hrk : r≤k) (hD : 6≤k-r)
    (hord : k+2≤2*(k-r)) (pp sp b : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∃ q : ℕ, ∀ {P L H B K : ℝ}, 2≤P → 1≤L → 1≤H → P^pp≤H →
      C*H^(6*(k-r))≤K → B≤K → ∀ (a : SeedIndex k → ℝ), (∀ i, |a i|≤H) →
      let T := seedFromCoeffs k a
      1/2≤T.jac 0 →
      ∀ u : FreeCoordinates (liftRows hD),
      let F := zeroNormal _ u
      ∀ c : Tangent → ℝ, PhysicalEndpoint (r+2) F c P pp sp →
        ScalarTaylorBounds F c T L B → (P^b)⁻¹≤|seedQuadratic (k-r) hD T c| →
        u∈liftDomain hr hrk hD T L K (P^pp)⁻¹ (P^q)⁻¹ (P^pp) := by
  obtain ⟨C,hC,hgraph⟩ := lifted_restored_graph_intervals hr hrk hD
  obtain ⟨q,hq⟩ := liftedRaw_cutoff hr hrk hD hord pp b
  refine ⟨C,hC,q,?_⟩
  intro P L H B K hP hL hH hPe hG hB a ha
  dsimp only
  intro hJ u c hPnt hW hQ
  let T := seedFromCoeffs k a
  let F := zeroNormal (rowIndex .null (by omega : 2≤r+2) (by omega : (r+2)+1≤k)) u
  have hp : 0<P := by linarith
  have hκ := hPnt.pivot_ne hp
  have hκI : |(originalNormalPhase F (r+2) 0)⁻¹|≤H := by
    rw [abs_inv]
    exact (inv_anti₀ (by positivity) hPnt.κlower).trans (by simpa only [inv_inv] using hPe)
  have hroot : ∀ᶠ v in 𝓝 (0:Tangent), originalNormalPhase F (r+1) ![c v,v 0,v 1]=0 := by
    simpa only [show r+2-1=r+1 by omega] using hPnt.root
  obtain ⟨hReg,h0,heq⟩ := hPnt.lifted_root hr hrk hp
  obtain ⟨hRaw,hDet⟩ := hq hP (seedFromCoeffs_smooth ..) (seedFromCoeffs_centered ..)
    hJ F c (hPnt.cSmooth.of_le (by exact_mod_cast (show 2≤2*k by omega))) hPnt.cCenter hPnt.cFlat
    hPnt.cZZ hroot hκ hPnt.κupper hQ
  refine ⟨⟨hRaw,hReg⟩,h0,hPnt.κlower,hDet,hPnt.Bnorm,?_,hPnt.mixed_ne (by omega) hp⟩
  apply collar_output_in_box
  apply bounds_join hD _ _ _ _ hG hB (lifted_width_nonneg hr hrk hD (by linarith))
    (lifted_width_graph hr hrk hD L)
  · exact hgraph a hH ha (by linarith) F (hPnt.Bnorm.trans hPe) hκ hκI c hPnt.cCenter hPnt.cFlat hroot
  · exact lifted_scalar_native hr hrk hD F c hPnt.cSmooth (seedFromCoeffs_smooth ..)
      (seedFromCoeffs_centered ..) heq hW

end PaperI.CollarVolume
