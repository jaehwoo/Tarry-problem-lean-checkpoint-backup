import PaperILean.Nov18CommonCollarPiece
import PaperILean.Nov18CommonRibbonNative

noncomputable section
namespace PaperI.SurfaceAssembly

open Set MeasureTheory BoundedCharacteristic CommonNullAssignment CommonTail

section
variable {k : ℕ} {σ ι : Type} [DecidableEq ι] {F : OriginalNullFamily k σ}
    {P δ M T Λ U B d₁ : ℝ}
    {z rt cp cf norm rp ap fp pack coord : ℕ}
    {labels : Finset ι} {rep : (NullScalarParameters k σ → ℝ) → ι → Plane}
    {fixed : ι → Fin 6 → ℝ}
    {X : OriginalNullModelInput F P δ M T Λ U B rt cp cf norm rp ap fp pack labels rep fixed}
    (R : OriginalCommonNullAssignment F P δ M T Λ U B d₁ (2*k+1) z rt cp cf norm rp ap fp pack coord labels rep fixed X)

/-- Source coefficients before the original fixed-label pullback. A phase may
have any original nuisance parameters, and the slot varies with the phase. -/
def originalNullEvent (source : Set (NullScalarParameters k σ → ℝ)) (i : ι)
    (A : NullScale) (allow : CertificateRoute → Prop) : Set (CoefficientSpace k) :=
  {J | ∃ p∈source, ∃ j : Fin R.bands.count, p ∘ Sum.inl=J ∧ i∈R.piece p j ∧
    R.tag j p=(A.L,A.W) ∧ allow (R.route j p)}

def parabolicRoute (r : CertificateRoute) : Prop := r=.cap ∨ r=.transverseCollar

theorem original_null_event_split (source : Set (NullScalarParameters k σ → ℝ)) (i : ι) (A : NullScale) :
    originalNullEvent R source i A (fun _ => True) =
    originalNullEvent R source i A parabolicRoute ∪
      originalNullEvent R source i A (fun r => ¬parabolicRoute r) := by
  ext J
  constructor
  · rintro ⟨p,hp,j,hJ,hi,hTag,_⟩
    by_cases hc : parabolicRoute (R.route j p)
    · exact Or.inl ⟨p,hp,j,hJ,hi,hTag,hc⟩
    · exact Or.inr ⟨p,hp,j,hJ,hi,hTag,hc⟩
  · rintro (⟨p,hp,j,hJ,hi,hTag,_⟩ | ⟨p,hp,j,hJ,hi,hTag,_⟩) <;>
      exact ⟨p,hp,j,hJ,hi,hTag,trivial⟩

/-- The tag is the actual tag of the unique piece to which the original
assignment sends the fixed label. -/
theorem active_at_scale {source : Set (NullScalarParameters k σ → ℝ)} {p : NullScalarParameters k σ → ℝ}
    (hp : p∈source) {i : ι} (hi : i∈X.active p) :
    ∃! j : Fin R.bands.count, i∈R.piece p j ∧
      ∃ A : NullScale, R.tag j p=(A.L,A.W) ∧
        p ∘ Sum.inl ∈originalNullEvent R source i A (fun _ => True) := by
  obtain ⟨j,hj,hu⟩ := (R.partition p i).mp hi
  obtain ⟨c⟩ := R.certificate p j ⟨i,hj⟩
  exact ⟨j,⟨hj,c.scale,c.tag_eq.symm,p,hp,j,rfl,hj,c.tag_eq.symm,trivial⟩,fun j' h => hu j' h.1⟩

theorem original_parabolic_event_members {source : Set (NullScalarParameters k σ → ℝ)}
    {i : ι} {A : NullScale} {m pp sp : ℕ}
    (sheet : ∀ p∈source, CollarH3.NullSheetData m (p ∘ Sum.inl) (F.E p) (F.root p) (F.slope p) P pp sp)
    {J : CoefficientSpace k} (hJ : J∈originalNullEvent R source i A parabolicRoute) :
    ∃ p : NullScalarParameters k σ → ℝ, ∃ j : Fin R.bands.count,
      p ∘ Sum.inl=J ∧ i∈R.piece p j ∧ parabolicRoute (R.route j p) ∧
      (R.tag j p).1*(R.tag j p).2=A.S ∧ (R.tag j p).1/(R.tag j p).2=A.K ∧
      CollarH3.NullSheetData m (p ∘ Sum.inl) (F.E p) (F.root p) (F.slope p) P pp sp := by
  obtain ⟨p,hp,j,h,hi,ht,hr⟩ := hJ
  exact ⟨p,j,h,hi,hr,by rw [ht]; rfl,by rw [ht]; rfl,sheet p hp⟩

end
end PaperI.SurfaceAssembly
