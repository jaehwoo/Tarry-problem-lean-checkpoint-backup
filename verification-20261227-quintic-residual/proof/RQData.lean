import VSparse

/-! Supplement 1056–1174. Literal rows in the printed order.
The affine coefficient formula and input ordering are shared with Paper I. -/
open scoped BigOperators
namespace PaperII.RChart
open PaperI PaperI.IntegerRows
open PaperII.VChart (inputIndex inputEquiv inputEquiv_apply treeEntry treeEntry_eq rationalEntry
  source_entry_eq_pullback rationalEntry_cast_entry abs_det_cast_of_rational atZeroInt scaled_int_det)

inductive Model | Mf | Pf | Cf | Pa | Me | Le | Ce | Md | Cd
  deriving DecidableEq, Fintype

def sampleCount : Model → ℕ
  | .Ce => 3
  | _ => 4

section Rows
local instance : DecidableEq (MonomialIndex 5) := by
  unfold MonomialIndex
  infer_instance

def literalRows : (m : Model) → Fin 55 → Fin (sampleCount m) × MonomialIndex 5
  | .Mf => ![(⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 12),
    (⟨0,by decide⟩, inputIndex 23),
    (⟨0,by decide⟩, inputIndex 39),
    (⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 7),
    (⟨0,by decide⟩, inputIndex 11),
    (⟨0,by decide⟩, inputIndex 15),
    (⟨0,by decide⟩, inputIndex 22),
    (⟨0,by decide⟩, inputIndex 27),
    (⟨0,by decide⟩, inputIndex 38),
    (⟨0,by decide⟩, inputIndex 44),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 8),
    (⟨0,by decide⟩, inputIndex 17),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 12),
    (⟨1,by decide⟩, inputIndex 23),
    (⟨1,by decide⟩, inputIndex 39),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 7),
    (⟨1,by decide⟩, inputIndex 11),
    (⟨1,by decide⟩, inputIndex 15),
    (⟨1,by decide⟩, inputIndex 22),
    (⟨1,by decide⟩, inputIndex 27),
    (⟨1,by decide⟩, inputIndex 38),
    (⟨1,by decide⟩, inputIndex 44),
    (⟨1,by decide⟩, inputIndex 8),
    (⟨1,by decide⟩, inputIndex 17),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 5),
    (⟨2,by decide⟩, inputIndex 12),
    (⟨2,by decide⟩, inputIndex 23),
    (⟨2,by decide⟩, inputIndex 39),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 7),
    (⟨2,by decide⟩, inputIndex 15),
    (⟨2,by decide⟩, inputIndex 27),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 5),
    (⟨3,by decide⟩, inputIndex 12),
    (⟨3,by decide⟩, inputIndex 23),
    (⟨3,by decide⟩, inputIndex 39),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 7),
    (⟨3,by decide⟩, inputIndex 15),
    (⟨3,by decide⟩, inputIndex 27)]
  | .Pf => ![(⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 12),
    (⟨0,by decide⟩, inputIndex 23),
    (⟨0,by decide⟩, inputIndex 39),
    (⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 11),
    (⟨0,by decide⟩, inputIndex 22),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 7),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 15),
    (⟨0,by decide⟩, inputIndex 27),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 14),
    (⟨0,by decide⟩, inputIndex 8),
    (⟨0,by decide⟩, inputIndex 17),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 12),
    (⟨1,by decide⟩, inputIndex 23),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 11),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 7),
    (⟨1,by decide⟩, inputIndex 15),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 8),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 5),
    (⟨2,by decide⟩, inputIndex 12),
    (⟨2,by decide⟩, inputIndex 23),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 11),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 7),
    (⟨2,by decide⟩, inputIndex 15),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 8),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 5),
    (⟨3,by decide⟩, inputIndex 12),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 4),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 7)]
  | .Cf => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 7),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 11),
    (⟨0,by decide⟩, inputIndex 12),
    (⟨0,by decide⟩, inputIndex 8),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 14),
    (⟨0,by decide⟩, inputIndex 15),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 21),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 7),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 11),
    (⟨1,by decide⟩, inputIndex 12),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 5),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 7),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 11),
    (⟨2,by decide⟩, inputIndex 12),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 4),
    (⟨3,by decide⟩, inputIndex 5),
    (⟨3,by decide⟩, inputIndex 6),
    (⟨3,by decide⟩, inputIndex 7),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 10),
    (⟨3,by decide⟩, inputIndex 11),
    (⟨3,by decide⟩, inputIndex 12)]
  | .Pa => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 34),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 11),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 24),
    (⟨0,by decide⟩, inputIndex 7),
    (⟨0,by decide⟩, inputIndex 12),
    (⟨0,by decide⟩, inputIndex 14),
    (⟨0,by decide⟩, inputIndex 8),
    (⟨0,by decide⟩, inputIndex 16),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 13),
    (⟨1,by decide⟩, inputIndex 7),
    (⟨1,by decide⟩, inputIndex 12),
    (⟨1,by decide⟩, inputIndex 8),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 5),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 13),
    (⟨2,by decide⟩, inputIndex 7),
    (⟨2,by decide⟩, inputIndex 8),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 4),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 5),
    (⟨3,by decide⟩, inputIndex 6)]
  | .Me => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 8),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 16),
    (⟨0,by decide⟩, inputIndex 24),
    (⟨0,by decide⟩, inputIndex 34),
    (⟨0,by decide⟩, inputIndex 35),
    (⟨0,by decide⟩, inputIndex 40),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 8),
    (⟨1,by decide⟩, inputIndex 13),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 20),
    (⟨1,by decide⟩, inputIndex 16),
    (⟨1,by decide⟩, inputIndex 24),
    (⟨1,by decide⟩, inputIndex 34),
    (⟨1,by decide⟩, inputIndex 35),
    (⟨1,by decide⟩, inputIndex 40),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 13),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 24),
    (⟨2,by decide⟩, inputIndex 34),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 6),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 13),
    (⟨3,by decide⟩, inputIndex 19),
    (⟨3,by decide⟩, inputIndex 24),
    (⟨3,by decide⟩, inputIndex 34)]
  | .Le => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 34),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 24),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 7),
    (⟨0,by decide⟩, inputIndex 8),
    (⟨0,by decide⟩, inputIndex 11),
    (⟨0,by decide⟩, inputIndex 14),
    (⟨0,by decide⟩, inputIndex 16),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 34),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 13),
    (⟨1,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 7),
    (⟨1,by decide⟩, inputIndex 8),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 34),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 13),
    (⟨2,by decide⟩, inputIndex 5),
    (⟨2,by decide⟩, inputIndex 7),
    (⟨2,by decide⟩, inputIndex 8),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 19),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 4),
    (⟨3,by decide⟩, inputIndex 6)]
  | .Ce => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 34),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 24),
    (⟨0,by decide⟩, inputIndex 35),
    (⟨0,by decide⟩, inputIndex 40),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 7),
    (⟨0,by decide⟩, inputIndex 8),
    (⟨0,by decide⟩, inputIndex 11),
    (⟨0,by decide⟩, inputIndex 14),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 34),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 13),
    (⟨1,by decide⟩, inputIndex 20),
    (⟨1,by decide⟩, inputIndex 24),
    (⟨1,by decide⟩, inputIndex 35),
    (⟨1,by decide⟩, inputIndex 40),
    (⟨1,by decide⟩, inputIndex 5),
    (⟨1,by decide⟩, inputIndex 7),
    (⟨1,by decide⟩, inputIndex 8),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 34),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 13),
    (⟨2,by decide⟩, inputIndex 20),
    (⟨2,by decide⟩, inputIndex 24),
    (⟨2,by decide⟩, inputIndex 35),
    (⟨2,by decide⟩, inputIndex 40),
    (⟨2,by decide⟩, inputIndex 5),
    (⟨2,by decide⟩, inputIndex 7)]
  | .Md => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 34),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 24),
    (⟨0,by decide⟩, inputIndex 5),
    (⟨0,by decide⟩, inputIndex 8),
    (⟨0,by decide⟩, inputIndex 11),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 34),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 13),
    (⟨1,by decide⟩, inputIndex 20),
    (⟨1,by decide⟩, inputIndex 24),
    (⟨1,by decide⟩, inputIndex 5),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 34),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 13),
    (⟨2,by decide⟩, inputIndex 20),
    (⟨2,by decide⟩, inputIndex 5),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 19),
    (⟨3,by decide⟩, inputIndex 34),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 4),
    (⟨3,by decide⟩, inputIndex 6),
    (⟨3,by decide⟩, inputIndex 10),
    (⟨3,by decide⟩, inputIndex 13),
    (⟨3,by decide⟩, inputIndex 20)]
  | .Cd => ![(⟨0,by decide⟩, inputIndex 0),
    (⟨0,by decide⟩, inputIndex 3),
    (⟨0,by decide⟩, inputIndex 9),
    (⟨0,by decide⟩, inputIndex 19),
    (⟨0,by decide⟩, inputIndex 34),
    (⟨0,by decide⟩, inputIndex 1),
    (⟨0,by decide⟩, inputIndex 2),
    (⟨0,by decide⟩, inputIndex 4),
    (⟨0,by decide⟩, inputIndex 6),
    (⟨0,by decide⟩, inputIndex 10),
    (⟨0,by decide⟩, inputIndex 13),
    (⟨0,by decide⟩, inputIndex 20),
    (⟨0,by decide⟩, inputIndex 24),
    (⟨0,by decide⟩, inputIndex 35),
    (⟨0,by decide⟩, inputIndex 40),
    (⟨1,by decide⟩, inputIndex 0),
    (⟨1,by decide⟩, inputIndex 3),
    (⟨1,by decide⟩, inputIndex 9),
    (⟨1,by decide⟩, inputIndex 19),
    (⟨1,by decide⟩, inputIndex 34),
    (⟨1,by decide⟩, inputIndex 1),
    (⟨1,by decide⟩, inputIndex 2),
    (⟨1,by decide⟩, inputIndex 4),
    (⟨1,by decide⟩, inputIndex 6),
    (⟨1,by decide⟩, inputIndex 10),
    (⟨1,by decide⟩, inputIndex 13),
    (⟨1,by decide⟩, inputIndex 20),
    (⟨1,by decide⟩, inputIndex 24),
    (⟨1,by decide⟩, inputIndex 35),
    (⟨2,by decide⟩, inputIndex 0),
    (⟨2,by decide⟩, inputIndex 3),
    (⟨2,by decide⟩, inputIndex 9),
    (⟨2,by decide⟩, inputIndex 19),
    (⟨2,by decide⟩, inputIndex 34),
    (⟨2,by decide⟩, inputIndex 1),
    (⟨2,by decide⟩, inputIndex 2),
    (⟨2,by decide⟩, inputIndex 4),
    (⟨2,by decide⟩, inputIndex 6),
    (⟨2,by decide⟩, inputIndex 10),
    (⟨2,by decide⟩, inputIndex 13),
    (⟨2,by decide⟩, inputIndex 20),
    (⟨2,by decide⟩, inputIndex 24),
    (⟨3,by decide⟩, inputIndex 0),
    (⟨3,by decide⟩, inputIndex 3),
    (⟨3,by decide⟩, inputIndex 9),
    (⟨3,by decide⟩, inputIndex 19),
    (⟨3,by decide⟩, inputIndex 34),
    (⟨3,by decide⟩, inputIndex 1),
    (⟨3,by decide⟩, inputIndex 2),
    (⟨3,by decide⟩, inputIndex 4),
    (⟨3,by decide⟩, inputIndex 6),
    (⟨3,by decide⟩, inputIndex 10),
    (⟨3,by decide⟩, inputIndex 13),
    (⟨3,by decide⟩, inputIndex 20),
    (⟨3,by decide⟩, inputIndex 24)]

theorem literalRows_injective (m : Model) : Function.Injective (literalRows m) := by
  cases m <;> unfold Function.Injective <;> decide +kernel

def normalizedStateQ (m : Model) (t : ℚ) : Fin 6 → ℚ :=
  match m with
  | .Mf => ![t,0,0,0,0,t]
  | .Pf => ![0,t,t^2/2,0,0,t]
  | .Pa => ![2*t,0,t^2,0,t,0]
  | .Me => ![0,t,0,0,t,0]
  | .Le => ![t,t^2/2,t^2/2,t,t,0]
  | .Md => ![0,0,t,t,t^2/2,t]
  | .Cf | .Ce | .Cd => ![t,t^2/2,t^3/6,t,t^2/2,t]

def modelStatesQ (m : Model) (t : Fin (sampleCount m)) : Fin 6 → ℚ :=
  normalizedStateQ m t.val

noncomputable def modelStates (m : Model) (t : Fin (sampleCount m)) : Fin 6 → ℝ :=
  fun j => (modelStatesQ m t j : ℝ)

noncomputable def minorMatrix (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) : Matrix (Fin 55) (Fin 55) ℝ :=
  fun i j => SamplingScaling.entry 5
    (SamplingScaling.sourceShift (h (literalRows m i).1))
    (SamplingScaling.sourceLinear (h (literalRows m i).1))
    (literalRows m i).2 (inputEquiv j)

def expectedQ : Model → ℚ
  | .Mf => 5546527766851092480
  | .Pf => 10983370863150
  | .Cf => 330176000/6561
  | .Pa => 772886014477410984630681600
  | .Me => 5546527766851092480
  | .Le => 17433922005
  | .Ce => 487/1161683025219092623645605888
  | .Md => 1150471189139816448000
  | .Cd => 310841/2821109907456

noncomputable def expected (m : Model) : ℝ := (expectedQ m : ℝ)

theorem expected_pos (m : Model) : 0 < expected m := by
  cases m <;> norm_num [expected, expectedQ]

def exponents : Model → Fin 3 → ℕ
  | .Mf => ![26,114,14]
  | .Pf => ![24,70,32]
  | .Cf => ![17,50,56]
  | .Pa => ![24,32,70]
  | .Me => ![26,14,114]
  | .Le => ![24,24,84]
  | .Ce => ![23,27,107]
  | .Md => ![16,24,103]
  | .Cd => ![17,18,120]

theorem rowExponentSums (m : Model) :
    (fun a : Fin 3 => ∑ i : Fin 55, (((literalRows m i).2).val a).val) = exponents m := by
  cases m <;> decide +kernel

end Rows
noncomputable local instance (k : ℕ) : DecidableEq (MonomialIndex k) := Classical.decEq _
noncomputable def rationalMatrix (m : Model) : Matrix (Fin 55) (Fin 55) ℚ :=
  fun i j => rationalEntry (modelStatesQ m (literalRows m i).1)
    (literalRows m i).2 (inputEquiv j)

theorem minorMatrix_actual_entry (m : Model)
    (h : Fin (sampleCount m) → Fin 6 → ℝ) (i j : Fin 55) :
    minorMatrix m h i j = originalUpperCoefficientPullback
      (Pi.single (inputEquiv j) 1) (h (literalRows m i).1) (literalRows m i).2 :=
  by
    unfold minorMatrix
    exact source_entry_eq_pullback (h (literalRows m i).1) (literalRows m i).2 (inputEquiv j)

theorem rationalMatrix_cast (m : Model) :
    (rationalMatrix m).map (Rat.castHom ℝ) = minorMatrix m (modelStates m) := by
  funext i j
  exact rationalEntry_cast_entry (modelStatesQ m (literalRows m i).1)
    (literalRows m i).2 (inputEquiv j)

def treeMatrix (m : Model) : Matrix (Fin 55) (Fin 55) ℚ :=
  fun i j => treeEntry (modelStatesQ m (literalRows m i).1)
    (literalRows m i).2 (inputIndex j)

theorem treeMatrix_eq (m : Model) : treeMatrix m = rationalMatrix m := by
  funext i j
  simp only [treeMatrix, rationalMatrix, inputEquiv_apply]
  exact treeEntry_eq _ _ _

theorem actual_abs_det_of_rational (m : Model) (q : ℚ)
    (h : |(rationalMatrix m).det| = q) :
    |(minorMatrix m (modelStates m)).det| = (q : ℝ) :=
  abs_det_cast_of_rational (rationalMatrix m) (minorMatrix m (modelStates m))
    (rationalMatrix_cast m) q h

theorem link_integer (m : Model) (A : List Vec) (f : ℤ) (r c : Equiv.Perm (Fin 55))
    (entries : ∀ i j, treeMatrix m (r i) (c j) = atZeroInt (mat A i j))
    (det : (mat A : Matrix (Fin 55) (Fin 55) ℤ).det = f)
    (result : |(f : ℚ) / 7776 ^ 55| = expectedQ m) :
    |(minorMatrix m (modelStates m)).det| = expected m := by
  apply actual_abs_det_of_rational m (expectedQ m)
  rw [← Matrix.abs_det_submatrix_equiv_equiv r c (rationalMatrix m)]
  have h : (rationalMatrix m).submatrix r c = ((7776 : ℚ)⁻¹) •
      (mat A : Matrix (Fin 55) (Fin 55) ℤ).map (fun z : ℤ => (z : ℚ)) := by
    rw [← treeMatrix_eq]
    funext i j
    rw [Matrix.submatrix_apply, entries]
    change atZeroInt (mat A i j) = (7776 : ℚ)⁻¹ * (mat A i j : ℤ)
    rw [atZeroInt, div_eq_mul_inv, mul_comm]
  rw [h, scaled_int_det, det]
  exact result
#print axioms literalRows_injective
#print axioms expected_pos
#print axioms rowExponentSums
#print axioms minorMatrix_actual_entry
#print axioms rationalMatrix_cast
#print axioms treeMatrix_eq
#print axioms actual_abs_det_of_rational
#print axioms link_integer
open PaperII.VChart (treeCoeff trim indexTriple factorLists coeff_factorProduct trim_product)
def sparseMatrix (m : Model) : Matrix (Fin 55) (Fin 55) ℚ := fun i j =>
  treeCoeff ((factorLists (modelStatesQ m (literalRows m i).1) (inputIndex j)).map trim)
    (indexTriple (literalRows m i).2)

theorem sparse_eq (m : Model) : sparseMatrix m = treeMatrix m := by
  funext i j
  unfold sparseMatrix treeMatrix treeEntry
  rw [← coeff_factorProduct, trim_product, coeff_factorProduct]

#print axioms sparse_eq
end PaperII.RChart
