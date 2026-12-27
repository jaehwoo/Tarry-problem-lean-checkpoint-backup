import FGeometry
import TConvert

/-! II904–945. Physical widths and net budgets at the representative
parameters of each band. The paired tests use the same box. -/
noncomputable section
open PaperI PaperI.OriginalNets
namespace PaperII.FChart

def Branch.R (q : Branch) (H U v r : ℝ) : ℝ :=
  match q with
  | .longP => H*v/U
  | .terminal => r
  | _ => H

def Branch.V (q : Branch) (H U v r : ℝ) : ℝ :=
  match q with
  | .bounded => 1
  | .shortC | .longC => U
  | .terminal => r*U/H
  | _ => v

def Branch.W (q : Branch) (_H U _v _r : ℝ) : ℝ :=
  match q with
  | .bounded => 1
  | _ => U

def Branch.N (q : Branch) (H U v r : ℝ) : ℝ :=
  match q with
  | .bounded => H^2
  | .shortC => H^2*U^3
  | .longC => H*U^4
  | .paired | .shortP => H^2*v^2*U
  | .longP => H*v^2*U^2
  | .terminal => r^3*U^4/H^2

def Branch.Q (q : Branch) (H U v _r : ℝ) : ℝ :=
  match q with
  | .bounded | .shortC => H^2
  | .paired | .shortP => H^2*v/U
  | _ => 1

end PaperII.FChart
