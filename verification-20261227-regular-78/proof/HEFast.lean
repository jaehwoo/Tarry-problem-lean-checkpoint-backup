import HEWord
import HERows

/-! I1675–1683 and II1491–1501. All six coordinates are multiplied by 6.
The order is (xy,xz,x0,yz,y0,z0). -/
namespace PaperII.Finite78
open LU (B digit)

inductive Model78 where
  | L | Q | P | M | R | Mf | Pf | Pa | Me | Le

def model : ℕ → Model78
  | 1 | 6 => .L
  | 3 => .P
  | 5 => .M
  | 7 | 21 => .R
  | 10 | 11 => .Mf
  | 12 | 13 => .Pf
  | 15 => .Pa
  | 17 | 18 => .Me
  | 19 => .Le
  | _ => .Q

def coords (m : Model78) (t : ℕ) : Fin 6 → ℕ :=
  match m with
  | .L => ![6*t,3*t^2,0,6*t,0,0]
  | .Q => ![6*t,3*t^2,t^3,6*t,3*t^2,6*t]
  | .P => ![0,0,0,6*t,3*t^2,6*t]
  | .M => ![0,0,6*t,6*t,0,0]
  | .R => ![0,0,6*t,6*t,3*t^2,6*t]
  | .Mf => ![6*t,0,0,0,0,6*t]
  | .Pf => ![0,6*t,3*t^2,0,0,6*t]
  | .Pa => ![12*t,0,6*t^2,0,6*t,0]
  | .Me => ![0,6*t,0,0,6*t,0]
  | .Le => ![6*t,3*t^2,3*t^2,6*t,6*t,0]

def packed (g : Fin 6 → ℕ) (u : ℕ × ℕ × ℕ) : ℕ :=
  (6*B + g 0*B^9 + g 1*B^81 + g 2)^u.1 *
  (6*B^9 + g 3*B^81 + g 4)^u.2.1 *
  (6*B^81 + g 5)^u.2.2

def allLt (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && allLt p n

def slot (v : ℕ × ℕ × ℕ) : ℕ := v.1 + 9*v.2.1 + 81*v.2.2

def checkColumn (k i j : ℕ) (A : List ℕ) : Bool :=
  allLt (fun r =>
    let e := rawRow k i r
    digit (A.getD j 0) r ==
      digit (packed (coords (model i) e.1) (rawInput k j)) (slot (rawInput k e.2))) (size78 k)

def checkMatrix (k i : ℕ) (A : List ℕ) : Bool :=
  allLt (fun j => checkColumn k i j A) (size78 k)

end PaperII.Finite78

