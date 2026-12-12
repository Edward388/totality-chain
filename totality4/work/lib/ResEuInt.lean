/-
  lib/ResEuInt.lean — T46 shared library: a Euclid-style resultant evaluator over Int, checked against the
  Sylvester determinant.  Res(f, g) is reduced by lib/ResEuStep.res_euclid (sign (−1)^(mn) ((−1)^n)^(m−d))
  while the second argument is monic of degree ≥ 1; the last pair is evaluated as a Sylvester determinant.
    isZ, revZ, dropZ, trimZ, lastZ, subP, shiftZ, modM, sgnZ, detS, resEu     the evaluator
    demo_eu1 … demo_eu5      resEu f g = det (sylv f g), by rfl
  Lean 4 core only, no axioms.
-/
import lib.SylvRes

namespace LibResEuInt
open DetChain LibDet LibSylvRes

def lastZ : List Int → Int
  | [] => 0
  | [a] => a
  | _ :: b :: l => lastZ (b :: l)

def isZ : Int → Bool
  | Int.ofNat n => Nat.beq n 0
  | Int.negSucc _ => false

def revZ : List Int → List Int → List Int
  | [], acc => acc
  | a :: l, acc => revZ l (a :: acc)

def dropZ : List Int → List Int
  | [] => []
  | a :: l => cond (isZ a) (dropZ l) (a :: l)

/-- remove trailing zero coefficients. -/
def trimZ (l : List Int) : List Int := revZ (dropZ (revZ l [])) []

def subP : List Int → List Int → List Int
  | [], q => q.map (fun x => -x)
  | p, [] => p
  | a :: p, b :: q => (a - b) :: subP p q

def shiftZ : Nat → List Int → List Int
  | 0, q => q
  | k + 1, q => 0 :: shiftZ k q

/-- remainder of f modulo a monic g (fuel bounds the number of steps). -/
def modM : Nat → List Int → List Int → List Int
  | 0, f, _ => f
  | fuel + 1, f, g =>
    if f.length < g.length then f
    else modM fuel (trimZ (subP f (shiftZ (f.length - g.length) (g.map (fun x => lastZ f * x))))) g

def sgnZ (k : Nat) : Int := if k % 2 = 0 then 1 else -1

/-- the Sylvester determinant Res(f, g) with the degrees read off the lengths. -/
def detS (f g : List Int) : Int := det LibInt.intR ((g.length - 1) + (f.length - 1)) (sylv LibInt.intR (g.length - 1) f g)

/-- Euclid-style resultant: one lib/ResEuStep step while the second argument is monic of degree ≥ 1,
    then the Sylvester determinant of the last pair. -/
def resEu : Nat → List Int → List Int → Int
  | 0, f, g => detS f g
  | fuel + 1, f, g =>
    if 2 ≤ g.length ∧ lastZ g = 1 ∧ 1 ≤ f.length then
      let n := g.length - 1
      let m := f.length - 1
      let r := modM f.length f g
      if r.length = 0 then 0 else
      sgnZ (m * n + n * (m - (r.length - 1))) * resEu fuel g r
    else detS f g

theorem demo_eu1 : resEu 10 [1, 0, 0, 1] [-2, 0, 1]
    = (det LibInt.intR (2 + 3) (sylv LibInt.intR 2 [1, 0, 0, 1] [-2, 0, 1])) := by rfl

theorem demo_eu2 : resEu 10 [0, 0, 0, 1] [-2, 0, 1]
    = (det LibInt.intR (2 + 3) (sylv LibInt.intR 2 [0, 0, 0, 1] [-2, 0, 1])) := by rfl

theorem demo_eu3 : resEu 10 [-1, 0, 1] [0, 1, 1]
    = (det LibInt.intR (2 + 2) (sylv LibInt.intR 2 [-1, 0, 1] [0, 1, 1])) := by rfl

theorem demo_eu4 : resEu 10 [3, -1, 2, 1] [1, 1, 1]
    = (det LibInt.intR (2 + 3) (sylv LibInt.intR 2 [3, -1, 2, 1] [1, 1, 1])) := by rfl

theorem demo_eu5 : resEu 10 [1, 2, 0, 1] [5, -3, 0, 1]
    = (det LibInt.intR (3 + 3) (sylv LibInt.intR 3 [1, 2, 0, 1] [5, -3, 0, 1])) := by rfl

end LibResEuInt

#print axioms LibResEuInt.demo_eu1
#print axioms LibResEuInt.demo_eu2
#print axioms LibResEuInt.demo_eu3
#print axioms LibResEuInt.demo_eu4
#print axioms LibResEuInt.demo_eu5
