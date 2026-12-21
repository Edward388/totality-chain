/-
  T330 piece 2153. found/Pnp2153 -- the gap satisfiability property on the register machine (route to cell 4
  of the O0 chain, Murray--Williams frame). A nondeterministic register machine program V decides the gap
  version of satisfiability for a class of circuits: on the input enc (encA f []) w (Pnp4, Pnp821), when f has
  no satisfying assignment over n variables some witness w makes V accept, and when at least half of the
  2^n assignments satisfy f every halting run rejects. The time bound 2^((1 - a/b) n) poly(n) is written
  without division as N^b * 2^(a n) <= 2^(b n) * (pe c n)^b, and the size bound szA f <= 2^((a/b) n) as
  (szA f)^b <= 2^(a n). The circuit class is a parameter Cls n f (for example a modulus and depth bound).
  satCnt counts the satisfying assignments in allBits n (Pnp8) with asgB reading bit i of an assignment;
  VarLt n f says all variables of f are below n. sat_none and sat_half check the two conditions on small
  formulas (both can occur), so neither side of gapSolv is empty.

  asgB, satCnt, VarLt, VarLtL, gapSolv, sat_none, sat_half.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf4
import found.Pnp821

namespace Found.Pnp2153

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs)
open Found.Pnp68 (Inside)
open Found.Pnp59 (inpR)
open Found.Owf1 (count)
open Found.Owf4 (outBit)
open Found.Pnp815 (AF AFL evA szA)
open Found.Pnp821 (encA)

/-- Bit i of an assignment list (false past its end). -/
def asgB : List Bool -> Nat -> Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => asgB l i

/-- The number of satisfying assignments of f over n variables. -/
def satCnt (n : Nat) (f : AF) : Nat := count (fun y => evA (asgB y) f) (allBits n)

mutual
def VarLt (n : Nat) : AF -> Prop
  | .var i => i < n
  | .neg f => VarLt n f
  | .andG l => VarLtL n l
  | .orG l => VarLtL n l
  | .modG _ l => VarLtL n l
def VarLtL (n : Nat) : AFL -> Prop
  | .nil => True
  | .cons f l => VarLt n f /\ VarLtL n l
end

/-- Gap satisfiability for the class Cls in nondeterministic time 2^((1 - a/b) n) poly(n). -/
def gapSolv (a b : Nat) (Cls : Nat -> AF -> Prop) : Prop :=
  Exists fun V : List Ins => Exists fun c : PE => forall (n : Nat) (f : AF), Cls n f -> (szA f) ^ b <= pow2 (a * n) ->
    VarLt n f ->
    (satCnt n f = 0 -> Exists fun w : List Bool => Exists fun N => Exists fun y =>
      Runs V N 0 (inpR (Found.Pnp4.enc (encA f []) w)) V.length y /\
      Inside V N (Found.Pnp20.Cfg.mk 0 (inpR (Found.Pnp4.enc (encA f []) w))) /\ outBit (y 16) = true /\
      N ^ b * pow2 (a * n) <= pow2 (b * n) * (pe c n) ^ b) /\
    (pow2 n <= 2 * satCnt n f -> forall (w : List Bool) (N : Nat) (y : Nat -> List Bool),
      Runs V N 0 (inpR (Found.Pnp4.enc (encA f []) w)) V.length y -> outBit (y 16) = false)

/-- A formula with no satisfying assignment over two variables. -/
theorem sat_none : satCnt 2 (.andG (.cons (.var 0) (.cons (.neg (.var 0)) .nil))) = 0 := rfl

/-- A formula satisfied by every assignment over two variables, so the reject side applies. -/
theorem sat_half : satCnt 2 (.orG (.cons (.var 0) (.cons (.neg (.var 0)) .nil))) = 4 := rfl

end Found.Pnp2153

#print axioms Found.Pnp2153.asgB
#print axioms Found.Pnp2153.satCnt
#print axioms Found.Pnp2153.VarLt
#print axioms Found.Pnp2153.gapSolv
#print axioms Found.Pnp2153.sat_none
#print axioms Found.Pnp2153.sat_half
