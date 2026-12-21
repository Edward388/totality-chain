/-
  T330 piece 2216. found/Pnp2216 -- the 4th-cell blocked point as a Lean statement (attack record:
  PNP_MAP 91 progress 840-848).

  HardTable Cls k c e: a table map T computed by an explicit stage list Fs with fuel cf, in time
  pe (spE |Fs| cf) <= pe e, whose table T (tr n) has length 2^(k n) and differs from the truth table of
  every formula of the class Cls (k n) of size at most pe c n (ttA: the values of f on allBits (k n)).
  This is the statement the algorithm side of the frame needs at NP parameters (k n = Theta(log n)
  tables against n^c-size circuits, computed in polynomial time). It is a definition only; nothing here
  assumes it. hard_mono: it is monotone in the size bound c (smaller) and the time bound e (larger).
    * ttA, HardTable, hard_mono.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2153
import found.Pnp2215

namespace Found.Pnp2216

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf125 (frun)
open Found.Pnp815 (AF evA szA)
open Found.Pnp2153 (asgB)

/-- The truth table of f on the inputs of length k (in the order of allBits k). -/
def ttA (k : Nat) (f : AF) : List Bool := (allBits k).map (fun y => evA (asgB y) f)

/-- A computed table of length 2^(k n) that no formula of the class, of size at most pe c n, computes. -/
def HardTable (Cls : Nat -> AF -> Prop) (k : Nat -> Nat) (c e : PE) : Prop :=
  Exists fun T : List Bool -> List Bool => Exists fun Fs : List (List Ins) => Exists fun cf : PE =>
    (forall z, frun Fs (pe cf z.length) z = some (T z)) /\
    (forall n, pe (Found.Owf446.spE Fs.length cf) n <= pe e n) /\
    forall n, (T (tr n)).length = pow2 (k n) /\
      forall f : AF, Cls (k n) f -> szA f <= pe c n -> Not (ttA (k n) f = T (tr n))

theorem hard_mono (Cls : Nat -> AF -> Prop) (k : Nat -> Nat) (c c' e e' : PE)
    (hc : forall n, pe c' n <= pe c n) (he : forall n, pe e n <= pe e' n)
    (h : HardTable Cls k c e) : HardTable Cls k c' e' :=
  match h with
  | Exists.intro T (Exists.intro Fs (Exists.intro cf hT)) =>
    Exists.intro T (Exists.intro Fs (Exists.intro cf (And.intro hT.1 (And.intro
      (fun n => Nat.le_trans (hT.2.1 n) (he n))
      (fun n => And.intro (hT.2.2 n).1
        (fun f hf hs => (hT.2.2 n).2 f hf (Nat.le_trans hs (hc n))))))))

end Found.Pnp2216

#print axioms Found.Pnp2216.ttA
#print axioms Found.Pnp2216.HardTable
#print axioms Found.Pnp2216.hard_mono
