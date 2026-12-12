/-
  T330 piece 611. found/Pnp611 -- the search loop with a binary accumulator (route W, algorithmic
  side: the count can be exponential in n, so the loop keeps it in binary).

  Numbers are lists of bits, least significant first (val). addP j adds 2^j (val_addP). The loop
  stepB is Pnp610.stepT with the accumulator in binary: where stepT adds 2^(free) to a, stepB
  applies addP (free). Reading the accumulator commutes with the steps (stepB_map, iterB_map), so
  the binary loop from the empty accumulator and the empty trail returns the count of the search
  in binary in nd steps (runB_count).
    * bitv, val, inc, addP, stepB, iterB, rdB;
    * val_inc, val_addP, stepB_map, iterB_map, runB_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp610
import lib.Semi

namespace Found.Pnp611

open Found.RootComp (Clause CNF)
open Found.Pnp327 (free uns firstOpen lv)
open Found.Pnp335 (count)
open Found.Pnp607 (nd)
open Found.Pnp610 (Trail lk kidsT stepT iterT runT_count)

def bitv : Bool -> Nat
  | true => 1
  | false => 0

def val : List Bool -> Nat
  | [] => 0
  | b :: bs => bitv b + 2 * val bs

def inc : List Bool -> List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: inc bs

/-- Add 2^j. -/
def addP : Nat -> List Bool -> List Bool
  | 0, x => inc x
  | j + 1, [] => false :: addP j []
  | j + 1, b :: bs => b :: addP j bs

theorem i1 (V : Nat) : 1 + 2 * V = 0 + 2 * V + 1 := by lib_nat
theorem i2 (V : Nat) : 0 + 2 * (V + 1) = 1 + 2 * V + 1 := by lib_nat
theorem i3 (B V P : Nat) : B + 2 * (V + P) = B + 2 * V + P * 2 := by lib_nat
theorem i4 (P : Nat) : 0 + 2 * (0 + P) = 0 + P * 2 := by lib_nat

theorem val_inc : forall x : List Bool, val (inc x) = val x + 1
  | [] => rfl
  | false :: bs => i1 (val bs)
  | true :: bs => by
    show 0 + 2 * val (inc bs) = 1 + 2 * val bs + 1
    rw [val_inc bs]
    exact i2 (val bs)

theorem val_addP : forall (j : Nat) (x : List Bool), val (addP j x) = val x + 2 ^ j
  | 0, x => val_inc x
  | j + 1, [] => by
    show 0 + 2 * val (addP j []) = 0 + 2 ^ j * 2
    rw [val_addP j []]
    exact i4 (2 ^ j)
  | j + 1, b :: bs => by
    show bitv b + 2 * val (addP j bs) = bitv b + 2 * val bs + 2 ^ j * 2
    rw [val_addP j bs]
    exact i3 _ _ _

def stepB (F : CNF) (n : Nat) (a : List Bool) : List (Nat × Trail) -> List Bool × List (Nat × Trail)
  | [] => (a, [])
  | (0, _) :: S => (a, S)
  | (t + 1, tr) :: S => match firstOpen (lk tr) F with
    | none => (addP (free (lk tr) n) a, S)
    | some C => (a, kidsT t tr (uns (lk tr) C) ++ S)

def iterB (F : CNF) (n : Nat) : Nat -> List Bool × List (Nat × Trail) -> List Bool × List (Nat × Trail)
  | 0, x => x
  | m + 1, x => stepB F n (iterB F n m x).1 (iterB F n m x).2

def rdB (x : List Bool × List (Nat × Trail)) : Nat × List (Nat × Trail) := (val x.1, x.2)

theorem stepB_map (F : CNF) (n : Nat) (a : List Bool) : forall S : List (Nat × Trail),
    rdB (stepB F n a S) = stepT F n (val a) S
  | [] => rfl
  | (0, _) :: _ => rfl
  | (t + 1, tr) :: S => by
    show rdB (match firstOpen (lk tr) F with
      | none => (addP (free (lk tr) n) a, S)
      | some C => (a, kidsT t tr (uns (lk tr) C) ++ S)) =
      (match firstOpen (lk tr) F with
      | none => (val a + 2 ^ free (lk tr) n, S)
      | some C => (val a, kidsT t tr (uns (lk tr) C) ++ S))
    cases firstOpen (lk tr) F with
    | none =>
      show (val (addP (free (lk tr) n) a), S) = (val a + 2 ^ free (lk tr) n, S)
      rw [val_addP]
    | some C => rfl

theorem iterB_map (F : CNF) (n : Nat) (x : List Bool × List (Nat × Trail)) :
    forall m : Nat, rdB (iterB F n m x) = iterT F n m (rdB x)
  | 0 => rfl
  | m + 1 => by
    show rdB (stepB F n (iterB F n m x).1 (iterB F n m x).2) =
      stepT F n (iterT F n m (rdB x)).1 (iterT F n m (rdB x)).2
    rw [← iterB_map F n x m]
    exact stepB_map F n _ _

/-- The binary loop returns the count in binary in nd steps. -/
theorem runB_count (F : CNF) (n t : Nat) :
    val (iterB F n (nd F t (lk [])) ([], [(t, [])])).1 = count F n t (lk []) /\
    (iterB F n (nd F t (lk [])) ([], [(t, [])])).2 = [] /\
    nd F t (lk []) + 1 <= 2 * lv F t (lk []) := by
  have e := iterB_map F n ([], [(t, [])]) (nd F t (lk []))
  have e2 : rdB ([], [(t, [])]) = (0, [(t, [])]) := rfl
  rw [e2] at e
  have h := runT_count F n t
  refine ⟨(congrArg Prod.fst e).trans h.1, (congrArg Prod.snd e).trans h.2.1, h.2.2⟩

end Found.Pnp611

#print axioms Found.Pnp611.i1
#print axioms Found.Pnp611.i2
#print axioms Found.Pnp611.i3
#print axioms Found.Pnp611.i4
#print axioms Found.Pnp611.val_inc
#print axioms Found.Pnp611.val_addP
#print axioms Found.Pnp611.stepB_map
#print axioms Found.Pnp611.iterB_map
#print axioms Found.Pnp611.runB_count
