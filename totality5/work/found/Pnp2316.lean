/-
  T330 piece 2316. found/Pnp2316 -- a left-to-right stack evaluator for ACC0 formula descriptions (cell 3, 5'
  step 3 / cf_evA, step 1: the machine and its correctness).

  The description encA f r of Pnp821 is read from the front by a machine with a mode (F: a formula comes; L: a list
  marker comes; D v: the value v of a finished formula is delivered; done v; err) and a stack of open gates (ng for
  a negation, lst k for an AND / OR / MOD gate with its running value). One step reads one tag (a unary index or
  modulus in one go) or delivers one value to the top gate. Started in mode F on encA f r with any stack s, after
  stF f steps the machine is in mode D (evA (asg x) f) with the rest r and the stack s again (ev_run); lists close
  with the folded value of their gate (evL_run), and the left-to-right MOD counter equals the counter cntM of
  Pnp815 (cnt_feed, by incN).
    * LK, Fr, Md, St, inc, feedK, closeK, stepE, runE, run_add, incN, inc_incN, cntM_incN, feedM_incN, stF, stL,
      feed_and, feed_or, ev_run, evL_run, eval_desc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp821
import found.Pnp191
import lib.Semi

namespace Found.Pnp2316

set_option autoImplicit false

open Found.Pnp815 (AF AFL evA allA anyA cntM wrapM)
open Found.Pnp821 (encA encAL)
open Found.Pnp760 (unA decU decU_unA)
open Found.Pnp191 (asg)

/-- An open AND / OR / MOD gate with its running value. -/
inductive LK where
  | an : Bool -> LK
  | orr : Bool -> LK
  | md : Nat -> Nat -> LK

inductive Fr where
  | ng : Fr
  | lst : LK -> Fr

inductive Md where
  | F : Md
  | L : Md
  | D : Bool -> Md
  | done : Bool -> Md
  | err : Md

structure St where
  md : Md
  code : List Bool
  stk : List Fr

def inc (m c : Nat) : Nat := wrapM m (c + 1)

def feedK : LK -> Bool -> LK
  | .an b, v => .an (b && v)
  | .orr b, v => .orr (b || v)
  | .md m c, true => .md m (inc m c)
  | .md m c, false => .md m c

def closeK : LK -> Bool
  | .an b => b
  | .orr b => b
  | .md _ 0 => false
  | .md _ (_ + 1) => true

def varSt (r0 : List Bool) (s : List Fr) (c : List Bool) : Option (Prod Nat (List Bool)) -> St
  | none => St.mk .err c s
  | some (i, r') => St.mk (.D (asg r0 i)) r' s

def mdSt (s : List Fr) (c : List Bool) : Option (Prod Nat (List Bool)) -> St
  | none => St.mk .err c s
  | some (m, r') => St.mk .L r' (.lst (.md m 0) :: s)

def stepF (r0 : List Bool) (s : List Fr) : List Bool -> St
  | [] => St.mk .err r0 s
  | [_] => St.mk .err r0 s
  | false :: false :: r => varSt r0 s r (decU r)
  | false :: true :: r => St.mk .F r (.ng :: s)
  | [true, false] => St.mk .err r0 s
  | true :: false :: false :: r => St.mk .L r (.lst (.an true) :: s)
  | true :: false :: true :: r => St.mk .L r (.lst (.orr false) :: s)
  | true :: true :: r => mdSt s r (decU r)

def stepL (c : List Bool) : List Fr -> St
  | s => match c, s with
    | [], s => St.mk .err [] s
    | true :: r, s => St.mk .F r s
    | false :: r, [] => St.mk .err r []
    | false :: r, .ng :: s => St.mk .err r s
    | false :: r, .lst k :: s => St.mk (.D (closeK k)) r s

def stepD (v : Bool) (r : List Bool) : List Fr -> St
  | [] => St.mk (.done v) r []
  | .ng :: s => St.mk (.D (!v)) r s
  | .lst k :: s => St.mk .L r (.lst (feedK k v) :: s)

/-- One step; x is the input. -/
def stepE (x : List Bool) (st : St) : St := match st.md with
  | .F => stepF x st.stk st.code
  | .L => stepL st.code st.stk
  | .D v => stepD v st.code st.stk
  | .done v => St.mk (.done v) st.code st.stk
  | .err => St.mk .err st.code st.stk

def runE (x : List Bool) : Nat -> St -> St
  | 0, st => st
  | n + 1, st => runE x n (stepE x st)

theorem run_add (x : List Bool) : forall (a b : Nat) (st : St), runE x (a + b) st = runE x b (runE x a st)
  | 0, b, st => by rw [Nat.zero_add]; rfl
  | a + 1, b, st => by
    rw [Nat.succ_add]
    exact run_add x a b (stepE x st)

def incN (m : Nat) : Nat -> Nat -> Nat
  | 0, c => c
  | k + 1, c => inc m (incN m k c)

theorem inc_incN (m : Nat) : forall (k c : Nat), incN m k (inc m c) = inc m (incN m k c)
  | 0, _ => rfl
  | k + 1, c => congrArg (inc m) (inc_incN m k c)

def ntr (x : Nat -> Bool) : AFL -> Nat
  | .nil => 0
  | .cons f l => match evA x f with
    | true => ntr x l + 1
    | false => ntr x l

theorem cntM_incN (x : Nat -> Bool) (m : Nat) : forall l : AFL, cntM x m l = incN m (ntr x l) 0
  | .nil => rfl
  | .cons f l => by
    show (match evA x f with | true => wrapM m (cntM x m l + 1) | false => cntM x m l) =
      incN m (match evA x f with | true => ntr x l + 1 | false => ntr x l) 0
    cases evA x f with
    | true => show inc m (cntM x m l) = inc m (incN m (ntr x l) 0); rw [cntM_incN x m l]
    | false => exact cntM_incN x m l

/-- Folding the children values into a gate, left to right. -/
def feedL (x : Nat -> Bool) : LK -> AFL -> LK
  | k, .nil => k
  | k, .cons f l => feedL x (feedK k (evA x f)) l

theorem feed_and (x : Nat -> Bool) : forall (l : AFL) (b : Bool), feedL x (.an b) l = .an (b && allA x l)
  | .nil, b => by show LK.an b = LK.an (b && true); cases b <;> rfl
  | .cons f l, b => by
    show feedL x (.an (b && evA x f)) l = .an (b && (evA x f && allA x l))
    rw [feed_and x l]
    cases b <;> rfl

theorem feed_or (x : Nat -> Bool) : forall (l : AFL) (b : Bool), feedL x (.orr b) l = .orr (b || anyA x l)
  | .nil, b => by show LK.orr b = LK.orr (b || false); cases b <;> rfl
  | .cons f l, b => by
    show feedL x (.orr (b || evA x f)) l = .orr (b || (evA x f || anyA x l))
    rw [feed_or x l]
    cases b <;> rfl

theorem feed_md (x : Nat -> Bool) (m : Nat) : forall (l : AFL) (c : Nat), feedL x (.md m c) l = .md m (incN m (ntr x l) c)
  | .nil, _ => rfl
  | .cons f l, c => by
    show feedL x (feedK (.md m c) (evA x f)) l = .md m (incN m (match evA x f with | true => ntr x l + 1 | false => ntr x l) c)
    cases evA x f with
    | true =>
      show feedL x (.md m (inc m c)) l = .md m (inc m (incN m (ntr x l) c))
      rw [feed_md x m l, inc_incN]
    | false => exact feed_md x m l c

mutual
def stF : AF -> Nat
  | .var _ => 1
  | .neg f => stF f + 2
  | .andG l => stL l + 1
  | .orG l => stL l + 1
  | .modG _ l => stL l + 1
def stL : AFL -> Nat
  | .nil => 1
  | .cons f l => stL l + (stF f + 2)
end

mutual
theorem ev_run (x : List Bool) : forall (f : AF) (r : List Bool) (s : List Fr),
    runE x (stF f) (St.mk .F (encA f r) s) = St.mk (.D (evA (asg x) f)) r s
  | .var i, r, s => by
    show varSt x s (unA i r) (decU (unA i r)) = _
    rw [decU_unA]
    rfl
  | .neg f, r, s => by
    show runE x (stF f + 2) (St.mk .F (false :: true :: encA f r) s) = _
    rw [show stF f + 2 = 1 + (stF f + 1) by lib_nat, run_add x 1, run_add x (stF f) 1]
    show runE x 1 (runE x (stF f) (St.mk .F (encA f r) (.ng :: s))) = _
    rw [ev_run x f r (.ng :: s)]
    rfl
  | .andG l, r, s => by
    show runE x (stL l + 1) (St.mk .F (true :: false :: false :: encAL l r) s) = _
    rw [Nat.add_comm, run_add x 1 (stL l)]
    show runE x (stL l) (St.mk .L (encAL l r) (.lst (.an true) :: s)) = _
    rw [evL_run x l r (.an true) s, feed_and]
    rfl
  | .orG l, r, s => by
    show runE x (stL l + 1) (St.mk .F (true :: false :: true :: encAL l r) s) = _
    rw [Nat.add_comm, run_add x 1 (stL l)]
    show runE x (stL l) (St.mk .L (encAL l r) (.lst (.orr false) :: s)) = _
    rw [evL_run x l r (.orr false) s, feed_or]
    rfl
  | .modG m l, r, s => by
    show runE x (stL l + 1) (St.mk .F (true :: true :: unA m (encAL l r)) s) = _
    rw [Nat.add_comm, run_add x 1 (stL l)]
    have h1 : runE x 1 (St.mk .F (true :: true :: unA m (encAL l r)) s) = St.mk .L (encAL l r) (.lst (.md m 0) :: s) := by
      show mdSt s (unA m (encAL l r)) (decU (unA m (encAL l r))) = _
      rw [decU_unA]
      rfl
    rw [h1, evL_run x l r (.md m 0) s, feed_md]
    show St.mk (.D (closeK (.md m (incN m (ntr (asg x) l) 0)))) r s =
      St.mk (.D (match cntM (asg x) m l with | 0 => false | _ + 1 => true)) r s
    rw [cntM_incN]
    cases incN m (ntr (asg x) l) 0 with
    | zero => rfl
    | succ _ => rfl

theorem evL_run (x : List Bool) : forall (l : AFL) (r : List Bool) (k : LK) (s : List Fr),
    runE x (stL l) (St.mk .L (encAL l r) (.lst k :: s)) = St.mk (.D (closeK (feedL (asg x) k l))) r s
  | .nil, r, k, s => rfl
  | .cons f l, r, k, s => by
    show runE x (stL l + (stF f + 2)) (St.mk .L (true :: encA f (encAL l r)) (.lst k :: s)) = _
    rw [Nat.add_comm (stL l), run_add x (stF f + 2) (stL l), show stF f + 2 = 1 + (stF f + 1) by lib_nat,
      run_add x 1, run_add x (stF f) 1]
    show runE x (stL l) (runE x 1 (runE x (stF f) (St.mk .F (encA f (encAL l r)) (.lst k :: s)))) = _
    rw [ev_run x f (encAL l r) (.lst k :: s)]
    exact evL_run x l r (feedK k (evA (asg x) f)) s
end

/-- The machine ends in done (evA (asg x) f) on the bare description. -/
theorem eval_desc (x : List Bool) (f : AF) (r : List Bool) :
    runE x (stF f + 1) (St.mk .F (encA f r) []) = St.mk (.done (evA (asg x) f)) r [] := by
  rw [run_add, ev_run]
  rfl

end Found.Pnp2316
#print axioms Found.Pnp2316.LK
#print axioms Found.Pnp2316.Fr
#print axioms Found.Pnp2316.Md
#print axioms Found.Pnp2316.St
#print axioms Found.Pnp2316.inc
#print axioms Found.Pnp2316.feedK
#print axioms Found.Pnp2316.closeK
#print axioms Found.Pnp2316.varSt
#print axioms Found.Pnp2316.mdSt
#print axioms Found.Pnp2316.stepF
#print axioms Found.Pnp2316.stepL
#print axioms Found.Pnp2316.stepD
#print axioms Found.Pnp2316.stepE
#print axioms Found.Pnp2316.runE
#print axioms Found.Pnp2316.run_add
#print axioms Found.Pnp2316.incN
#print axioms Found.Pnp2316.inc_incN
#print axioms Found.Pnp2316.ntr
#print axioms Found.Pnp2316.cntM_incN
#print axioms Found.Pnp2316.feedL
#print axioms Found.Pnp2316.feed_and
#print axioms Found.Pnp2316.feed_or
#print axioms Found.Pnp2316.feed_md
#print axioms Found.Pnp2316.stF
#print axioms Found.Pnp2316.stL
#print axioms Found.Pnp2316.ev_run
#print axioms Found.Pnp2316.evL_run
#print axioms Found.Pnp2316.eval_desc
