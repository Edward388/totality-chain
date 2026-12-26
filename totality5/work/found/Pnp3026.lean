/-
  T330 piece 3026. found/Pnp3026 -- H67 route (i), MagU piece MU0c: binary comparison and addition as TL terms.
  Two bit lists of the same length are given to TL as one list of bit pairs zipB a b. leT is one list recursion
  whose step is the comparison step stepL written with ite (den_leT: it means leL a b), and addT is one list
  recursion whose step is the full adder (carry = majority, sum = parity, both with ite; den_addT: it means addR a b).
  With Pnp3022/3024 the values are right: leT decides valB a <= valB b and addT gives valB a + valB b.
    * zipB, notT, stepLT, leT, lrec_le, den_leT, majT, parT, addCT, addT, lrec_add, den_addT, leT_val, addT_val.
  CIC dependence: none.
-/
import found.Pnp3024
import found.Pnp2987
namespace Found.Pnp3026
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (lrec_congr)
open Found.Pnp3022 (valB stepL leL leL_sound)
open Found.Pnp3024 (fa addC addR addL addL_val)

/-- the pairs of two bit lists. -/
def zipB : List Bool -> List Bool -> List (Bool × Bool)
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | x :: a, y :: b => (x, y) :: zipB a b

abbrev PB : Ty := .prod .bool .bool

variable {G : List Ty}

def notT (c : Tm G .bool) : Tm G .bool := .ite c .ff .tt

/-- one comparison step in the context (acc, pair, rest). -/
def stepLT : Tm (.bool :: PB :: .list PB :: G) .bool :=
  .ite (.fst (.var (.s .z))) (.ite (.snd (.var (.s .z))) (.var .z) .ff) (.ite (.snd (.var (.s .z))) .tt (.var .z))

def leT (ps : Tm G (.list PB)) : Tm G .bool := .listrec ps .tt stepLT

theorem step_eq (r : Env G) (tl : List (Bool × Bool)) : forall (p : Bool × Bool) (c : Bool),
    den stepLT (Env.cons (t := .bool) c (Env.cons (t := PB) p (Env.cons (t := .list PB) tl r))) = stepL p.1 p.2 c
  | (false, false), _ => rfl
  | (false, true), _ => rfl
  | (true, false), _ => rfl
  | (true, true), _ => rfl

theorem lrec_le : forall a b : List Bool, a.length = b.length ->
    lrec true (fun p _ acc => stepL p.1 p.2 acc) (zipB a b) = leL a b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
    show stepL x y (lrec true (fun p _ acc => stepL p.1 p.2 acc) (zipB a b)) = stepL x y (leL a b)
    rw [lrec_le a b (Nat.succ.inj h)]

/-- **the TL comparison means leL.** -/
theorem den_leT (ps : Tm G (.list PB)) (r : Env G) (a b : List Bool) (h : a.length = b.length)
    (hp : den ps r = zipB a b) : den (leT ps) r = leL a b := by
  show lrec true (fun p tl acc => den stepLT (Env.cons acc (Env.cons (t := PB) p (Env.cons (t := .list PB) tl r))))
    (den ps r) = _
  refine (lrec_congr (A := Bool) (B := Bool × Bool) true _ (fun p _ acc => stepL p.1 p.2 acc)
    (fun p tl acc => step_eq r tl p acc) _).trans ?_
  rw [hp]
  exact lrec_le a b h

/-- majority (the carry) and parity (the sum bit) of three bits. -/
def majT (x y c : Tm G .bool) : Tm G .bool := .ite x (.ite y .tt c) (.ite y c .ff)
def parT (x y c : Tm G .bool) : Tm G .bool := .ite x (.ite y c (notT c)) (.ite y (notT c) c)

/-- one addition step in the context (acc, pair, rest). -/
def addCT : Tm (.prod .bool (.list .bool) :: PB :: .list PB :: G) (.prod .bool (.list .bool)) :=
  .pair (majT (.fst (.var (.s .z))) (.snd (.var (.s .z))) (.fst (.var .z)))
    (.cons (parT (.fst (.var (.s .z))) (.snd (.var (.s .z))) (.fst (.var .z))) (.snd (.var .z)))

def addT (ps : Tm G (.list PB)) : Tm G (.prod .bool (.list .bool)) := .listrec ps (.pair .ff .nil) addCT

theorem add_eq (r : Env G) (tl : List (Bool × Bool)) : forall (p : Bool × Bool) (c : Bool) (l : List Bool),
    den addCT (Env.cons (t := .prod .bool (.list .bool)) (c, l) (Env.cons (t := PB) p (Env.cons (t := .list PB) tl r)))
      = addC p.1 p.2 (c, l)
  | (false, false), false, _ => rfl
  | (false, false), true, _ => rfl
  | (false, true), false, _ => rfl
  | (false, true), true, _ => rfl
  | (true, false), false, _ => rfl
  | (true, false), true, _ => rfl
  | (true, true), false, _ => rfl
  | (true, true), true, _ => rfl

theorem lrec_add : forall a b : List Bool, a.length = b.length ->
    lrec (false, []) (fun p _ acc => addC p.1 p.2 acc) (zipB a b) = addR a b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
    show addC x y (lrec (false, []) (fun p _ acc => addC p.1 p.2 acc) (zipB a b)) = addC x y (addR a b)
    rw [lrec_add a b (Nat.succ.inj h)]

/-- **the TL addition means addR.** -/
theorem den_addT (ps : Tm G (.list PB)) (r : Env G) (a b : List Bool) (h : a.length = b.length)
    (hp : den ps r = zipB a b) : den (addT ps) r = addR a b := by
  show lrec ((false, []) : Bool × List Bool)
    (fun p tl acc => den addCT (Env.cons (t := .prod .bool (.list .bool)) acc
      (Env.cons (t := PB) p (Env.cons (t := .list PB) tl r)))) (den ps r) = _
  refine (lrec_congr (A := Bool × List Bool) (B := Bool × Bool) ((false, []) : Bool × List Bool) _
    (fun p _ acc => addC p.1 p.2 acc) (fun p tl acc => add_eq r tl p acc.1 acc.2) _).trans ?_
  rw [hp]
  exact lrec_add a b h

/-- **values: the TL comparison decides the order, the TL sum has the sum value.** -/
theorem leT_val (ps : Tm G (.list PB)) (r : Env G) (a b : List Bool) (h : a.length = b.length)
    (hp : den ps r = zipB a b) :
    (den (leT ps) r = true -> valB a <= valB b) /\ (den (leT ps) r = false -> valB b < valB a) := by
  rw [den_leT ps r a b h hp]
  exact leL_sound a b h

theorem addT_val (ps : Tm G (.list PB)) (r : Env G) (a b : List Bool) (h : a.length = b.length)
    (hp : den ps r = zipB a b) :
    valB ((den (addT ps) r).1 :: (den (addT ps) r).2) = valB a + valB b := by
  rw [den_addT ps r a b h hp]
  exact addL_val a b h

end Found.Pnp3026

#print axioms Found.Pnp3026.step_eq
#print axioms Found.Pnp3026.lrec_le
#print axioms Found.Pnp3026.den_leT
#print axioms Found.Pnp3026.add_eq
#print axioms Found.Pnp3026.lrec_add
#print axioms Found.Pnp3026.den_addT
#print axioms Found.Pnp3026.leT_val
#print axioms Found.Pnp3026.addT_val
