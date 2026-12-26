/-
  T330 piece 3070. found/Pnp3070 -- chain 3, step C3-7 s4 (TLA9f-9, route R2): the first candidate that passes a test,
  as a TL term. findS P d l is (true, first x in l with P x) or (false, d); findT runs a listrec over l whose step keeps
  the head when the test holds and otherwise the result for the tail (den_findT, for a test term whose value depends only
  on the head). The found element passes the test and lies in l (find_ok), and if some element passes then one is found
  (find_some). With the Frobenius test of Pnp3068 as the test this picks the seed polynomial g.
    * findS, find_ok, find_some, SFd, stepFd, findT, find_run, den_findT.
  CIC dependence: none.
-/
import found.Pnp2968
namespace Found.Pnp3070
set_option autoImplicit false
open Found.Pnp2968

/-- the first element passing P, or (false, d). -/
def findS (P : List Nat -> Bool) (d : List Nat) : List (List Nat) -> Bool × List Nat
  | [] => (false, d)
  | x :: l => match P x with
    | true => (true, x)
    | false => findS P d l

theorem find_ok (P : List Nat -> Bool) (d : List Nat) : forall (l : List (List Nat)) (y : List Nat),
    findS P d l = (true, y) -> P y = true /\ List.Mem y l
  | [], _, h => Bool.noConfusion (congrArg Prod.fst h)
  | x :: l, y, h => by
    cases hx : P x with
    | true =>
      have e : findS P d (x :: l) = (true, x) := by show (match P x with | true => _ | false => _) = _; rw [hx]
      have hy : x = y := congrArg Prod.snd (e.symm.trans h)
      rw [← hy]
      exact And.intro hx (List.Mem.head l)
    | false =>
      have e : findS P d (x :: l) = findS P d l := by show (match P x with | true => _ | false => _) = _; rw [hx]
      have q := find_ok P d l y (e.symm.trans h)
      exact And.intro q.1 (List.Mem.tail x q.2)

theorem find_true (P : List Nat -> Bool) (d : List Nat) (x : List Nat) (l : List (List Nat)) (hx : P x = true) :
    findS P d (x :: l) = (true, x) := by
  show (match P x with | true => (true, x) | false => findS P d l) = _
  rw [hx]

theorem find_false (P : List Nat -> Bool) (d : List Nat) (x : List Nat) (l : List (List Nat)) (hx : P x = false) :
    findS P d (x :: l) = findS P d l := by
  show (match P x with | true => (true, x) | false => findS P d l) = _
  rw [hx]

theorem find_some (P : List Nat -> Bool) (d : List Nat) : forall (l : List (List Nat)) (y : List Nat),
    List.Mem y l -> P y = true -> (findS P d l).1 = true
  | _, y, List.Mem.head l, hP => congrArg Prod.fst (find_true P d y l hP)
  | x :: l, y, List.Mem.tail _ hm, hP => by
    cases hx : P x with
    | true => exact congrArg Prod.fst (find_true P d x l hx)
    | false =>
      rw [find_false P d x l hx]
      exact find_some P d l y hm hP

section
variable {G : List Ty}

abbrev SFd : Ty := .prod .bool (.list .nat)
abbrev GFd (G : List Ty) : List Ty := SFd :: .list .nat :: .list (.list .nat) :: G

/-- keep the head if the test holds, else the result for the tail. -/
def stepFd (t : Tm (GFd G) .bool) : Tm (GFd G) SFd := .ite t (.pair .tt (.var (.s .z))) (.var .z)

/-- the first candidate passing the test t. -/
def findT (l : Tm G (.list (.list .nat))) (d : Tm G (.list .nat)) (t : Tm (GFd G) .bool) : Tm G SFd :=
  .listrec l (.pair .ff d) (stepFd t)

theorem find_run (r : Env G) (P : List Nat -> Bool) (t : Tm (GFd G) .bool)
    (ht : forall (s : Ty.D SFd) (x : List Nat) (tl : List (List Nat)),
      den t (.cons (t := SFd) s (.cons (t := .list .nat) x (.cons (t := .list (.list .nat)) tl r))) = P x)
    (d : List Nat) : forall l : List (List Nat),
    lrec ((false, d) : Ty.D SFd) (fun x tl s => den (G := GFd G) (stepFd t)
      (.cons (t := SFd) s (.cons (t := .list .nat) x (.cons (t := .list (.list .nat)) tl r)))) l = findS P d l
  | [] => rfl
  | x :: l => by
    refine (congrArg (fun s : Ty.D SFd => den (G := GFd G) (stepFd t)
      (.cons (t := SFd) s (.cons (t := .list .nat) x (.cons (t := .list (.list .nat)) l r)))) (find_run r P t ht d l)).trans ?_
    show (match den t (.cons (t := SFd) (findS P d l) (.cons (t := .list .nat) x (.cons (t := .list (.list .nat)) l r))) with
      | true => ((true, x) : Ty.D SFd) | false => findS P d l) = (match P x with | true => (true, x) | false => findS P d l)
    exact congrArg (fun b : Bool => (match b with | true => ((true, x) : Ty.D SFd) | false => findS P d l)) (ht (findS P d l) x l)

/-- **the TL search means findS.** -/
theorem den_findT (l : Tm G (.list (.list .nat))) (d : Tm G (.list .nat)) (t : Tm (GFd G) .bool) (r : Env G)
    (P : List Nat -> Bool)
    (ht : forall (s : Ty.D SFd) (x : List Nat) (tl : List (List Nat)),
      den t (.cons (t := SFd) s (.cons (t := .list .nat) x (.cons (t := .list (.list .nat)) tl r))) = P x) :
    den (findT l d t) r = findS P (den d r) (den l r) :=
  find_run r P t ht (den d r) (den l r)

end

end Found.Pnp3070

#print axioms Found.Pnp3070.find_ok
#print axioms Found.Pnp3070.find_true
#print axioms Found.Pnp3070.find_false
#print axioms Found.Pnp3070.find_some
#print axioms Found.Pnp3070.find_run
#print axioms Found.Pnp3070.den_findT
