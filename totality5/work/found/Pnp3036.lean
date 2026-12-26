/-
  T330 piece 3036. found/Pnp3036 -- chain 3, step C3-7 s4 (TLA8a): indexing a bit list and the list of all assignments
  as TL terms. nthBT a i drops i entries by a natural-number recursion and reads the head (den_nthBT = nthB a i, with
  drop commuting with tail). allBitsT k builds all bit lists of length k by the recursion of window 4's allBits: the
  lists starting with false, then those starting with true (den_allBitsT = allBits k). Both are inputs of the restriction
  tokens rsTk k a of Pnp3034.
    * dropN, drop_tl, head_drop, nthBT, den_nthBT, consAll, mapConsT, den_mapConsT, allBitsT, den_allBitsT.
  CIC dependence: none.
-/
import found.Pnp3034
namespace Found.Pnp3036
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2989 (appT hdT tlT den_app)
open LibAccRestrict (allBits)
open LibAccLayerC (nthB)

/-- drop i entries by recursion on i. -/
def dropN (a : List Bool) (i : Nat) : List Bool := nrec a (fun _ acc => lcase [] (fun _ tl => tl) acc) i

def tailB (a : List Bool) : List Bool := lcase [] (fun _ tl => tl) a

theorem drop_tl : forall (i : Nat) (a : List Bool), tailB (dropN a i) = dropN (tailB a) i
  | 0, _ => rfl
  | i + 1, a => congrArg tailB (drop_tl i a)

theorem head_drop : forall (i : Nat) (a : List Bool), lcase false (fun x _ => x) (dropN a i) = nthB a i
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | i + 1, a => by
    show lcase false (fun x _ => x) (tailB (dropN a i)) = nthB a (i + 1)
    rw [drop_tl i a, head_drop i (tailB a)]
    cases a with
    | nil => cases i <;> rfl
    | cons b l => rfl

variable {G : List Ty}

/-- the i-th bit (false past the end). -/
def nthBT (a : Tm G (.list .bool)) (i : Tm G .nat) : Tm G .bool := hdT .ff (.natrec i a (tlT (.var .z)))

theorem den_nthBT (a : Tm G (.list .bool)) (i : Tm G .nat) (r : Env G) : den (nthBT a i) r = nthB (den a r) (den i r) :=
  head_drop (den i r) (den a r)

/-- put b in front of every list. -/
def consAll (b : Bool) (L : List (List Bool)) : List (List Bool) := lrec [] (fun a _ acc => (b :: a) :: acc) L

theorem consAll_eq (b : Bool) : forall L : List (List Bool), consAll b L = LibAccFqRounds.mapL (fun a => b :: a) L
  | [] => rfl
  | a :: L => congrArg (List.cons (b :: a)) (consAll_eq b L)

/-- a Boolean constant as a term. -/
def bT {H : List Ty} : Bool -> Tm H .bool
  | true => .tt
  | false => .ff

/-- put the constant b in front of every list of L. -/
def mapConsT (b : Bool) (L : Tm G (.list (.list .bool))) : Tm G (.list (.list .bool)) :=
  .listrec L .nil (.cons (.cons (bT b) (.var (.s .z))) (.var .z))

theorem den_mapConsT (b : Bool) (L : Tm G (.list (.list .bool))) (r : Env G) :
    den (mapConsT b L) r = consAll b (den L r) := by
  cases b <;> rfl

/-- all bit lists of length k, false-first then true-first. -/
def allBitsT (k : Tm G .nat) : Tm G (.list (.list .bool)) :=
  .natrec k (.cons .nil .nil) (appT (mapConsT false (.var .z)) (mapConsT true (.var .z)))

theorem nrec_all (r : Env G) : forall n : Nat,
    nrec ([[]] : List (List Bool)) (fun i acc => den (G := .list (.list .bool) :: .nat :: G)
      (appT (mapConsT false (.var .z)) (mapConsT true (.var .z)))
      (Env.cons (t := .list (.list .bool)) acc (Env.cons (t := .nat) i r))) n = allBits n
  | 0 => rfl
  | n + 1 => by
    show den (G := .list (.list .bool) :: .nat :: G) (appT (mapConsT false (.var .z)) (mapConsT true (.var .z)))
      (Env.cons (t := .list (.list .bool)) (nrec ([[]] : List (List Bool)) (fun i acc => den (G := .list (.list .bool) :: .nat :: G)
      (appT (mapConsT false (.var .z)) (mapConsT true (.var .z)))
      (Env.cons (t := .list (.list .bool)) acc (Env.cons (t := .nat) i r))) n) (Env.cons (t := .nat) n r)) = allBits (n + 1)
    rw [den_app, den_mapConsT, den_mapConsT]
    refine (congrArg (fun X : List (List Bool) => List.append (consAll false X) (consAll true X)) (nrec_all r n)).trans ?_
    show List.append (consAll false (allBits n)) (consAll true (allBits n)) = allBits (n + 1)
    rw [consAll_eq, consAll_eq]
    rfl

/-- **all assignments of length k, as a TL term.** -/
theorem den_allBitsT (k : Tm G .nat) (r : Env G) : den (allBitsT k) r = allBits (den k r) :=
  nrec_all r (den k r)

end Found.Pnp3036

#print axioms Found.Pnp3036.drop_tl
#print axioms Found.Pnp3036.head_drop
#print axioms Found.Pnp3036.den_nthBT
#print axioms Found.Pnp3036.consAll_eq
#print axioms Found.Pnp3036.den_mapConsT
#print axioms Found.Pnp3036.nrec_all
#print axioms Found.Pnp3036.den_allBitsT
