/-
  T330 piece 2988. found/Pnp2988 -- cell 3, step C3-7 (s3, TL5c): the pruning step of the table of window 4 as TL terms.
  allLtT and pruneT are TL terms in any context whose meanings are LibAccSatTable.allLtB and LibAccSatTable.prune
  (den_allLt, den_prune). The bound n is shifted into the list steps by w3 (three new variables), and den_ren
  (Pnp2987) gives back its meaning there.
    * w3, agree_w3, allLtT, pruneT, lrec_allLt, den_allLt, lrec_prune, den_prune.
  CIC dependence: none.
-/
import found.Pnp2987
import found.Pnp2986
import lib.acc.AccSatTable
namespace Found.Pnp2988
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2987

/-- the shift under the three new variables of a list step. -/
def w3 {G : List Ty} (a b c : Ty) : Rn G (a :: b :: c :: G) := fun v => .s (.s (.s v))

theorem agree_w3 {G : List Ty} (a b c : Ty) (r : Env G) (x : Ty.D a) (y : Ty.D b) (z : Ty.D c) :
    Agree (w3 a b c) r (Env.cons x (Env.cons y (Env.cons z r))) := fun _ _ => rfl

section
variable {G : List Ty}

/-- every entry of the list is below n. -/
def allLtT (n : Tm G .nat) (l : Tm G (.list .nat)) : Tm G .bool :=
  .listrec l .tt (andT (bltT (.var (.s .z)) (ren n (w3 .bool .nat (.list .nat)))) (.var .z))

/-- the entries of L whose entries are all below n. -/
def pruneT (n : Tm G .nat) (L : Tm G (.list (.list .nat))) : Tm G (.list (.list .nat)) :=
  .listrec L .nil (.ite (allLtT (ren n (w3 (.list (.list .nat)) (.list .nat) (.list (.list .nat)))) (.var (.s .z)))
    (.cons (.var (.s .z)) (.var .z)) (.var .z))

theorem lrec_allLt (n : Nat) : forall l : List Nat,
    lrec true (fun x _ acc => (Nat.blt x n && acc)) l = LibAccSatTable.allLtB n l
  | [] => rfl
  | j :: ms => by
    show (Nat.blt j n && lrec true (fun x _ acc => (Nat.blt x n && acc)) ms) = (Nat.blt j n && LibAccSatTable.allLtB n ms)
    rw [lrec_allLt n ms]

theorem den_allLt (n : Tm G .nat) (l : Tm G (.list .nat)) (r : Env G) :
    den (allLtT n l) r = LibAccSatTable.allLtB (den n r) (den l r) := by
  have hs : forall (x : Nat) (tl : List Nat) (acc : Bool),
      den (andT (bltT (.var (.s .z)) (ren n (w3 .bool .nat (.list .nat)))) (.var .z))
        (Env.cons (t := Ty.bool) acc (Env.cons (t := Ty.nat) x (Env.cons (t := Ty.list Ty.nat) tl r)))
      = (Nat.blt x (den n r) && acc) := by
    intro x tl acc
    rw [den_and, den_blt, den_ren n _ r _ (agree_w3 Ty.bool Ty.nat (Ty.list Ty.nat) r acc x tl)]
    rfl
  show lrec true (fun x tl acc => den (andT (bltT (.var (.s .z)) (ren n (w3 .bool .nat (.list .nat)))) (.var .z))
      (Env.cons (t := Ty.bool) acc (Env.cons (t := Ty.nat) x (Env.cons (t := Ty.list Ty.nat) tl r)))) (den l r) = _
  exact (lrec_congr _ _ _ hs _).trans (lrec_allLt (den n r) (den l r))

theorem lrec_prune (n : Nat) : forall L : List (List Nat),
    lrec ([] : List (List Nat)) (fun ms _ acc => bite (ms :: acc) acc (LibAccSatTable.allLtB n ms)) L = LibAccSatTable.prune n L
  | [] => rfl
  | ms :: L => by
    show bite (ms :: lrec [] (fun ms _ acc => bite (ms :: acc) acc (LibAccSatTable.allLtB n ms)) L) 
        (lrec [] (fun ms _ acc => bite (ms :: acc) acc (LibAccSatTable.allLtB n ms)) L) (LibAccSatTable.allLtB n ms)
      = (match LibAccSatTable.allLtB n ms with | true => ms :: LibAccSatTable.prune n L | false => LibAccSatTable.prune n L)
    rw [lrec_prune n L]
    cases LibAccSatTable.allLtB n ms <;> rfl

theorem den_prune (n : Tm G .nat) (L : Tm G (.list (.list .nat))) (r : Env G) :
    den (pruneT n L) r = LibAccSatTable.prune (den n r) (den L r) := by
  have hs : forall (ms : List Nat) (tl : List (List Nat)) (acc : List (List Nat)),
      den (.ite (allLtT (ren n (w3 (.list (.list .nat)) (.list .nat) (.list (.list .nat)))) (.var (.s .z)))
          (.cons (.var (.s .z)) (.var .z)) (.var .z))
        (Env.cons (t := Ty.list (Ty.list Ty.nat)) acc (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r)))
      = bite (ms :: acc) acc (LibAccSatTable.allLtB (den n r) ms) := by
    intro ms tl acc
    show bite (ms :: acc) acc (den (allLtT (ren n (w3 (.list (.list .nat)) (.list .nat) (.list (.list .nat)))) (.var (.s .z)))
        (Env.cons (t := Ty.list (Ty.list Ty.nat)) acc (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r)))) = _
    rw [den_allLt, den_ren n _ r _ (agree_w3 (Ty.list (Ty.list Ty.nat)) (Ty.list Ty.nat) (Ty.list (Ty.list Ty.nat)) r acc ms tl)]
    rfl
  show lrec [] (fun ms tl acc => den (.ite (allLtT (ren n (w3 (.list (.list .nat)) (.list .nat) (.list (.list .nat)))) (.var (.s .z)))
          (.cons (.var (.s .z)) (.var .z)) (.var .z))
        (Env.cons (t := Ty.list (Ty.list Ty.nat)) acc (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r))))
      (den L r) = _
  exact (lrec_congr _ _ _ hs _).trans (lrec_prune (den n r) (den L r))

end

end Found.Pnp2988

#print axioms Found.Pnp2988.agree_w3
#print axioms Found.Pnp2988.lrec_allLt
#print axioms Found.Pnp2988.den_allLt
#print axioms Found.Pnp2988.lrec_prune
#print axioms Found.Pnp2988.den_prune
