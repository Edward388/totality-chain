/-
  T330 piece 2989. found/Pnp2989 -- cell 3, step C3-7 (s3, TL5d): list tools as TL terms.
  appT, lenT, revT, hdT and tlT are term builders in any context with the meanings append, length, reverse
  (revS, a right-fold reverse), head with a default and tail. zipS is pointwise addition of two number lists (the
  shorter length), the target of the next piece.
    * appT, lenT, revT, hdT, tlT, lrec_app, den_app, lrec_len, den_len, revS, den_rev, den_hd, den_tl, zipS.
  CIC dependence: none.
-/
import found.Pnp2988
namespace Found.Pnp2989
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2987

section
variable {G : List Ty} {t : Ty}

def appT (a b : Tm G (.list t)) : Tm G (.list t) := .listrec a b (.cons (.var (.s .z)) (.var .z))
def lenT (a : Tm G (.list t)) : Tm G .nat := .listrec a .zero (.succ (.var .z))
def revT (a : Tm G (.list t)) : Tm G (.list t) := .listrec a .nil (appT (.var .z) (.cons (.var (.s .z)) .nil))
def hdT (d : Tm G t) (a : Tm G (.list t)) : Tm G t := .listcase a d (.var .z)
def tlT (a : Tm G (.list t)) : Tm G (.list t) := .listcase a .nil (.var (.s .z))

theorem lrec_app {A : Type} (b : List A) : forall a : List A, lrec b (fun x _ acc => x :: acc) a = a ++ b
  | [] => rfl
  | x :: a => by
    show x :: lrec b (fun x _ acc => x :: acc) a = x :: (a ++ b)
    rw [lrec_app b a]

theorem den_app (a b : Tm G (.list t)) (r : Env G) : den (appT a b) r = List.append (den a r) (den b r) := lrec_app (den b r) (den a r)

theorem lrec_len {A : Type} : forall a : List A, lrec 0 (fun _ _ acc => Nat.succ acc) a = a.length
  | [] => rfl
  | _ :: a => by
    show Nat.succ (lrec 0 (fun _ _ acc => Nat.succ acc) a) = a.length + 1
    rw [lrec_len a]

theorem den_len (a : Tm G (.list t)) (r : Env G) : den (lenT a) r = (den a r).length := lrec_len (den a r)

/-- reverse as a right fold. -/
def revS {A : Type} : List A -> List A
  | [] => []
  | x :: a => revS a ++ [x]

theorem den_rev (a : Tm G (.list t)) (r : Env G) : den (revT a) r = revS (den a r) := by
  have hs : forall (x : Ty.D t) (tl acc : List (Ty.D t)),
      den (appT (.var .z) (.cons (.var (.s .z)) .nil)) (Env.cons (t := Ty.list t) acc (Env.cons (t := t) x (Env.cons (t := Ty.list t) tl r)))
      = acc ++ [x] := fun x tl acc => den_app _ _ _
  have e := lrec_congr ([] : List (Ty.D t)) _ _ hs (den a r)
  refine e.trans ?_
  generalize den a r = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    show lrec [] (fun x _ acc => acc ++ [x]) l ++ [x] = revS l ++ [x]
    rw [ih]

theorem den_hd (d : Tm G t) (a : Tm G (.list t)) (r : Env G) : den (hdT d a) r = lcase (den d r) (fun x _ => x) (den a r) := rfl
theorem den_tl (a : Tm G (.list t)) (r : Env G) : den (tlT a) r = lcase [] (fun _ tl => tl) (den a r) := rfl

end

/-- pointwise addition, to the shorter length. -/
def zipS : List Nat -> List Nat -> List Nat
  | x :: a, y :: b => (x + y) :: zipS a b
  | [], _ => []
  | _ :: _, [] => []

end Found.Pnp2989

#print axioms Found.Pnp2989.lrec_app
#print axioms Found.Pnp2989.den_app
#print axioms Found.Pnp2989.lrec_len
#print axioms Found.Pnp2989.den_len
#print axioms Found.Pnp2989.den_rev
#print axioms Found.Pnp2989.den_hd
#print axioms Found.Pnp2989.den_tl
