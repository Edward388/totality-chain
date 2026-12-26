/-
  T330 piece 3150. found/Pnp3150 -- chain 3, step C3-7 s4 (TLA9f-16m, route R2): window 4's list tools as TL terms.
  mapGT f l and bindGT f l run a body f (in the context extended by one entry) over a list by list recursion; the body
  is moved under the recursion context by the renaming rh (head at index 1). Their values are mapL and bindL of the
  body's value (den_mapGT, den_bindGT). From them prodGT and tupGT give window 4's prodL and tupL (den_prodGT,
  den_tupGT, the latter by recursion on the tuple length).
    * rh, agree_rh, lrec_map, lrec_bind, mapGT, den_mapGT, bindGT, den_bindGT, prodGT, den_prodGT, wN, den_wN, tupGT,
      nrec_tup, den_tupGT.
  CIC dependence: none.
-/
import found.Pnp3146
namespace Found.Pnp3150
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (Rn Agree ren wk1 den_ren den_wk1 lrec_congr)
open Found.Pnp2989 (appT den_app)
open LibAccFqRounds (mapL bindL tupL prodL)

variable {G : List Ty}

/-- the renaming of a one-entry body under list recursion: the entry is the head. -/
def rh {a b : Ty} : Rn (a :: G) (b :: a :: .list a :: G)
  | _, .z => .s .z
  | _, .s v => .s (.s (.s v))

theorem agree_rh {a b : Ty} (r : Env G) (x : Ty.D a) (acc : Ty.D b) (tl : List (Ty.D a)) :
    Agree (rh (G := G) (a := a) (b := b)) (Env.cons x r)
      (Env.cons (t := b) acc (Env.cons (t := a) x (Env.cons (t := .list a) tl r))) := by
  intro t v
  cases v with
  | z => rfl
  | s v => rfl

theorem lrec_map {A B : Type} (g : A -> B) : forall l : List A, lrec ([] : List B) (fun x _ acc => g x :: acc) l = mapL g l
  | [] => rfl
  | x :: l => congrArg (List.cons (g x)) (lrec_map g l)

theorem lrec_bind {A B : Type} (g : A -> List B) : forall l : List A,
    lrec ([] : List B) (fun x _ acc => List.append (g x) acc) l = bindL g l
  | [] => rfl
  | x :: l => congrArg (List.append (g x)) (lrec_bind g l)

/-- map a body over a list. -/
def mapGT {a b : Ty} (f : Tm (a :: G) b) (l : Tm G (.list a)) : Tm G (.list b) :=
  .listrec l .nil (.cons (ren f rh) (.var .z))

theorem den_mapGT {a b : Ty} (f : Tm (a :: G) b) (l : Tm G (.list a)) (r : Env G) :
    den (mapGT f l) r = mapL (fun x => den f (Env.cons x r)) (den l r) := by
  show lrec ([] : List (Ty.D b)) (fun x tl acc => den (ren f rh)
      (Env.cons (t := .list b) acc (Env.cons (t := a) x (Env.cons (t := .list a) tl r))) :: acc) (den l r) = _
  have e := lrec_congr (A := List (Ty.D b)) (B := Ty.D a) [] (fun x tl acc => den (ren f rh)
      (Env.cons (t := .list b) acc (Env.cons (t := a) x (Env.cons (t := .list a) tl r))) :: acc)
    (fun x _ acc => den f (Env.cons x r) :: acc)
    (fun x tl acc => congrArg (fun s => s :: acc) (den_ren f rh _ _ (agree_rh (b := .list b) r x acc tl))) (den l r)
  exact e.trans (lrec_map _ _)

/-- concatenate a list-valued body over a list. -/
def bindGT {a b : Ty} (f : Tm (a :: G) (.list b)) (l : Tm G (.list a)) : Tm G (.list b) :=
  .listrec l .nil (appT (ren f rh) (.var .z))

theorem den_bindGT {a b : Ty} (f : Tm (a :: G) (.list b)) (l : Tm G (.list a)) (r : Env G) :
    den (bindGT f l) r = bindL (fun x => den f (Env.cons x r)) (den l r) := by
  show lrec ([] : List (Ty.D b)) (fun x tl acc => den (appT (ren f rh) (.var .z))
      (Env.cons (t := .list b) acc (Env.cons (t := a) x (Env.cons (t := .list a) tl r)))) (den l r) = _
  have e := lrec_congr (A := List (Ty.D b)) (B := Ty.D a) [] (fun x tl acc => den (appT (ren f rh) (.var .z))
      (Env.cons (t := .list b) acc (Env.cons (t := a) x (Env.cons (t := .list a) tl r))))
    (fun x _ acc => List.append (den f (Env.cons x r)) acc)
    (fun x tl acc => (den_app _ _ _).trans (congrArg (fun s => List.append s acc) (den_ren f rh _ _ (agree_rh (b := .list b) r x acc tl))))
    (den l r)
  exact e.trans (lrec_bind _ _)

/-- all pairs of two lists. -/
def prodGT {a b : Ty} (xs : Tm G (.list a)) (ys : Tm G (.list b)) : Tm G (.list (.prod a b)) :=
  bindGT (mapGT (.pair (.var (.s .z)) (.var .z)) (ren ys (wk1 a))) xs

theorem den_prodGT {a b : Ty} (xs : Tm G (.list a)) (ys : Tm G (.list b)) (r : Env G) :
    den (prodGT xs ys) r = prodL (den xs r) (den ys r) := by
  unfold prodGT
  rw [den_bindGT]
  show bindL _ (den xs r) = bindL (fun x => mapL (fun y => (x, y)) (den ys r)) (den xs r)
  exact Found.Pnp3146.bind_congr _ _ (fun x => by
    rw [den_mapGT, den_wk1]
    rfl) _

/-- weaken past a recursion step. -/
def wN {a t : Ty} (L : Tm G t) : Tm (a :: .nat :: G) t := ren (ren L (wk1 .nat)) (wk1 a)

theorem den_wN {a t : Ty} (L : Tm G t) (r : Env G) (k : Nat) (acc : Ty.D a) :
    den (wN (a := a) L) (Env.cons (t := a) acc (Env.cons (t := .nat) k r)) = den L r :=
  (den_wk1 a (ren L (wk1 .nat)) (Env.cons (t := .nat) k r) acc).trans (den_wk1 .nat L r k)

/-- the tuple step body. -/
def tupB {t : Ty} (L : Tm G (.list t)) : Tm (.list (.list t) :: .nat :: G) (.list (.list t)) :=
  bindGT (mapGT (.cons (.var (.s .z)) (.var .z)) (.var (.s .z))) (wN L)

/-- all tuples of length n over a list. -/
def tupGT {t : Ty} (L : Tm G (.list t)) (n : Tm G .nat) : Tm G (.list (.list t)) :=
  .natrec n (.cons .nil .nil) (tupB L)

theorem nrec_tup {t : Ty} (L : Tm G (.list t)) (r : Env G) : forall k : Nat,
    nrec ([[]] : Ty.D (.list (.list t))) (fun i acc => den (tupB L) (Env.cons (t := .list (.list t)) acc (Env.cons (t := .nat) i r))) k =
      tupL (den L r) k
  | 0 => rfl
  | k + 1 => by
    show den (tupB L) (Env.cons (t := .list (.list t)) (nrec ([[]] : Ty.D (.list (.list t)))
      (fun i acc => den (tupB L) (Env.cons (t := .list (.list t)) acc (Env.cons (t := .nat) i r))) k) (Env.cons (t := .nat) k r)) = _
    refine (congrArg (fun s => den (tupB L) (Env.cons (t := .list (.list t)) s (Env.cons (t := .nat) k r)))
      (nrec_tup L r k)).trans ?_
    refine (den_bindGT _ _ _).trans ?_
    refine (congrArg (fun s => bindL (fun x => den (mapGT (G := t :: Ty.list (.list t) :: .nat :: G) (.cons (.var (.s .z)) (.var .z))
      (.var (.s .z))) (Env.cons (t := t) x (Env.cons (t := .list (.list t)) (tupL (den L r) k) (Env.cons (t := .nat) k r)))) s)
      (den_wN (a := .list (.list t)) L r k (tupL (den L r) k))).trans ?_
    exact Found.Pnp3146.bind_congr _ (fun a => mapL (fun τ => a :: τ) (tupL (den L r) k)) (fun x => den_mapGT _ _ _) _

theorem den_tupGT {t : Ty} (L : Tm G (.list t)) (n : Tm G .nat) (r : Env G) :
    den (tupGT L n) r = tupL (den L r) (den n r) :=
  nrec_tup L r (den n r)

end Found.Pnp3150

#print axioms Found.Pnp3150.agree_rh
#print axioms Found.Pnp3150.lrec_map
#print axioms Found.Pnp3150.lrec_bind
#print axioms Found.Pnp3150.den_mapGT
#print axioms Found.Pnp3150.den_bindGT
#print axioms Found.Pnp3150.den_prodGT
#print axioms Found.Pnp3150.den_wN
#print axioms Found.Pnp3150.nrec_tup
#print axioms Found.Pnp3150.den_tupGT
