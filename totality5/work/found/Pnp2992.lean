/-
  T330 piece 2992. found/Pnp2992 -- cell 3, step C3-7 (s3, TL5g): pointwise addition of two lists as a TL term.
  zipT a b reverses a, folds over it from its first entry on with the pair (rest of b, reversed output), and reverses
  the output; its meaning is zipS (den_zip). The fold is compared with zipS through zfold_snd, by induction on a with
  the start pair general.
    * zstep, zipT, lrec_snoc, app_assoc', app_nil', revS_app, revS_revS, zipS_nil, zfold_snd, den_zip.
  CIC dependence: none.
-/
import found.Pnp2991
namespace Found.Pnp2992
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2989
open Found.Pnp2987

/-- one fold step: add the next entry of b to x. -/
def zstep (x : Nat) (p : List Nat × List Nat) : List Nat × List Nat :=
  lcase ([], p.2) (fun y ys => (ys, (x + y) :: p.2)) p.1

section
variable {G : List Ty}

def zipT (a b : Tm G (.list .nat)) : Tm G (.list .nat) :=
  revT (.snd (.listrec (revT a) (.pair b .nil)
    (.listcase (.fst (.var .z)) (.pair .nil (.snd (.var .z)))
      (.pair (.var (.s .z)) (.cons (addT (.var (.s (.s (.s .z)))) (.var .z)) (.snd (.var (.s (.s .z)))))))))

end

theorem lrec_snoc {A B : Type} (g : B -> A -> A) (z : A) (x : B) : forall l : List B,
    lrec z (fun y _ acc => g y acc) (l ++ [x]) = lrec (g x z) (fun y _ acc => g y acc) l
  | [] => rfl
  | y :: l => by
    show g y (lrec z (fun y _ acc => g y acc) (l ++ [x])) = g y (lrec (g x z) (fun y _ acc => g y acc) l)
    rw [lrec_snoc g z x l]

theorem app_assoc' : forall (a b c : List Nat), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => by
    show x :: ((a ++ b) ++ c) = x :: (a ++ (b ++ c))
    rw [app_assoc' a b c]

theorem app_nil' : forall a : List Nat, a ++ [] = a
  | [] => rfl
  | x :: a => by
    show x :: (a ++ []) = x :: a
    rw [app_nil' a]

theorem revS_app : forall (a b : List Nat), revS (a ++ b) = revS b ++ revS a
  | [], b => (app_nil' (revS b)).symm
  | x :: a, b => by
    show revS (a ++ b) ++ [x] = revS b ++ (revS a ++ [x])
    rw [revS_app a b, app_assoc']

theorem revS_revS : forall a : List Nat, revS (revS a) = a
  | [] => rfl
  | x :: a => by
    show revS (revS a ++ [x]) = x :: a
    rw [revS_app, revS_revS a]
    rfl

theorem zipS_nil : forall a : List Nat, zipS a [] = []
  | [] => rfl
  | _ :: _ => rfl

/-- **the fold computes the reversed sum list.** -/
theorem zfold_snd : forall (a b o : List Nat),
    (lrec (b, o) (fun x _ acc => zstep x acc) (revS a)).2 = revS (zipS a b) ++ o
  | [], _, _ => rfl
  | x :: a, [], o => by
    show (lrec (B := Nat) ([], o) (fun x _ acc => zstep x acc) (revS a ++ [x])).2 = revS (zipS (x :: a) []) ++ o
    rw [lrec_snoc]
    show (lrec ([], o) (fun x _ acc => zstep x acc) (revS a)).2 = o
    rw [zfold_snd a [] o, zipS_nil]
    rfl
  | x :: a, y :: b, o => by
    show (lrec (B := Nat) (y :: b, o) (fun x _ acc => zstep x acc) (revS a ++ [x])).2 = revS ((x + y) :: zipS a b) ++ o
    rw [lrec_snoc]
    show (lrec (b, (x + y) :: o) (fun x _ acc => zstep x acc) (revS a)).2 = (revS (zipS a b) ++ [x + y]) ++ o
    rw [zfold_snd a b ((x + y) :: o), app_assoc']
    rfl

/-- **the meaning of zipT.** -/
theorem den_zip {G : List Ty} (a b : Tm G (.list .nat)) (r : Env G) : den (zipT a b) r = zipS (den a r) (den b r) := by
  have hs : forall (x : Nat) (tl : List Nat) (acc : List Nat × List Nat),
      den (G := Ty.prod (Ty.list Ty.nat) (Ty.list Ty.nat) :: Ty.nat :: Ty.list Ty.nat :: G)
        (.listcase (.fst (.var .z)) (.pair .nil (.snd (.var .z)))
          (.pair (.var (.s .z)) (.cons (addT (.var (.s (.s (.s .z)))) (.var .z)) (.snd (.var (.s (.s .z)))))))
        (Env.cons acc (Env.cons x (Env.cons tl r))) = zstep x acc := by
    intro x tl acc
    cases acc with
    | mk bs o =>
      cases bs with
      | nil => rfl
      | cons y ys =>
        show (ys, den (addT (G := Ty.nat :: Ty.list Ty.nat :: Ty.prod (Ty.list Ty.nat) (Ty.list Ty.nat) :: Ty.nat :: Ty.list Ty.nat :: G)
          (.var (.s (.s (.s .z)))) (.var .z)) _ :: o) = (ys, (x + y) :: o)
        rw [den_add]
        rfl
  show den (revT _) r = _
  rw [den_rev]
  show revS (lrec (den b r, []) (fun x tl acc => den (G := Ty.prod (Ty.list Ty.nat) (Ty.list Ty.nat) :: Ty.nat :: Ty.list Ty.nat :: G)
        (.listcase (.fst (.var .z)) (.pair .nil (.snd (.var .z)))
          (.pair (.var (.s .z)) (.cons (addT (.var (.s (.s (.s .z)))) (.var .z)) (.snd (.var (.s (.s .z)))))))
        (Env.cons acc (Env.cons x (Env.cons tl r)))) (den (revT a) r)).2 = _
  have e := lrec_congr (den b r, ([] : List Nat)) _ (fun x _ acc => zstep x acc) hs (den (revT a) r)
  refine (congrArg (fun p => revS p.2) e).trans ?_
  show revS (lrec (den b r, ([] : List Nat)) (fun x _ acc => zstep x acc) (den (revT a) r)).2 = _
  rw [den_rev]
  have z := zfold_snd (den a r) (den b r) []
  rw [app_nil'] at z
  exact (congrArg revS z).trans (revS_revS _)

end Found.Pnp2992

#print axioms Found.Pnp2992.lrec_snoc
#print axioms Found.Pnp2992.app_assoc'
#print axioms Found.Pnp2992.app_nil'
#print axioms Found.Pnp2992.revS_app
#print axioms Found.Pnp2992.revS_revS
#print axioms Found.Pnp2992.zipS_nil
#print axioms Found.Pnp2992.zfold_snd
#print axioms Found.Pnp2992.den_zip
