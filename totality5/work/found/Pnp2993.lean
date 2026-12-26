/-
  T330 piece 2993. found/Pnp2993 -- cell 3, step C3-7 (s3, TL5h): one zeta stage as a TL term.
  stageT folds over the list of blocks from the right with the pair (waiting block, output): a block meets a waiting
  block P and is merged into X ++ zipS X P. On lists of even length (EvL) this is stage of Pnp2991 (rfold_stage,
  den_stage). The lists that the zeta pass merges are even: the children lists of full trees of positive depth
  (ev_pairs).
    * sstep, EvL, stageT, rfold_stage, den_stage, ev_pairs.
  CIC dependence: none.
-/
import found.Pnp2992
namespace Found.Pnp2993
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2987
open Found.Pnp2989
open Found.Pnp2991
open Found.Pnp2992
open LibAccZetaTree (BT Full zeta)

/-- one fold step over a block. -/
def sstep (X : List Nat) (p : List (List Nat) × List (List Nat)) : List (List Nat) × List (List Nat) :=
  lcase ([X], p.2) (fun P _ => ([], (X ++ zipS X P) :: p.2)) p.1

/-- even length. -/
def EvL {A : Type} : List A -> Prop
  | [] => True
  | [_] => False
  | _ :: _ :: r => EvL r

section
variable {G : List Ty}

def stageT (L : Tm G (.list (.list .nat))) : Tm G (.list (.list .nat)) :=
  .snd (.listrec L (.pair .nil .nil)
    (.listcase (.fst (.var .z)) (.pair (.cons (.var (.s .z)) .nil) (.snd (.var .z)))
      (.pair .nil (.cons (appT (.var (.s (.s (.s .z)))) (zipT (.var (.s (.s (.s .z)))) (.var .z))) (.snd (.var (.s (.s .z))))))))

end

theorem rfold_stage : forall L : List (List Nat), EvL L ->
    lrec ([], []) (fun X _ acc => sstep X acc) L = ([], stage L)
  | [], _ => rfl
  | [_], h => nomatch h
  | A :: B :: rest, h => by
    show sstep A (sstep B (lrec ([], []) (fun X _ acc => sstep X acc) rest)) = ([], (A ++ zipS A B) :: stage rest)
    rw [rfold_stage rest h]
    rfl

theorem den_stage {G : List Ty} (L : Tm G (.list (.list .nat))) (r : Env G) (h : EvL (den L r)) :
    den (stageT L) r = stage (den L r) := by
  have hs : forall (X : List Nat) (tl : List (List Nat)) (acc : List (List Nat) × List (List Nat)),
      den (G := Ty.prod (Ty.list (Ty.list Ty.nat)) (Ty.list (Ty.list Ty.nat)) :: Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G)
        (.listcase (.fst (.var .z)) (.pair (.cons (.var (.s .z)) .nil) (.snd (.var .z)))
          (.pair .nil (.cons (appT (.var (.s (.s (.s .z)))) (zipT (.var (.s (.s (.s .z)))) (.var .z))) (.snd (.var (.s (.s .z)))))))
        (Env.cons acc (Env.cons X (Env.cons tl r))) = sstep X acc := by
    intro X tl acc
    cases acc with
    | mk pd o =>
      cases pd with
      | nil => rfl
      | cons P ps =>
        show ([], den (appT (G := Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: Ty.prod (Ty.list (Ty.list Ty.nat)) (Ty.list (Ty.list Ty.nat)) ::
            Ty.list Ty.nat :: Ty.list (Ty.list Ty.nat) :: G) (.var (.s (.s (.s .z)))) (zipT (.var (.s (.s (.s .z)))) (.var .z))) _ :: o)
          = ([], (X ++ zipS X P) :: o)
        rw [den_app, den_zip]
        rfl
  have e := lrec_congr (([] : List (List Nat)), ([] : List (List Nat))) _ (fun X _ acc => sstep X acc) hs (den L r)
  refine (congrArg (fun p => p.2) e).trans ?_
  exact congrArg (fun p => p.2) (rfold_stage (den L r) h)

theorem ev_pairs (j : Nat) : forall ts : List BT, AllF (j + 1) ts -> EvL (mapZ (pairs ts))
  | [], _ => trivial
  | .leaf _ :: _, h => nomatch h.1
  | .node _ _ :: ts, h => ev_pairs j ts h.2

end Found.Pnp2993

#print axioms Found.Pnp2993.rfold_stage
#print axioms Found.Pnp2993.den_stage
#print axioms Found.Pnp2993.ev_pairs
