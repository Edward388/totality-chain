/-
  T330 piece 3025. found/Pnp3025 -- chain 3, step C3-7 s4 (TLA2): the stack fold of formula tokens as one TL term.
  The algebra of Pnp3023 is given by TL terms over a base context G (opVar under the argument, opNeg/opAnd/opOr under
  the value, opMod under the value and the modulus, opCons under the head and the tail, opNil and opDflt closed);
  alOf r is the algebra they mean in the environment r. stepT is one token step inside a list-recursion step (a tag
  dispatch by seven nested natcase, each branch shifted with wk1), and runT runs the steps over the reversed token
  list. den_stepT: one step means stepS (alOf r); den_runT: runT toks st means runSt (alOf r) st toks.
    * TokT, Ops, alOf, cS, c0 ... c6, chainT, stepT, runT, lrec_app1, lrec_runSt, den_c0 ... den_c6, den_stepT, den_runT.
  CIC dependence: none.
-/
import found.Pnp3023
import found.Pnp2989
namespace Found.Pnp3025
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (Rn lift ren Agree agree_lift den_ren wk1 den_wk1 lrec_congr)
open Found.Pnp2988 (w3 agree_w3)
open Found.Pnp2989 (revT hdT tlT revS den_rev den_hd den_tl)
open Found.Pnp3023 (Alg topS restS stepS runSt)

/-- the token type: (tag, argument). -/
abbrev TokT : Ty := .prod .nat .nat

/-- the algebra as TL terms over the base context G. -/
structure Ops (G : List Ty) (V : Ty) where
  opVar : Tm (.nat :: G) V
  opNeg : Tm (V :: G) V
  opAnd : Tm (V :: G) V
  opOr : Tm (V :: G) V
  opMod : Tm (V :: .nat :: G) V
  opNil : Tm G V
  opCons : Tm (V :: V :: G) V
  opDflt : Tm G V

variable {G : List Ty} {V : Ty}

/-- the algebra the terms mean in the environment r. -/
def alOf (o : Ops G V) (r : Env G) : Alg (Ty.D V) :=
  { var := fun a => den o.opVar (.cons a r), neg := fun v => den o.opNeg (.cons v r),
    andG := fun v => den o.opAnd (.cons v r), orG := fun v => den o.opOr (.cons v r),
    modG := fun m v => den o.opMod (.cons v (.cons m r)), nil := den o.opNil r,
    cons := fun h t => den o.opCons (.cons h (.cons t r)), dflt := den o.opDflt r }

/-- the context of a list-recursion step: accumulator, token, rest of the list. -/
abbrev cS (G : List Ty) (V : Ty) : List Ty := .list V :: TokT :: .list TokT :: G

def W3 : Rn G (cS G V) := w3 (.list V) TokT (.list TokT)

def accT : Tm (cS G V) (.list V) := .var .z
def argT : Tm (cS G V) .nat := .snd (.var (.s .z))
def tagT : Tm (cS G V) .nat := .fst (.var (.s .z))
def dfT (o : Ops G V) : Tm (cS G V) V := ren o.opDflt W3

def c0 (o : Ops G V) : Tm (cS G V) (.list V) := .cons (.lett argT (ren o.opVar (lift .nat W3))) accT
def c1 (op : Tm (V :: G) V) (o : Ops G V) : Tm (cS G V) (.list V) :=
  .cons (.lett (hdT (dfT o) accT) (ren op (lift V W3))) (tlT accT)
def c4 (o : Ops G V) : Tm (cS G V) (.list V) :=
  .cons (.lett argT (.lett (hdT (ren (dfT o) (wk1 .nat)) (.var (.s .z))) (ren o.opMod (lift V (lift .nat W3)))))
    (tlT accT)
def c5 (o : Ops G V) : Tm (cS G V) (.list V) := .cons (ren o.opNil W3) accT
def c6 (o : Ops G V) : Tm (cS G V) (.list V) :=
  .cons (.lett (hdT (dfT o) (tlT accT))
      (.lett (hdT (ren (dfT o) (wk1 V)) (.var (.s .z))) (ren o.opCons (lift V (lift V W3)))))
    (tlT (tlT accT))

/-- shift by one new natural number. -/
def sh {H : List Ty} {t : Ty} (tm : Tm H t) : Tm (.nat :: H) t := ren tm (wk1 .nat)

/-- the tag dispatch. -/
def chainT (o : Ops G V) : Tm (cS G V) (.list V) :=
  .natcase tagT (c0 o)
   (.natcase (.var .z) (sh (c1 o.opNeg o))
    (.natcase (.var .z) (sh (sh (c1 o.opAnd o)))
     (.natcase (.var .z) (sh (sh (sh (c1 o.opOr o))))
      (.natcase (.var .z) (sh (sh (sh (sh (c4 o)))))
       (.natcase (.var .z) (sh (sh (sh (sh (sh (c5 o))))))
        (.natcase (.var .z) (sh (sh (sh (sh (sh (sh (c6 o)))))))
          (sh (sh (sh (sh (sh (sh (sh accT)))))))))))))

/-- the fold over the reversed token list. -/
def runT (o : Ops G V) (toks : Tm G (.list TokT)) (st : Tm G (.list V)) : Tm G (.list V) :=
  .listrec (revT toks) st (chainT o)

/-- the step environment. -/
abbrev envS (r : Env G) (acc : List (Ty.D V)) (tok : Nat × Nat) (tl : List (Nat × Nat)) : Env (cS G V) :=
  .cons acc (.cons (t := TokT) tok (.cons (t := .list TokT) tl r))

theorem agW (r : Env G) (acc : List (Ty.D V)) (tok : Nat × Nat) (tl : List (Nat × Nat)) :
    Agree (W3 (G := G) (V := V)) r (envS r acc tok tl) :=
  agree_w3 (G := G) (.list V) TokT (.list TokT) r acc tok tl

theorem den_dfT (o : Ops G V) (r : Env G) (acc : List (Ty.D V)) (tok : Nat × Nat) (tl : List (Nat × Nat)) :
    den (dfT o) (envS r acc tok tl) = den o.opDflt r :=
  den_ren o.opDflt W3 r _ (agW r acc tok tl)

theorem top_hd {A : Type} (d : A) : forall l : List A, lcase d (fun x _ => x) l = topS d l
  | [] => rfl
  | _ :: _ => rfl

theorem rest_tl {A : Type} : forall l : List A, lcase [] (fun _ t => t) l = restS l
  | [] => rfl
  | _ :: _ => rfl

theorem den_top {H : List Ty} {t : Ty} (d : Tm H t) (a : Tm H (.list t)) (e : Env H) :
    den (hdT d a) e = topS (den d e) (den a e) := (den_hd d a e).trans (top_hd _ _)

theorem den_rest {H : List Ty} {t : Ty} (a : Tm H (.list t)) (e : Env H) :
    den (tlT a) e = restS (den a e) := (den_tl a e).trans (rest_tl _)

theorem den_sh {H : List Ty} {t : Ty} (tm : Tm H t) (e : Env H) (x : Nat) : den (sh tm) (.cons x e) = den tm e :=
  den_ren tm (wk1 .nat) e _ (fun _ _ => rfl)

theorem den_c0 (o : Ops G V) (r : Env G) (acc : List (Ty.D V)) (a : Nat) (tl : List (Nat × Nat)) :
    den (c0 o) (envS r acc (0, a) tl) = (alOf o r).var a :: acc := by
  show den (ren o.opVar (lift .nat W3)) (.cons a (envS r acc (0, a) tl)) :: acc = den o.opVar (.cons a r) :: acc
  rw [den_ren o.opVar (lift .nat W3) (.cons a r) _ (agree_lift .nat W3 r _ (agW r acc (0, a) tl) a)]

theorem den_c1 (op : Tm (V :: G) V) (o : Ops G V) (r : Env G) (acc : List (Ty.D V)) (tok : Nat × Nat)
    (tl : List (Nat × Nat)) :
    den (c1 op o) (envS r acc tok tl) = den op (.cons (topS (den o.opDflt r) acc) r) :: restS acc := by
  have e1 : den (hdT (dfT o) accT) (envS r acc tok tl) = topS (den o.opDflt r) acc :=
    (den_top _ _ _).trans (congrArg (fun u => topS u acc) (den_dfT o r acc tok tl))
  show den (ren op (lift V W3)) (.cons (den (hdT (dfT o) accT) (envS r acc tok tl)) (envS r acc tok tl)) ::
      den (tlT accT) (envS r acc tok tl) = _
  rw [e1, den_rest, den_ren op (lift V W3) (.cons (topS (den o.opDflt r) acc) r) _
    (agree_lift V W3 r _ (agW r acc tok tl) _)]
  rfl

theorem den_c4 (o : Ops G V) (r : Env G) (acc : List (Ty.D V)) (a : Nat) (tl : List (Nat × Nat)) :
    den (c4 o) (envS r acc (4, a) tl) = (alOf o r).modG a (topS (alOf o r).dflt acc) :: restS acc := by
  have e1 : den (hdT (ren (dfT o) (wk1 .nat)) (.var (.s .z))) (.cons a (envS r acc (4, a) tl)) =
      topS (den o.opDflt r) acc :=
    (den_top _ _ _).trans (congrArg (fun u => topS u acc)
      ((den_ren (dfT o) (wk1 .nat) (envS r acc (4, a) tl) _ (fun _ _ => rfl)).trans (den_dfT o r acc (4, a) tl)))
  show den (ren o.opMod (lift V (lift .nat W3)))
      (.cons (den (hdT (ren (dfT o) (wk1 .nat)) (.var (.s .z))) (.cons a (envS r acc (4, a) tl)))
        (.cons a (envS r acc (4, a) tl))) :: den (tlT accT) (envS r acc (4, a) tl) = _
  rw [e1, den_rest, den_ren o.opMod (lift V (lift .nat W3)) (.cons (topS (den o.opDflt r) acc) (.cons a r)) _
    (agree_lift V _ _ _ (agree_lift .nat W3 r _ (agW r acc (4, a) tl) a) _)]
  rfl

theorem den_c5 (o : Ops G V) (r : Env G) (acc : List (Ty.D V)) (tok : Nat × Nat) (tl : List (Nat × Nat)) :
    den (c5 o) (envS r acc tok tl) = (alOf o r).nil :: acc := by
  show den (ren o.opNil W3) (envS r acc tok tl) :: acc = den o.opNil r :: acc
  rw [den_ren o.opNil W3 r _ (agW r acc tok tl)]

theorem den_c6 (o : Ops G V) (r : Env G) (acc : List (Ty.D V)) (tok : Nat × Nat) (tl : List (Nat × Nat)) :
    den (c6 o) (envS r acc tok tl) =
      (alOf o r).cons (topS (alOf o r).dflt acc) (topS (alOf o r).dflt (restS acc)) :: restS (restS acc) := by
  have e1 : den (hdT (dfT o) (tlT accT)) (envS r acc tok tl) = topS (den o.opDflt r) (restS acc) :=
    (den_top _ _ _).trans (by rw [den_dfT, den_rest]; rfl)
  have e2 : forall u : Ty.D V, den (hdT (ren (dfT o) (wk1 V)) (.var (.s .z))) (.cons u (envS r acc tok tl)) =
      topS (den o.opDflt r) acc := fun u =>
    (den_top _ _ _).trans (congrArg (fun w => topS w acc)
      ((den_ren (dfT o) (wk1 V) (envS r acc tok tl) _ (fun _ _ => rfl)).trans (den_dfT o r acc tok tl)))
  show den (ren o.opCons (lift V (lift V W3)))
      (.cons (den (hdT (ren (dfT o) (wk1 V)) (.var (.s .z)))
          (.cons (den (hdT (dfT o) (tlT accT)) (envS r acc tok tl)) (envS r acc tok tl)))
        (.cons (den (hdT (dfT o) (tlT accT)) (envS r acc tok tl)) (envS r acc tok tl))) ::
      den (tlT (tlT accT)) (envS r acc tok tl) = _
  rw [e2, e1, den_ren o.opCons (lift V (lift V W3))
    (.cons (topS (den o.opDflt r) acc) (.cons (topS (den o.opDflt r) (restS acc)) r)) _
    (agree_lift V _ _ _ (agree_lift V W3 r _ (agW r acc tok tl) _) _), den_rest, den_rest]
  rfl

/-- **one token step.** -/
theorem den_stepT (o : Ops G V) (r : Env G) (acc : List (Ty.D V)) (tl : List (Nat × Nat)) :
    forall tok : Nat × Nat, den (chainT o) (envS r acc tok tl) = stepS (alOf o r) acc tok
  | (0, a) => den_c0 o r acc a tl
  | (1, a) => by
    show den (sh (c1 o.opNeg o)) (.cons (0 : Nat) (envS r acc (1, a) tl)) = _
    rw [den_sh, den_c1]; rfl
  | (2, a) => by
    show den (sh (sh (c1 o.opAnd o))) (.cons (0 : Nat) (.cons (1 : Nat) (envS r acc (2, a) tl))) = _
    rw [den_sh, den_sh, den_c1]; rfl
  | (3, a) => by
    show den (sh (sh (sh (c1 o.opOr o)))) (.cons (0 : Nat) (.cons (1 : Nat) (.cons (2 : Nat) (envS r acc (3, a) tl)))) = _
    rw [den_sh, den_sh, den_sh, den_c1]; rfl
  | (4, a) => by
    show den (sh (sh (sh (sh (c4 o))))) (.cons (0 : Nat) (.cons (1 : Nat) (.cons (2 : Nat) (.cons (3 : Nat) (envS r acc (4, a) tl))))) = _
    rw [den_sh, den_sh, den_sh, den_sh, den_c4]; rfl
  | (5, a) => by
    show den (sh (sh (sh (sh (sh (c5 o)))))) (.cons (0 : Nat) (.cons (1 : Nat) (.cons (2 : Nat) (.cons (3 : Nat) (.cons (4 : Nat) (envS r acc (5, a) tl)))))) = _
    rw [den_sh, den_sh, den_sh, den_sh, den_sh, den_c5]; rfl
  | (6, a) => by
    show den (sh (sh (sh (sh (sh (sh (c6 o)))))))
      (.cons (0 : Nat) (.cons (1 : Nat) (.cons (2 : Nat) (.cons (3 : Nat) (.cons (4 : Nat) (.cons (5 : Nat) (envS r acc (6, a) tl))))))) = _
    rw [den_sh, den_sh, den_sh, den_sh, den_sh, den_sh, den_c6]; rfl
  | (k + 7, a) => by
    show den (sh (sh (sh (sh (sh (sh (sh accT)))))))
      (.cons (k : Nat) (.cons (k + 1 : Nat) (.cons (k + 2 : Nat) (.cons (k + 3 : Nat) (.cons (k + 4 : Nat) (.cons (k + 5 : Nat)
        (.cons (k + 6 : Nat) (envS r acc (k + 7, a) tl)))))))) = _
    rw [den_sh, den_sh, den_sh, den_sh, den_sh, den_sh, den_sh]; rfl

theorem lrec_app1 {A B : Type} (f : B -> A -> A) (z : A) (b : B) : forall a : List B,
    lrec z (fun x _ acc => f x acc) (a ++ [b]) = lrec (f b z) (fun x _ acc => f x acc) a
  | [] => rfl
  | x :: a => by
    show f x (lrec z (fun x _ acc => f x acc) (a ++ [b])) = f x (lrec (f b z) (fun x _ acc => f x acc) a)
    rw [lrec_app1 f z b a]

theorem lrec_runSt {A : Type} (al : Alg A) : forall (l : List (Nat × Nat)) (st : List A),
    lrec st (fun x _ acc => stepS al acc x) (revS l) = runSt al st l
  | [], _ => rfl
  | b :: l, st => by
    show lrec st (fun x _ acc => stepS al acc x) (revS l ++ [b]) = runSt al (stepS al st b) l
    rw [lrec_app1 (fun x acc => stepS al acc x) st b (revS l)]
    exact lrec_runSt al l (stepS al st b)

/-- **the TL term runT computes the stack fold.** -/
theorem den_runT (o : Ops G V) (toks : Tm G (.list TokT)) (st : Tm G (.list V)) (r : Env G) :
    den (runT o toks st) r = runSt (alOf o r) (den st r) (den toks r) := by
  show lrec (den st r) (fun a tl acc => den (chainT o) (envS r acc a tl)) (den (revT toks) r) = _
  refine (lrec_congr (A := List (Ty.D V)) (B := Nat × Nat) (den st r) _ (fun x _ acc => stepS (alOf o r) acc x)
    (fun x tl acc => den_stepT o r acc tl x) _).trans ?_
  rw [den_rev]
  exact lrec_runSt (alOf o r) (den toks r) (den st r)

end Found.Pnp3025

#print axioms Found.Pnp3025.agW
#print axioms Found.Pnp3025.den_dfT
#print axioms Found.Pnp3025.top_hd
#print axioms Found.Pnp3025.rest_tl
#print axioms Found.Pnp3025.den_top
#print axioms Found.Pnp3025.den_rest
#print axioms Found.Pnp3025.den_sh
#print axioms Found.Pnp3025.den_c0
#print axioms Found.Pnp3025.den_c1
#print axioms Found.Pnp3025.den_c4
#print axioms Found.Pnp3025.den_c5
#print axioms Found.Pnp3025.den_c6
#print axioms Found.Pnp3025.den_stepT
#print axioms Found.Pnp3025.lrec_app1
#print axioms Found.Pnp3025.lrec_runSt
#print axioms Found.Pnp3025.den_runT
