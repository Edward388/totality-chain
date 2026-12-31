/-
  T330 piece 3375. found/Pnp3375 -- chain 3, step 18t-11h-20m: value bounds for the token-stack run.
  runT o toks st of Pnp3025 folds the dispatch term chainT o over the reversed token list, starting from st. When an
  invariant I on stacks holds at the start, is kept by every step, and at every stack satisfying I the step term has
  value bound W (and every stack satisfying I codes in at most W bits), then every stack met satisfies I (inv_all) and
  runT o toks st has value bound W (vb_runT). So a value bound for the compiler term crT reduces to a stack invariant
  for its operations.
    * accF, inv_all, vb_runT.
  CIC dependence: none.
-/
import found.Pnp3025
import found.Pnp3004
namespace Found.Pnp3375
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3025 (TokT Ops cS chainT runT envS)

variable {G : List Ty} {V : Ty}

/-- the stack after folding the steps over a token list. -/
def accF (o : Ops G V) (r : Env G) (z : List (Ty.D V)) (u : List (Ty.D TokT)) : List (Ty.D V) :=
  lrec z (fun a tl acc => den (chainT o) (envS r acc a tl)) u

theorem inv_all (o : Ops G V) (r : Env G) (z : List (Ty.D V)) (I : List (Ty.D V) -> Prop) (hz : I z)
    (hs : forall (a : Ty.D TokT) (tl : List (Ty.D TokT)) (acc : List (Ty.D V)), I acc -> I (den (chainT o) (envS r acc a tl))) :
    forall u : List (Ty.D TokT), I (accF o r z u)
  | [] => hz
  | a :: tl => hs a tl _ (inv_all o r z I hz hs tl)

/-- **value bound for the token-stack run from a stack invariant.** -/
theorem vb_runT (W : Nat) (o : Ops G V) (toks : Tm G (.list TokT)) (st : Tm G (.list V)) (r : Env G)
    (I : List (Ty.D V) -> Prop) (hrt : VB W (Found.Pnp2989.revT toks) r) (hst : VB W st r) (h0 : I (den st r))
    (hc : forall acc : List (Ty.D V), I acc -> (cV (vc (.list V) acc)).length <= W)
    (hs : forall (a : Ty.D TokT) (tl : List (Ty.D TokT)) (acc : List (Ty.D V)), I acc -> I (den (chainT o) (envS r acc a tl)))
    (hv : forall (a : Ty.D TokT) (tl : List (Ty.D TokT)) (acc : List (Ty.D V)), I acc -> VB W (chainT o) (envS r acc a tl)) :
    VB W (runT o toks st) r :=
  ⟨hc _ (inv_all o r (den st r) I h0 hs (den (Found.Pnp2989.revT toks) r)), hrt, hst,
    rec_inv (fun a tl => VB W (chainT o) (envS r (accF o r (den st r) tl) a tl)) (fun _ => True)
      (fun a tl _ => hv a tl _ (inv_all o r (den st r) I h0 hs tl)) (fun _ _ _ => True.intro) _ True.intro⟩

end Found.Pnp3375

#print axioms Found.Pnp3375.inv_all
#print axioms Found.Pnp3375.vb_runT
