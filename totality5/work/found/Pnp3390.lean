/-
  T330 piece 3390. found/Pnp3390 -- chain 3, step 18t-11h-20r: value bounds for the token-stack run on the real tokens.
  vb_runT of Pnp3375 asks for a stack invariant kept by every step on every token, which no size bound can satisfy for
  the compiler operations (repeated gate tokens grow the stack). The fold only ever meets the suffixes of the reversed
  token list, with the stack folded from that suffix. So it is enough that every stack folded from a suffix codes in at
  most W bits and that the step term has value bound W at each suffix (vb_runS). IsSuf is the suffix relation, written
  by recursion on the longer list.
    * IsSuf, suf_refl, suf_tail, vb_runS.
  CIC dependence: none.
-/
import found.Pnp3375
namespace Found.Pnp3390
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3025 (TokT Ops cS chainT runT envS)
open Found.Pnp3375 (accF)

/-- u is a suffix of R. -/
def IsSuf {A : Type} (u : List A) : List A -> Prop
  | [] => u = []
  | x :: R => u = x :: R \/ IsSuf u R

theorem suf_refl {A : Type} : forall R : List A, IsSuf R R
  | [] => rfl
  | _ :: _ => Or.inl rfl

theorem suf_tail {A : Type} (x : A) (tl : List A) : forall R : List A, IsSuf (x :: tl) R -> IsSuf tl R
  | [], h => nomatch h
  | y :: R, h => by
    cases h with
    | inl e =>
      cases e
      exact Or.inr (suf_refl tl)
    | inr h' => exact Or.inr (suf_tail x tl R h')

variable {G : List Ty} {V : Ty}

/-- **value bound for the token-stack run from bounds on the suffixes of the real token list.** -/
theorem vb_runS (W : Nat) (o : Ops G V) (toks : Tm G (.list TokT)) (st : Tm G (.list V)) (r : Env G)
    (hrt : VB W (Found.Pnp2989.revT toks) r) (hst : VB W st r)
    (hc : forall u, IsSuf u (den (Found.Pnp2989.revT toks) r) -> (cV (vc (.list V) (accF o r (den st r) u))).length <= W)
    (hv : forall (a : Ty.D TokT) (tl : List (Ty.D TokT)), IsSuf (a :: tl) (den (Found.Pnp2989.revT toks) r) ->
      VB W (chainT o) (envS r (accF o r (den st r) tl) a tl)) :
    VB W (runT o toks st) r :=
  ⟨hc _ (suf_refl _), hrt, hst,
    rec_inv (fun a tl => VB W (chainT o) (envS r (accF o r (den st r) tl) a tl))
      (fun u => IsSuf u (den (Found.Pnp2989.revT toks) r))
      (fun a tl h => hv a tl h) (fun x tl h => suf_tail x tl _ h) _ (suf_refl _)⟩

end Found.Pnp3390

#print axioms Found.Pnp3390.suf_refl
#print axioms Found.Pnp3390.suf_tail
#print axioms Found.Pnp3390.vb_runS
