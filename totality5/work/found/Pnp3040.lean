/-
  T330 piece 3040. found/Pnp3040 -- chain 3, step C3-7 s4 (TLA8c): the tokens of orRest k f as a TL term.
  foldTk is a left fold that puts the cons token between the restricted token lists (foldTk_eq), so it is a list
  recursion over the reversed list (foldTkT, den_foldTkT via lrec_foldl). mapRsT maps the restriction tokens rsTkT over
  a list of assignments (den_mapRsT). orRestT k toks folds the restrictions over allBitsT k and ends with the OR token;
  when toks means the tokens of f, orRestT means the tokens of orRest k f (den_orRestT, from tk_orRest of Pnp3034).
    * foldTk_eq, foldTkT, den_foldTkT, mapRsT, den_mapRsT, orRestT, den_orRestT.
  CIC dependence: none.
-/
import found.Pnp3038
namespace Found.Pnp3040
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (Rn ren den_ren lrec_congr)
open Found.Pnp2988 (w3 agree_w3)
open Found.Pnp2989 (appT revT den_app den_rev revS)
open Found.Pnp3028 (foldlS lrec_foldl)
open Found.Pnp3025 (TokT)
open Found.Pnp3029 (numT)
open Found.Pnp3032 (appL app_eq)
open Found.Pnp3034 (rsTk foldTk tk_orRest)
open Found.Pnp3036 (allBitsT den_allBitsT)
open Found.Pnp3038 (rsTkT den_rsTkT)
open Found.Pnp815 (AF)
open Found.Pnp3023 (tkA)
open LibAccRestrict (orRest)

def gF (acc t : List (Nat × Nat)) : List (Nat × Nat) := appL t ((6, 0) :: acc)

theorem foldTk_eq : forall (ts : List (List (Nat × Nat))) (s : List (Nat × Nat)),
    foldTk ts s = (5, 0) :: foldlS gF s ts
  | [], _ => rfl
  | t :: ts, s => foldTk_eq ts (appL t ((6, 0) :: s))

variable {G : List Ty}

abbrev FC (G : List Ty) : List Ty := .list TokT :: .list TokT :: .list (.list TokT) :: G

/-- the fold with cons tokens, as a TL term. -/
def foldTkT (ts : Tm G (.list (.list TokT))) (s : Tm G (.list TokT)) : Tm G (.list TokT) :=
  .cons (.pair (numT 5) (numT 0))
    (.listrec (revT ts) s (appT (G := FC G) (.var (.s .z)) (.cons (.pair (numT 6) (numT 0)) (.var .z))))

theorem den_foldTkT (ts : Tm G (.list (.list TokT))) (s : Tm G (.list TokT)) (r : Env G) :
    den (foldTkT ts s) r = foldTk (den ts r) (den s r) := by
  refine Eq.trans ?_ (foldTk_eq (den ts r) (den s r)).symm
  refine congrArg (List.cons ((5 : Nat), (0 : Nat))) ?_
  show lrec (den s r) (fun t tl acc => den (appT (G := FC G) (.var (.s .z)) (.cons (.pair (numT 6) (numT 0)) (.var .z)))
    (Env.cons (t := .list TokT) acc (Env.cons (t := .list TokT) t (Env.cons (t := .list (.list TokT)) tl r))))
    (den (revT ts) r) = _
  rw [den_rev]
  refine (lrec_congr (A := List (Nat × Nat)) (B := List (Nat × Nat)) (den s r) _ (fun t _ acc => gF acc t)
    (fun t tl acc => (den_app _ _ _).trans (app_eq _ _)) _).trans ?_
  exact lrec_foldl gF (den ts r) (den s r)

abbrev MC2 (G : List Ty) : List Ty := .list (.list TokT) :: .list .bool :: .list (.list .bool) :: G

def W2 : Rn G (MC2 G) := w3 (.list (.list TokT)) (.list .bool) (.list (.list .bool))

/-- the restriction tokens for every assignment of a list. -/
def mapRsT (k : Tm G .nat) (toks : Tm G (.list TokT)) (as : Tm G (.list (.list .bool))) : Tm G (.list (.list TokT)) :=
  .listrec as .nil (.cons (rsTkT (ren k W2) (.var (.s .z)) (ren toks W2)) (.var .z))

theorem lrec_mapRs (k : Nat) (toks : List (Nat × Nat)) : forall as : List (List Bool),
    lrec ([] : List (List (Nat × Nat))) (fun a _ acc => rsTk k a toks :: acc) as =
      LibAccFqRounds.mapL (fun a => rsTk k a toks) as
  | [] => rfl
  | a :: as => congrArg (List.cons (rsTk k a toks)) (lrec_mapRs k toks as)

theorem den_mapRsT (k : Tm G .nat) (toks : Tm G (.list TokT)) (as : Tm G (.list (.list .bool))) (r : Env G) :
    den (mapRsT k toks as) r = LibAccFqRounds.mapL (fun a => rsTk (den k r) a (den toks r)) (den as r) := by
  show lrec ([] : List (List (Nat × Nat))) (fun a tl acc => den (.cons (rsTkT (ren k W2) (.var (.s .z)) (ren toks W2)) (.var .z))
    (Env.cons (t := .list (.list TokT)) acc (Env.cons (t := .list .bool) a (Env.cons (t := .list (.list .bool)) tl r))))
    (den as r) = _
  refine (lrec_congr (A := List (List (Nat × Nat))) (B := List Bool) [] _ (fun a _ acc => rsTk (den k r) a (den toks r) :: acc)
    (fun a tl acc => ?_) _).trans (lrec_mapRs _ _ _)
  have ag := agree_w3 (.list (.list TokT)) (.list .bool) (.list (.list .bool)) r acc a tl
  show den (rsTkT (ren k W2) (.var (.s .z)) (ren toks W2)) _ :: acc = _
  rw [den_rsTkT, den_ren k W2 r _ ag, den_ren toks W2 r _ ag]
  rfl

/-- the tokens of orRest k f from the tokens of f. -/
def orRestT (k : Tm G .nat) (toks : Tm G (.list TokT)) : Tm G (.list TokT) :=
  foldTkT (mapRsT k toks (allBitsT k)) (.cons (.pair (numT 3) (numT 0)) .nil)

/-- **the tokens of orRest k f, by a TL term.** -/
theorem den_orRestT (k : Tm G .nat) (toks : Tm G (.list TokT)) (r : Env G) (f : AF) (hf : den toks r = tkA f []) :
    den (orRestT k toks) r = tkA (orRest (den k r) f) [] := by
  refine Eq.trans ?_ (tk_orRest (den k r) f).symm
  refine (den_foldTkT _ _ r).trans ?_
  refine congrArg (fun F : List (List (Nat × Nat)) => foldTk F [((3 : Nat), (0 : Nat))]) ?_
  refine (den_mapRsT k toks (allBitsT k) r).trans ?_
  have e1 : den (allBitsT k) r = LibAccRestrict.allBits (den k r) := den_allBitsT k r
  have e2 : (den toks r : List (Nat × Nat)) = tkA f [] := hf
  exact congr (congrArg LibAccFqRounds.mapL (congrArg (fun T : List (Nat × Nat) => fun a => rsTk (den k r) a T) e2)) e1

end Found.Pnp3040

#print axioms Found.Pnp3040.foldTk_eq
#print axioms Found.Pnp3040.den_foldTkT
#print axioms Found.Pnp3040.lrec_mapRs
#print axioms Found.Pnp3040.den_mapRsT
#print axioms Found.Pnp3040.den_orRestT
