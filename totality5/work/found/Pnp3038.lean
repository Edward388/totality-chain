/-
  T330 piece 3038. found/Pnp3038 -- chain 3, step C3-7 s4 (TLA8b): the restriction tokens rsTk k a as a TL term.
  One step reads a token (tag, arg): for a variable token (tag 0) with arg < k it puts the two tokens of the constant
  nthB a arg (an empty list token and an AND or OR token), for arg >= k the variable token (0, arg - k); any other token
  is copied (den_stepRs). The list recursion over the tokens with this step is rsTkT, and its meaning is rsTk of
  Pnp3034 (den_rsTkT), with k and a given by terms of the outer context.
    * stepRs, den_stepRs, rsTkT, lrec_rs, den_rsTkT.
  CIC dependence: none.
-/
import found.Pnp3036
namespace Found.Pnp3038
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (beqT bltT subT den_beq den_blt den_sub)
open Found.Pnp2987 (Rn ren den_ren lrec_congr)
open Found.Pnp2988 (w3 agree_w3)
open Found.Pnp3025 (TokT)
open Found.Pnp3029 (numT)
open Found.Pnp3032 (appL)
open Found.Pnp3034 (tokRs rsTk)
open Found.Pnp3036 (nthBT den_nthBT)
open LibAccLayerC (nthB)

variable {G : List Ty}

abbrev RC (G : List Ty) : List Ty := .list TokT :: TokT :: .list TokT :: G

def accV : Tm (RC G) (.list TokT) := .var .z
def tokV : Tm (RC G) TokT := .var (.s .z)

/-- one step of the restriction on tokens. -/
def stepRs (kk : Tm (RC G) .nat) (aa : Tm (RC G) (.list .bool)) : Tm (RC G) (.list TokT) :=
  .ite (beqT (.fst tokV) (numT 0))
    (.ite (bltT (.snd tokV) kk)
      (.cons (.pair (numT 5) (numT 0)) (.cons (.pair (.ite (nthBT aa (.snd tokV)) (numT 2) (numT 3)) (numT 0)) accV))
      (.cons (.pair (numT 0) (subT (.snd tokV) kk)) accV))
    (.cons tokV accV)

theorem den_stepRs (kk : Tm (RC G) .nat) (aa : Tm (RC G) (.list .bool)) (E : Env (RC G)) (t : Nat × Nat)
    (acc : List (Nat × Nat)) (k : Nat) (a : List Bool) (ht : den tokV E = t) (hacc : den accV E = acc)
    (hk : den kk E = k) (ha : den aa E = a) : den (stepRs kk aa) E = appL (tokRs k a t) acc := by
  have dt : den (stepRs kk aa) E =
      bite (bite (((5 : Nat), (0 : Nat)) :: (bite (2 : Nat) 3 (nthB a (den tokV E).2), (0 : Nat)) :: den accV E)
        (((0 : Nat), Nat.sub (den tokV E).2 k) :: den accV E) (Nat.blt (den tokV E).2 k))
        (den tokV E :: den accV E) (Nat.beq (den tokV E).1 0) := by
    show bite (bite (((5 : Nat), (0 : Nat)) :: (bite (2 : Nat) 3 (den (nthBT aa (.snd tokV)) E), (0 : Nat)) :: den accV E)
        (((0 : Nat), den (subT (.snd tokV) kk) E) :: den accV E) (den (bltT (.snd tokV) kk) E))
        (den tokV E :: den accV E) (den (beqT (.fst tokV) (numT 0)) E) = _
    rw [den_nthBT, den_sub, den_blt, den_beq, hk, ha]
    rfl
  rw [dt, ht, hacc]
  match t with
  | (0, x) =>
    show bite (bite (((5 : Nat), (0 : Nat)) :: (bite (2 : Nat) 3 (nthB a x), (0 : Nat)) :: acc)
        (((0 : Nat), Nat.sub x k) :: acc) (Nat.blt x k)) (((0 : Nat), x) :: acc) true =
      appL (cond (Nat.blt x k) [((5 : Nat), (0 : Nat)), (cond (nthB a x) 2 3, (0 : Nat))] [((0 : Nat), x - k)]) acc
    generalize Nat.blt x k = b
    cases b with
    | false => rfl
    | true =>
      generalize nthB a x = c
      cases c <;> rfl
  | (_ + 1, _) => rfl

def W : Rn G (RC G) := w3 (.list TokT) TokT (.list TokT)

/-- the restriction tokens of toks. -/
def rsTkT (k : Tm G .nat) (a : Tm G (.list .bool)) (toks : Tm G (.list TokT)) : Tm G (.list TokT) :=
  .listrec toks .nil (stepRs (ren k W) (ren a W))

theorem lrec_rs (k : Nat) (a : List Bool) : forall l : List (Nat × Nat),
    lrec ([] : List (Nat × Nat)) (fun t _ acc => appL (tokRs k a t) acc) l = rsTk k a l
  | [] => rfl
  | t :: l => congrArg (appL (tokRs k a t)) (lrec_rs k a l)

/-- **the restriction tokens as a TL term.** -/
theorem den_rsTkT (k : Tm G .nat) (a : Tm G (.list .bool)) (toks : Tm G (.list TokT)) (r : Env G) :
    den (rsTkT k a toks) r = rsTk (den k r) (den a r) (den toks r) := by
  show lrec ([] : List (Nat × Nat)) (fun t tl acc => den (stepRs (ren k W) (ren a W))
    (Env.cons (t := .list TokT) acc (Env.cons (t := TokT) t (Env.cons (t := .list TokT) tl r)))) (den toks r) = _
  refine (lrec_congr (A := List (Nat × Nat)) (B := Nat × Nat) [] _ (fun t _ acc => appL (tokRs (den k r) (den a r) t) acc)
    (fun t tl acc => den_stepRs _ _ _ t acc (den k r) (den a r) rfl rfl
      (den_ren k W r _ (agree_w3 (.list TokT) TokT (.list TokT) r acc t tl)) (den_ren a W r _ (agree_w3 (.list TokT) TokT (.list TokT) r acc t tl))) _).trans ?_
  exact lrec_rs _ _ _

end Found.Pnp3038

#print axioms Found.Pnp3038.den_stepRs
#print axioms Found.Pnp3038.lrec_rs
#print axioms Found.Pnp3038.den_rsTkT
