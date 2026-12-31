/-
  T330 piece 3349. found/Pnp3349 -- chain 3, step 18t-11h-19a: from tokens back to the bit code of a formula.
  The transforms of the satisfiability decider (the cut tr n, wrapA, orRest k) were written on postfix tokens
  (Pnp3032, Pnp3040), while the terms that build window 4's table (Pnp3336-3348) read the bit code encA f [].
  encOps is the algebra whose value of a formula is its bit code: a variable i is false false 1^i 0 (unT, a natural
  recursion; den_unT), a negation, AND, OR and MOD gate put their tags in front, a list is the codes of its entries
  each after true, ended by false (sem_encA, using encA_app of Pnp2299 and unA_app of Pnp2943). So encTk toks, the
  token fold of encOps, turns the tokens of f into encA f [] (den_encTk).
    * unT, den_unT, encOps, den_opMod, den_opCons, sem_encA, sem_encL, encTk, den_encTk.
  CIC dependence: none.
-/
import found.Pnp3031
import found.Pnp3025
import found.Pnp2299
import found.Pnp2943
namespace Found.Pnp3349
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2989 (appT den_app hdT den_hd)
open Found.Pnp3025 (Ops alOf runT den_runT TokT)
open Found.Pnp3023 (semA semL run_tkA tkA)
open Found.Pnp815 (AF AFL)
open Found.Pnp760 (unA)
open Found.Pnp821 (encA encAL)

variable {G : List Ty}

/-- the unary code 1^i 0 of a natural number. -/
def unT (n : Tm G .nat) : Tm G (.list .bool) := .natrec n (.cons .ff .nil) (.cons .tt (.var .z))

theorem nrec_un : forall i : Nat, nrec [false] (fun _ acc => true :: acc) i = unA i []
  | 0 => rfl
  | i + 1 => congrArg (List.cons true) (nrec_un i)

theorem den_unT (n : Tm G .nat) (r : Env G) : den (unT n) r = unA (den n r) [] := nrec_un (den n r)

/-- the algebra whose value of a formula is its bit code. -/
def encOps : Ops G (.list .bool) :=
  { opVar := .cons .ff (.cons .ff (unT (.var .z))),
    opNeg := .cons .ff (.cons .tt (.var .z)),
    opAnd := .cons .tt (.cons .ff (.cons .ff (.var .z))),
    opOr := .cons .tt (.cons .ff (.cons .tt (.var .z))),
    opMod := .cons .tt (.cons .tt (appT (unT (.var (.s .z))) (.var .z))),
    opNil := .cons .ff .nil,
    opCons := .cons .tt (appT (.var .z) (.var (.s .z))),
    opDflt := .nil }

theorem den_opMod (r : Env G) (m : Nat) (v : List Bool) :
    den (encOps (G := G)).opMod (Env.cons v (Env.cons (t := .nat) m r)) = true :: true :: unA m v := by
  show true :: true :: den (appT (unT (.var (.s .z))) (.var .z)) (Env.cons v (Env.cons (t := .nat) m r)) = _
  rw [den_app, den_unT]
  exact congrArg (fun y => true :: true :: y) (Found.Pnp2943.unA_app m [] v)

theorem den_opCons (r : Env G) (a b : List Bool) :
    den (encOps (G := G)).opCons (Env.cons (t := .list .bool) a (Env.cons (t := .list .bool) b r)) = true :: (a ++ b) := by
  show true :: den (appT (.var .z) (.var (.s .z))) (Env.cons (t := .list .bool) a (Env.cons (t := .list .bool) b r)) = _
  rw [den_app]
  rfl

section
variable (r : Env G)

mutual
/-- **the value of a formula under encOps is its bit code.** -/
theorem sem_encA : forall f : AF, semA (alOf (encOps (G := G)) r) f = encA f []
  | .var i => congrArg (fun y => false :: false :: y) (den_unT (.var .z) (Env.cons (t := .nat) i r))
  | .neg f => congrArg (fun v => den (encOps (G := G)).opNeg (Env.cons v r)) (sem_encA f)
  | .andG l => congrArg (fun v => den (encOps (G := G)).opAnd (Env.cons v r)) (sem_encL l)
  | .orG l => congrArg (fun v => den (encOps (G := G)).opOr (Env.cons v r)) (sem_encL l)
  | .modG m l => (congrArg (fun v => den (encOps (G := G)).opMod (Env.cons v (Env.cons (t := .nat) m r))) (sem_encL l)).trans
      (den_opMod r m (encAL l []))
theorem sem_encL : forall l : AFL, semL (alOf (encOps (G := G)) r) l = encAL l []
  | .nil => rfl
  | .cons f l => (congr (congrArg (fun a b => den (encOps (G := G)).opCons (Env.cons a (Env.cons b r))) (sem_encA f)) (sem_encL l)).trans
      ((den_opCons r (encA f []) (encAL l [])).trans (congrArg (List.cons true) (Found.Pnp2299.encA_app f (encAL l [])).symm))
end
end

/-- the bit code from the tokens. -/
def encTk (toks : Tm G (.list TokT)) : Tm G (.list .bool) := hdT .nil (runT encOps toks .nil)

/-- **the tokens of f give the bit code of f.** -/
theorem den_encTk (toks : Tm G (.list TokT)) (r : Env G) (f : AF) (ht : den toks r = tkA f []) :
    den (encTk toks) r = encA f [] := by
  rw [encTk, den_hd, den_runT, ht]
  refine (congrArg (fun L : List (List Bool) => lcase (den (Tm.nil (G := G) (t := .bool)) r) (fun x _ => x) L)
    (run_tkA (alOf (encOps (G := G)) r) f [] [])).trans ?_
  exact sem_encA r f

end Found.Pnp3349

#print axioms Found.Pnp3349.nrec_un
#print axioms Found.Pnp3349.den_unT
#print axioms Found.Pnp3349.den_opMod
#print axioms Found.Pnp3349.den_opCons
#print axioms Found.Pnp3349.sem_encA
#print axioms Found.Pnp3349.sem_encL
#print axioms Found.Pnp3349.den_encTk
