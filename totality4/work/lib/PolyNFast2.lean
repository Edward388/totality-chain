/-
  lib/PolyNFast2.lean — T46 shared library: a normal form with shallow nesting for large certificates — balanced
  multiplication (the left factor is halved recursively, with fuel) and powers by repeated squaring (structural halving
  `half`, no Nat division lemmas). Use it in place of LibPolyNFast for certificates with hundreds of monomials.

    tk, dr, ev_tk_dr, mulB, ev_mulB, half, pw_half, sqPowF, ev_sqPowF, toPG, eval_toPG
    identG, identG_sound, nnG, nnG_sound, handelG, handelG_sound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyNFast

namespace LibPolyNFast2
open DetChain LibRing YMChain LibBernCheck LibBernSub LibHandelman LibPolyN LibPolyNFast

def tk {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: as => a :: tk n as

def dr {α : Type} : Nat → List α → List α
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, _ :: as => dr n as

def half : Nat → Nat × Bool
  | 0 => (0, false)
  | 1 => (0, true)
  | n + 2 => ((half n).1 + 1, (half n).2)

def mulB : Nat → List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | 0, p, q => mulF p q
  | _ + 1, [], _ => []
  | _ + 1, [t], q => scaleT t q
  | f + 1, t :: u :: p, q =>
    mrg (mulB f (tk ((half (p.length + 2)).1) (t :: u :: p)) q) (mulB f (dr ((half (p.length + 2)).1) (t :: u :: p)) q)

def mulG (p q : List (Int × List Nat)) : List (Int × List Nat) := mulB 64 p q

def sqPowF : Nat → List (Int × List Nat) → Nat → List (Int × List Nat)
  | 0, p, k => powF p k
  | _ + 1, _, 0 => [(1, [])]
  | f + 1, p, k + 1 =>
    match (half (k + 1)).2 with
    | true => mulG (mulG (sqPowF f p (half (k + 1)).1) (sqPowF f p (half (k + 1)).1)) p
    | false => mulG (sqPowF f p (half (k + 1)).1) (sqPowF f p (half (k + 1)).1)

def toPG : PEN → List (Int × List Nat)
  | .c n => insT (n, []) []
  | .v i => [(1, unitE i)]
  | .add a b => mrg (toPG a) (toPG b)
  | .mul a b => mulG (toPG a) (toPG b)
  | .neg a => negP (toPG a)
  | .pow a k => sqPowF 64 (toPG a) k

def identG (e1 e2 : PEN) : Bool := isNil (toPG (.add e1 (.neg e2)))
def nnG (e : PEN) : Bool := nnCoef (toPG e)
def handelG (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat)) : Bool := nnG (.add P (.neg (handelEN gs ts)))

section
variable {R : Type} (K : CRing R)

theorem ev_tk_dr (env : List R) : ∀ (n : Nat) (l : List (Int × List Nat)),
    K.add (evP K env (tk n l)) (evP K env (dr n l)) = evP K env l
  | 0, l => by show K.add K.zero (evP K env l) = _; generalize evP K env l = E; lib_ring
  | _ + 1, [] => by show K.add K.zero K.zero = K.zero; lib_ring
  | n + 1, a :: as => by
    show K.add (K.add (evT K env a) (evP K env (tk n as))) (evP K env (dr n as)) = K.add (evT K env a) (evP K env as)
    rw [← ev_tk_dr env n as]
    generalize evT K env a = A; generalize evP K env (tk n as) = B; generalize evP K env (dr n as) = C; lib_ring

theorem ev_mulB (env : List R) : ∀ (f : Nat) (p q : List (Int × List Nat)), evP K env (mulB f p q) = K.mul (evP K env p) (evP K env q)
  | 0, p, q => ev_mulF K env p q
  | _ + 1, [], _ => by show K.zero = K.mul K.zero _; lib_ring
  | _ + 1, [t], q => by
    show evP K env (scaleT t q) = K.mul (K.add (evT K env t) K.zero) (evP K env q)
    rw [ev_scaleT]; generalize evT K env t = T; generalize evP K env q = Q; lib_ring
  | f + 1, t :: u :: p, q => by
    show evP K env (mrg (mulB f (tk ((half (p.length + 2)).1) (t :: u :: p)) q) (mulB f (dr ((half (p.length + 2)).1) (t :: u :: p)) q)) = _
    rw [ev_mrg, ev_mulB env f, ev_mulB env f, ← ev_tk_dr K env ((half (p.length + 2)).1) (t :: u :: p)]
    generalize evP K env (tk _ _) = A; generalize evP K env (dr _ _) = B; generalize evP K env q = Q; lib_ring

theorem ev_mulG (env : List R) (p q : List (Int × List Nat)) : evP K env (mulG p q) = K.mul (evP K env p) (evP K env q) :=
  ev_mulB K env 64 p q

theorem pw_half (x : R) : ∀ n : Nat, pw K x n =
    K.mul (K.mul (pw K x (half n).1) (pw K x (half n).1)) (match (half n).2 with | true => x | false => K.one)
  | 0 => by show K.one = K.mul (K.mul K.one K.one) K.one; lib_ring
  | 1 => by show K.mul K.one x = K.mul (K.mul K.one K.one) x; lib_ring
  | n + 2 => by
    show K.mul (K.mul (pw K x n) x) x = K.mul (K.mul (K.mul (pw K x (half n).1) x) (K.mul (pw K x (half n).1) x))
      (match (half n).2 with | true => x | false => K.one)
    rw [pw_half x n]
    generalize pw K x (half n).1 = P
    cases (half n).2 with
    | true => show K.mul (K.mul (K.mul (K.mul P P) x) x) x = K.mul (K.mul (K.mul P x) (K.mul P x)) x; lib_ring
    | false => show K.mul (K.mul (K.mul (K.mul P P) K.one) x) x = K.mul (K.mul (K.mul P x) (K.mul P x)) K.one; lib_ring

theorem ev_sqPowF (env : List R) : ∀ (f : Nat) (p : List (Int × List Nat)) (k : Nat), evP K env (sqPowF f p k) = pw K (evP K env p) k
  | 0, p, k => ev_powF K env p k
  | _ + 1, p, 0 => ev_powP K env p 0
  | f + 1, p, k + 1 => by
    rw [pw_half K (evP K env p) (k + 1)]
    show evP K env (match (half (k + 1)).2 with
      | true => mulG (mulG (sqPowF f p (half (k + 1)).1) (sqPowF f p (half (k + 1)).1)) p
      | false => mulG (sqPowF f p (half (k + 1)).1) (sqPowF f p (half (k + 1)).1)) = _
    cases (half (k + 1)).2 with
    | true =>
      show evP K env (mulG (mulG (sqPowF f p (half (k + 1)).1) (sqPowF f p (half (k + 1)).1)) p) = _
      rw [ev_mulG, ev_mulG, ev_sqPowF env f p]
    | false =>
      show evP K env (mulG (sqPowF f p (half (k + 1)).1) (sqPowF f p (half (k + 1)).1)) = _
      rw [ev_mulG, ev_sqPowF env f p]
      show _ = K.mul _ K.one; generalize pw K (evP K env p) (half (k + 1)).1 = P; lib_ring

/-- **The shallow normal form is correct.** -/
theorem eval_toPG (env : List R) : ∀ e : PEN, evalEN K env e = evP K env (toPG e)
  | .c n => eval_toP K env (.c n)
  | .v i => eval_toP K env (.v i)
  | .add a b => by
    show K.add (evalEN K env a) (evalEN K env b) = evP K env (mrg (toPG a) (toPG b))
    rw [ev_mrg, eval_toPG env a, eval_toPG env b]
  | .mul a b => by
    show K.mul (evalEN K env a) (evalEN K env b) = evP K env (mulG (toPG a) (toPG b))
    rw [ev_mulG, eval_toPG env a, eval_toPG env b]
  | .neg a => by
    show K.neg (evalEN K env a) = evP K env (negP (toPG a))
    rw [ev_negP, eval_toPG env a]
  | .pow a k => by
    show pw K (evalEN K env a) k = evP K env (sqPowF 64 (toPG a) k)
    rw [ev_sqPowF, eval_toPG env a]

theorem identG_sound (e1 e2 : PEN) (h : identG e1 e2 = true) (env : List R) : evalEN K env e1 = evalEN K env e2 := by
  have h0 : evalEN K env (.add e1 (.neg e2)) = K.zero := by
    rw [eval_toPG]
    cases hp : toPG (.add e1 (.neg e2)) with
    | nil => rfl
    | cons t p =>
      have h' : isNil (toPG (.add e1 (.neg e2))) = true := h
      rw [hp] at h'; exact Bool.noConfusion h'
  have h1 : K.add (evalEN K env e1) (K.neg (evalEN K env e2)) = K.zero := h0
  have h2 : evalEN K env e1 = K.add (K.add (evalEN K env e1) (K.neg (evalEN K env e2))) (evalEN K env e2) := by
    generalize evalEN K env e1 = A; generalize evalEN K env e2 = B; lib_ring
  rw [h2, h1]; generalize evalEN K env e2 = B; lib_ring

variable (O : ORing K)

theorem nnG_sound (e : PEN) (h : nnG e = true) (env : List R) (henv : EnvNN K O env) : O.le K.zero (evalEN K env e) := by
  rw [eval_toPG]; exact evP_nn K O env henv _ h

theorem handelG_sound (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat)) (h : handelG P gs ts = true) (env : List R)
    (henv : EnvNN K O env) (hg : GensNNN K O env gs) : O.le K.zero (evalEN K env P) :=
  split_nn K O _ _ (nnG_sound K O _ h env henv) (handelEN_nn K O env gs hg ts)

end

/-- (1 + x0 + x1 + x2)^8 has nonnegative coefficients (165 monomials; (…)^16 with 969 monomials also passes on the Mac
    in under a minute, where the merge form of LibPolyNFast reaches the kernel recursion limit at (…)^20). -/
theorem pow8_nn : nnG (.pow (.add (.add (.add (.c 1) (.v 0)) (.v 1)) (.v 2)) 8) = true := by decide +kernel

end LibPolyNFast2

#print axioms LibPolyNFast2.ev_tk_dr
#print axioms LibPolyNFast2.ev_mulB
#print axioms LibPolyNFast2.pw_half
#print axioms LibPolyNFast2.ev_sqPowF
#print axioms LibPolyNFast2.eval_toPG
#print axioms LibPolyNFast2.identG_sound
#print axioms LibPolyNFast2.nnG_sound
#print axioms LibPolyNFast2.handelG_sound
#print axioms LibPolyNFast2.pow8_nn

#print axioms LibPolyNFast2.ev_mulG
