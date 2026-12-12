/-
  lib/PolyNFast.lean — T46 shared library (G1919): a faster normal form for lib/PolyN — sorted merge with fuel (no
  well-founded recursion) and multiplication by scaling and merging, so that kernel evaluation stays shallow.

    mergeP, ev_mergeP        merge of term lists (equal monomials added, zero coefficients deleted)
    scaleT, mulF, powF, toPF, eval_toPF
    identF, identF_sound, nnF, nnF_sound, handelF, handelF_sound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyN

namespace LibPolyNFast
open DetChain LibRing YMChain LibBernCheck LibBernSub LibHandelman LibPolyN

def mergeP : Nat → List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | 0, p, q => addP p q
  | _ + 1, [], q => q
  | _ + 1, t :: p, [] => t :: p
  | f + 1, t :: p, u :: q => match decide (t.2 = u.2) with
    | true => match decide (t.1 + u.1 = 0) with
      | true => mergeP f p q
      | false => (t.1 + u.1, t.2) :: mergeP f p q
    | false => match ltM t.2 u.2 with
      | true => t :: mergeP f p (u :: q)
      | false => u :: mergeP f (t :: p) q

def mrg (p q : List (Int × List Nat)) : List (Int × List Nat) := mergeP (p.length + q.length) p q

def scaleT (t : Int × List Nat) : List (Int × List Nat) → List (Int × List Nat)
  | [] => []
  | u :: us => (t.1 * u.1, addExp t.2 u.2) :: scaleT t us

def mulF : List (Int × List Nat) → List (Int × List Nat) → List (Int × List Nat)
  | [], _ => []
  | t :: p, q => mrg (scaleT t q) (mulF p q)

def powF (p : List (Int × List Nat)) : Nat → List (Int × List Nat)
  | 0 => [(1, [])]
  | k + 1 => mulF (powF p k) p

def toPF : PEN → List (Int × List Nat)
  | .c n => insT (n, []) []
  | .v i => [(1, unitE i)]
  | .add a b => mrg (toPF a) (toPF b)
  | .mul a b => mulF (toPF a) (toPF b)
  | .neg a => negP (toPF a)
  | .pow a k => powF (toPF a) k

def identF (e1 e2 : PEN) : Bool := isNil (toPF (.add e1 (.neg e2)))
def nnF (e : PEN) : Bool := nnCoef (toPF e)
def handelF (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat)) : Bool := nnF (.add P (.neg (handelEN gs ts)))

section
variable {R : Type} (K : CRing R)

theorem ev_mergeP (env : List R) : ∀ (f : Nat) (p q : List (Int × List Nat)),
    evP K env (mergeP f p q) = K.add (evP K env p) (evP K env q)
  | 0, p, q => ev_addP K env p q
  | _ + 1, [], q => by show evP K env q = K.add K.zero _; generalize evP K env q = Q; lib_ring
  | _ + 1, t :: p, [] => by
    show evP K env (t :: p) = K.add (evP K env (t :: p)) K.zero; generalize evP K env (t :: p) = Q; lib_ring
  | f + 1, t :: p, u :: q => by
    show evP K env (match decide (t.2 = u.2) with
      | true => match decide (t.1 + u.1 = 0) with
        | true => mergeP f p q
        | false => (t.1 + u.1, t.2) :: mergeP f p q
      | false => match ltM t.2 u.2 with
        | true => t :: mergeP f p (u :: q)
        | false => u :: mergeP f (t :: p) q) = _
    cases h : decide (t.2 = u.2) with
    | true =>
      have he : t.2 = u.2 := of_decide_eq_true h
      have hs : K.add (K.add (K.mul (castZ K t.1) (evM K env t.2)) (evP K env p)) (K.add (K.mul (castZ K u.1) (evM K env u.2)) (evP K env q))
          = K.add (K.mul (castZ K (t.1 + u.1)) (evM K env t.2)) (K.add (evP K env p) (evP K env q)) := by
        rw [LibCastZ.castZ_add, ← he]; generalize castZ K t.1 = A; generalize castZ K u.1 = B; generalize evM K env t.2 = M
        generalize evP K env p = P; generalize evP K env q = Q; lib_ring
      show _ = K.add (K.add (K.mul (castZ K t.1) (evM K env t.2)) (evP K env p)) (K.add (K.mul (castZ K u.1) (evM K env u.2)) (evP K env q))
      rw [hs]
      cases h2 : decide (t.1 + u.1 = 0) with
      | true =>
        have h0 : t.1 + u.1 = 0 := of_decide_eq_true h2
        show evP K env (mergeP f p q) = _
        rw [ev_mergeP env f p q, h0]
        show _ = K.add (K.mul K.zero _) _; generalize evM K env t.2 = M; generalize evP K env p = P; generalize evP K env q = Q; lib_ring
      | false =>
        show K.add (K.mul (castZ K (t.1 + u.1)) (evM K env t.2)) (evP K env (mergeP f p q)) = _
        rw [ev_mergeP env f p q]
    | false =>
      cases h3 : ltM t.2 u.2 with
      | true =>
        show K.add (evT K env t) (evP K env (mergeP f p (u :: q))) = K.add (K.add (evT K env t) (evP K env p)) (evP K env (u :: q))
        rw [ev_mergeP env f p (u :: q)]
        generalize evT K env t = A; generalize evP K env p = P; generalize evP K env (u :: q) = Q; lib_ring
      | false =>
        show K.add (evT K env u) (evP K env (mergeP f (t :: p) q)) = K.add (evP K env (t :: p)) (K.add (evT K env u) (evP K env q))
        rw [ev_mergeP env f (t :: p) q]
        generalize evT K env u = A; generalize evP K env (t :: p) = P; generalize evP K env q = Q; lib_ring

theorem ev_mrg (env : List R) (p q : List (Int × List Nat)) : evP K env (mrg p q) = K.add (evP K env p) (evP K env q) :=
  ev_mergeP K env _ p q

theorem ev_scaleT (env : List R) (t : Int × List Nat) : ∀ q, evP K env (scaleT t q) = K.mul (evT K env t) (evP K env q)
  | [] => by show K.zero = K.mul _ K.zero; generalize evT K env t = T; lib_ring
  | u :: us => by
    show K.add (K.mul (castZ K (t.1 * u.1)) (evM K env (addExp t.2 u.2))) (evP K env (scaleT t us))
      = K.mul (K.mul (castZ K t.1) (evM K env t.2)) (K.add (K.mul (castZ K u.1) (evM K env u.2)) (evP K env us))
    rw [LibCastZ.castZ_mul, evM_addExp, ev_scaleT env t us]
    show K.add _ (K.mul (K.mul (castZ K t.1) (evM K env t.2)) (evP K env us)) = _
    generalize castZ K t.1 = A; generalize castZ K u.1 = B; generalize evM K env t.2 = M; generalize evM K env u.2 = N
    generalize evP K env us = Q; lib_ring

theorem ev_mulF (env : List R) : ∀ p q, evP K env (mulF p q) = K.mul (evP K env p) (evP K env q)
  | [], _ => by show K.zero = K.mul K.zero _; lib_ring
  | t :: p, q => by
    show evP K env (mrg (scaleT t q) (mulF p q)) = K.mul (K.add (evT K env t) (evP K env p)) (evP K env q)
    rw [ev_mrg, ev_scaleT, ev_mulF env p q]
    generalize evT K env t = A; generalize evP K env p = B; generalize evP K env q = Q; lib_ring

theorem ev_powF (env : List R) (p : List (Int × List Nat)) : ∀ k, evP K env (powF p k) = pw K (evP K env p) k
  | 0 => ev_powP K env p 0
  | k + 1 => by
    show evP K env (mulF (powF p k) p) = K.mul (pw K (evP K env p) k) (evP K env p)
    rw [ev_mulF, ev_powF env p k]

/-- **The fast normal form is correct.** -/
theorem eval_toPF (env : List R) : ∀ e : PEN, evalEN K env e = evP K env (toPF e)
  | .c n => eval_toP K env (.c n)
  | .v i => eval_toP K env (.v i)
  | .add a b => by
    show K.add (evalEN K env a) (evalEN K env b) = evP K env (mrg (toPF a) (toPF b))
    rw [ev_mrg, eval_toPF env a, eval_toPF env b]
  | .mul a b => by
    show K.mul (evalEN K env a) (evalEN K env b) = evP K env (mulF (toPF a) (toPF b))
    rw [ev_mulF, eval_toPF env a, eval_toPF env b]
  | .neg a => by
    show K.neg (evalEN K env a) = evP K env (negP (toPF a))
    rw [ev_negP, eval_toPF env a]
  | .pow a k => by
    show pw K (evalEN K env a) k = evP K env (powF (toPF a) k)
    rw [ev_powF, eval_toPF env a]

theorem identF_sound (e1 e2 : PEN) (h : identF e1 e2 = true) (env : List R) : evalEN K env e1 = evalEN K env e2 := by
  have h0 : evalEN K env (.add e1 (.neg e2)) = K.zero := by
    rw [eval_toPF]
    cases hp : toPF (.add e1 (.neg e2)) with
    | nil => rfl
    | cons t p =>
      have h' : isNil (toPF (.add e1 (.neg e2))) = true := h
      rw [hp] at h'; exact Bool.noConfusion h'
  have h1 : K.add (evalEN K env e1) (K.neg (evalEN K env e2)) = K.zero := h0
  have h2 : evalEN K env e1 = K.add (K.add (evalEN K env e1) (K.neg (evalEN K env e2))) (evalEN K env e2) := by
    generalize evalEN K env e1 = A; generalize evalEN K env e2 = B; lib_ring
  rw [h2, h1]; generalize evalEN K env e2 = B; lib_ring

variable (O : ORing K)

theorem nnF_sound (e : PEN) (h : nnF e = true) (env : List R) (henv : EnvNN K O env) : O.le K.zero (evalEN K env e) := by
  rw [eval_toPF]; exact evP_nn K O env henv _ h

theorem handelF_sound (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat)) (h : handelF P gs ts = true) (env : List R)
    (henv : EnvNN K O env) (hg : GensNNN K O env gs) : O.le K.zero (evalEN K env P) :=
  split_nn K O _ _ (nnF_sound K O _ h env henv) (handelEN_nn K O env gs hg ts)

end

end LibPolyNFast

#print axioms LibPolyNFast.ev_mergeP
#print axioms LibPolyNFast.ev_mrg
#print axioms LibPolyNFast.ev_scaleT
#print axioms LibPolyNFast.ev_mulF
#print axioms LibPolyNFast.ev_powF
#print axioms LibPolyNFast.eval_toPF
#print axioms LibPolyNFast.identF_sound
#print axioms LibPolyNFast.nnF_sound
#print axioms LibPolyNFast.handelF_sound
