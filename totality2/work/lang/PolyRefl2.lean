/-
  lang/PolyRefl2 — reflective polynomial identities, part 2 (normal form). Monomials are trimmed of trailing zero
  exponents (trim, evalMono_trim), compared by Bool functions on exponent lists (nbeq, nblt, mbeq, mlt; no decidability
  instances), and polynomials are merge-sorted with equal monomials combined, using a fuel argument so that every
  recursion is structural (merge, split, msort). Every step keeps the value:
      evalNP (merge f p q) = evalNP p + evalNP q,  evalNP (msort f p) = evalNP p,  evalNP (norm p) = evalNP p
  (evalNP_merge, evalNP_split, evalNP_msort, eval_norm), hence
      norm p = norm q  ⇒  evalNP p = evalNP q                                                  (eq_of_norm)
  where norm p is concrete data that rfl can compare.
    nbeq, nbeq_eq, nblt, mbeq, mbeq_eq, mlt, cons0, trim, evalMono_cons0, evalMono_trim, trimP, evalNP_trimP, merge,
    evalNP_merge, split, evalNP_split, msort, evalNP_msort, norm, eval_norm, eq_of_norm
  Lean 4 core plus lang/PolyRefl1; proofs by hand, no axioms.
-/
import lang.PolyRefl1

namespace PolyRefl2

open DetChain LibRing PolyRefl1

def nbeq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => nbeq a b

theorem nbeq_eq : ∀ a b : Nat, nbeq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (nbeq_eq a b h)

def nblt : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => nblt a b

def mbeq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: s, b :: t => and (nbeq a b) (mbeq s t)

theorem mbeq_eq : ∀ s t : List Nat, mbeq s t = true → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: s, b :: t, h => by
    have h' : and (nbeq a b) (mbeq s t) = true := h
    cases ha : nbeq a b with
    | false => rw [ha] at h'; exact Bool.noConfusion h'
    | true =>
      rw [ha] at h'
      rw [nbeq_eq a b ha, mbeq_eq s t h']

def mlt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => or (nblt a b) (and (nbeq a b) (mlt s t))

def cons0 : Nat → List Nat → List Nat
  | 0, [] => []
  | 0, a :: t => 0 :: a :: t
  | e + 1, t => (e + 1) :: t

def trim : List Nat → List Nat
  | [] => []
  | e :: es => cons0 e (trim es)

section
variable {R : Type} (K : CRing R)

theorem evalMono_cons0 (env : Nat → R) (i : Nat) : ∀ (e : Nat) (t : List Nat),
    evalMono K env i (cons0 e t) = evalMono K env i (e :: t)
  | 0, [] => by
    show K.one = K.mul K.one K.one
    lib_ring
  | 0, _ :: _ => rfl
  | _ + 1, _ => rfl

theorem evalMono_trim (env : Nat → R) : ∀ (i : Nat) (m : List Nat), evalMono K env i (trim m) = evalMono K env i m
  | _, [] => rfl
  | i, e :: es => by
    show evalMono K env i (cons0 e (trim es)) = K.mul (PolyRefl1.pw K (env i) e) (evalMono K env (i + 1) es)
    rw [evalMono_cons0 K env i e (trim es)]
    show K.mul (PolyRefl1.pw K (env i) e) (evalMono K env (i + 1) (trim es)) = _
    rw [evalMono_trim env (i + 1) es]

end

/-- trim every monomial and drop zero coefficients. -/
def trimP : List (Nat × List Nat) → List (Nat × List Nat)
  | [] => []
  | (0, _) :: p => trimP p
  | (c + 1, m) :: p => (c + 1, trim m) :: trimP p

/-- merge two sorted lists, adding coefficients of equal monomials (fuel f). -/
def merge : Nat → List (Nat × List Nat) → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, (c, m) :: p, [] => (c, m) :: p
  | f + 1, (c, m) :: p, (c', m') :: q =>
    cond (mbeq m m') ((c + c', m) :: merge f p q)
      (cond (mlt m m') ((c, m) :: merge f p ((c', m') :: q)) ((c', m') :: merge f ((c, m) :: p) q))

/-- split into alternate elements. -/
def split : List (Nat × List Nat) → List (Nat × List Nat) × List (Nat × List Nat)
  | [] => ([], [])
  | x :: l => ((split l).2, x :: (split l).1)

/-- merge sort with fuel. -/
def msort : Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, p => p
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | f + 1, x :: y :: l =>
    merge (List.length (x :: y :: l)) (msort f (split (x :: y :: l)).1) (msort f (split (x :: y :: l)).2)

/-- the normal form (fuel: the length suffices for a sorted result). -/
def norm (p : List (Nat × List Nat)) : List (Nat × List Nat) :=
  msort (List.length p) (trimP p)

section
variable {R : Type} (K : CRing R)

theorem evalNP_trimP (env : Nat → R) : ∀ p : List (Nat × List Nat), evalNP K env (trimP p) = evalNP K env p
  | [] => rfl
  | (0, m) :: p => by
    show evalNP K env (trimP p) = K.add (K.mul K.zero (evalMono K env 0 m)) (evalNP K env p)
    rw [evalNP_trimP env p]
    lib_ring
  | (c + 1, m) :: p => by
    show K.add (K.mul (ofN K (c + 1)) (evalMono K env 0 (trim m))) (evalNP K env (trimP p))
      = K.add (K.mul (ofN K (c + 1)) (evalMono K env 0 m)) (evalNP K env p)
    rw [evalMono_trim K env 0 m, evalNP_trimP env p]

theorem evalNP_merge (env : Nat → R) : ∀ (f : Nat) (p q : List (Nat × List Nat)),
    evalNP K env (merge f p q) = K.add (evalNP K env p) (evalNP K env q)
  | 0, p, q => evalNP_append K env p q
  | _ + 1, [], q => by
    show evalNP K env q = K.add K.zero (evalNP K env q)
    lib_ring
  | _ + 1, (c, m) :: p, [] => by
    show evalNP K env ((c, m) :: p) = K.add (evalNP K env ((c, m) :: p)) K.zero
    lib_ring
  | f + 1, (c, m) :: p, (c', m') :: q => by
    show evalNP K env (cond (mbeq m m') ((c + c', m) :: merge f p q)
      (cond (mlt m m') ((c, m) :: merge f p ((c', m') :: q)) ((c', m') :: merge f ((c, m) :: p) q)))
      = K.add (K.add (K.mul (ofN K c) (evalMono K env 0 m)) (evalNP K env p))
          (K.add (K.mul (ofN K c') (evalMono K env 0 m')) (evalNP K env q))
    cases hb : mbeq m m' with
    | true =>
      have e := mbeq_eq m m' hb
      show K.add (K.mul (ofN K (c + c')) (evalMono K env 0 m)) (evalNP K env (merge f p q)) = _
      rw [ofN_add K c c', evalNP_merge env f p q, e]
      lib_ring
    | false =>
      cases hl : mlt m m' with
      | true =>
        show K.add (K.mul (ofN K c) (evalMono K env 0 m)) (evalNP K env (merge f p ((c', m') :: q))) = _
        rw [evalNP_merge env f p ((c', m') :: q)]
        show K.add (K.mul (ofN K c) (evalMono K env 0 m))
            (K.add (evalNP K env p) (K.add (K.mul (ofN K c') (evalMono K env 0 m')) (evalNP K env q))) = _
        lib_ring
      | false =>
        show K.add (K.mul (ofN K c') (evalMono K env 0 m')) (evalNP K env (merge f ((c, m) :: p) q)) = _
        rw [evalNP_merge env f ((c, m) :: p) q]
        show K.add (K.mul (ofN K c') (evalMono K env 0 m'))
            (K.add (K.add (K.mul (ofN K c) (evalMono K env 0 m)) (evalNP K env p)) (evalNP K env q)) = _
        lib_ring

theorem evalNP_split (env : Nat → R) : ∀ p : List (Nat × List Nat),
    K.add (evalNP K env (split p).1) (evalNP K env (split p).2) = evalNP K env p
  | [] => by
    show K.add K.zero K.zero = K.zero
    lib_ring
  | (c, m) :: l => by
    show K.add (evalNP K env (split l).2) (K.add (K.mul (ofN K c) (evalMono K env 0 m)) (evalNP K env (split l).1))
      = K.add (K.mul (ofN K c) (evalMono K env 0 m)) (evalNP K env l)
    rw [← evalNP_split env l]
    lib_ring

theorem evalNP_msort (env : Nat → R) : ∀ (f : Nat) (p : List (Nat × List Nat)), evalNP K env (msort f p) = evalNP K env p
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, [_] => rfl
  | f + 1, x :: y :: l => by
    show evalNP K env (merge (List.length (x :: y :: l)) (msort f (split (x :: y :: l)).1) (msort f (split (x :: y :: l)).2))
      = evalNP K env (x :: y :: l)
    rw [evalNP_merge K env, evalNP_msort env f, evalNP_msort env f]
    exact evalNP_split K env (x :: y :: l)

theorem eval_norm (env : Nat → R) (p : List (Nat × List Nat)) : evalNP K env (norm p) = evalNP K env p := by
  show evalNP K env (msort (List.length p) (trimP p)) = evalNP K env p
  rw [evalNP_msort K env, evalNP_trimP K env]

/-- **equal normal forms give equal values.** -/
theorem eq_of_norm (env : Nat → R) (p q : List (Nat × List Nat)) (h : norm p = norm q) :
    evalNP K env p = evalNP K env q := by
  rw [← eval_norm K env p, ← eval_norm K env q, h]

end

end PolyRefl2

#print axioms PolyRefl2.nbeq
#print axioms PolyRefl2.nbeq_eq
#print axioms PolyRefl2.nblt
#print axioms PolyRefl2.mbeq
#print axioms PolyRefl2.mbeq_eq
#print axioms PolyRefl2.mlt
#print axioms PolyRefl2.cons0
#print axioms PolyRefl2.trim
#print axioms PolyRefl2.evalMono_cons0
#print axioms PolyRefl2.evalMono_trim
#print axioms PolyRefl2.trimP
#print axioms PolyRefl2.evalNP_trimP
#print axioms PolyRefl2.merge
#print axioms PolyRefl2.evalNP_merge
#print axioms PolyRefl2.split
#print axioms PolyRefl2.evalNP_split
#print axioms PolyRefl2.msort
#print axioms PolyRefl2.evalNP_msort
#print axioms PolyRefl2.norm
#print axioms PolyRefl2.eval_norm
#print axioms PolyRefl2.eq_of_norm
