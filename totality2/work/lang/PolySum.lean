/-
  lang/PolySum — summation tools for split reflective certificates. For a commutative ring:
      dsum f n = f 0 + ... + f (n-1)                                                       (dsum)
      dsum (f + g) = dsum f + dsum g,  dsum 0 = 0, pointwise equal summands give equal sums   (dsum_add, dsum_zero, dsum_ext)
      sum_i sum_j f i j = sum_j sum_i f i j                                                 (dsum_swap)
      sum_i (a_i b) = (sum_i a_i) b,  sum_i (-a_i) = -(sum_i a_i)                             (dsum_mul_r, dsum_neg)
  and for coefficient lists, the concatenation catN a n = a 0 ++ ... ++ a (n-1) evaluates to the sum of its pieces
  (evalNP_catN).  A long literal is stored as catN of its pieces, and a large polynomial identity is checked piece by
  piece against literal normal forms, the pieces being reassembled with dsum_swap.  No function extensionality is used.
    dsum, dsum_zero, dsum_add, dsum_ext, dsum_swap, dsum_mul_r, dsum_neg, catN, evalNP_catN
  Lean 4 core plus lang/PolyRefl4; proofs by hand (lib_ring), no axioms.
-/
import lang.PolyRefl4

namespace PolySum

open DetChain LibRing PolyRefl1 PolyRefl2 PolyRefl4

section
variable {R : Type} (K : CRing R)

def dsum (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (dsum f n) (f n)

theorem dsum_zero : ∀ n, dsum K (fun _ => K.zero) n = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (dsum K (fun _ => K.zero) n) K.zero = K.zero
    rw [dsum_zero n]
    lib_ring

theorem dsum_add (f g : Nat → R) : ∀ n, dsum K (fun i => K.add (f i) (g i)) n = K.add (dsum K f n) (dsum K g n)
  | 0 => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | n + 1 => by
    show K.add (dsum K (fun i => K.add (f i) (g i)) n) (K.add (f n) (g n))
      = K.add (K.add (dsum K f n) (f n)) (K.add (dsum K g n) (g n))
    rw [dsum_add f g n]
    lib_ring

theorem dsum_ext (f g : Nat → R) (h : ∀ i, f i = g i) : ∀ n, dsum K f n = dsum K g n
  | 0 => rfl
  | n + 1 => by
    show K.add (dsum K f n) (f n) = K.add (dsum K g n) (g n)
    rw [dsum_ext f g h n, h n]

/-- **sum_i sum_j f i j = sum_j sum_i f i j.** -/
theorem dsum_swap (f : Nat → Nat → R) (m : Nat) : ∀ n,
    dsum K (fun i => dsum K (fun j => f i j) m) n = dsum K (fun j => dsum K (fun i => f i j) n) m
  | 0 => by
    show K.zero = dsum K (fun _ => K.zero) m
    rw [dsum_zero K m]
  | n + 1 => by
    show K.add (dsum K (fun i => dsum K (fun j => f i j) m) n) (dsum K (fun j => f n j) m)
      = dsum K (fun j => K.add (dsum K (fun i => f i j) n) (f n j)) m
    rw [dsum_swap f m n, dsum_add K (fun j => dsum K (fun i => f i j) n) (fun j => f n j) m]

theorem dsum_mul_r (f : Nat → R) (b : R) : ∀ n, dsum K (fun i => K.mul (f i) b) n = K.mul (dsum K f n) b
  | 0 => by
    show K.zero = K.mul K.zero b
    lib_ring
  | n + 1 => by
    show K.add (dsum K (fun i => K.mul (f i) b) n) (K.mul (f n) b) = K.mul (K.add (dsum K f n) (f n)) b
    rw [dsum_mul_r f b n]
    lib_ring

theorem dsum_neg (f : Nat → R) : ∀ n, dsum K (fun i => K.neg (f i)) n = K.neg (dsum K f n)
  | 0 => by
    show K.zero = K.neg K.zero
    lib_ring
  | n + 1 => by
    show K.add (dsum K (fun i => K.neg (f i)) n) (K.neg (f n)) = K.neg (K.add (dsum K f n) (f n))
    rw [dsum_neg f n]
    lib_ring

end

def catN (a : Nat → List (Nat × List Nat)) : Nat → List (Nat × List Nat)
  | 0 => []
  | n + 1 => catN a n ++ a n

section
variable {R : Type} (K : CRing R)

theorem evalNP_catN (env : Nat → R) (a : Nat → List (Nat × List Nat)) : ∀ n,
    evalNP K env (catN a n) = dsum K (fun i => evalNP K env (a i)) n
  | 0 => rfl
  | n + 1 => by
    show evalNP K env (catN a n ++ a n) = K.add (dsum K (fun i => evalNP K env (a i)) n) (evalNP K env (a n))
    rw [evalNP_append K env, evalNP_catN env a n]

end

end PolySum

#print axioms PolySum.dsum
#print axioms PolySum.dsum_zero
#print axioms PolySum.dsum_add
#print axioms PolySum.dsum_ext
#print axioms PolySum.dsum_swap
#print axioms PolySum.dsum_mul_r
#print axioms PolySum.dsum_neg
#print axioms PolySum.catN
#print axioms PolySum.evalNP_catN
