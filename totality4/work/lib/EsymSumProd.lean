/-
  lib/EsymSumProd.lean — T46 shared library: the sum of all elementary symmetric sums (any commutative ring).

    esym_beyond    e_(n + d + 1) = 0                        (n = length)
    esumTo l N     Σ_{k ≤ N} e_k(l)
    esumTo_cons    esumTo (a :: l) (N + 1) = esumTo l (N + 1) + a · esumTo l N
    esym_sum_prod  Σ_{k ≤ n} e_k(l) = Π_i (1 + x_i)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumRatio
import lib.Esym2Var

namespace LibEsymSumProd
open DetChain LibRing LibNewton

variable {R : Type} (K : CRing R)

theorem esym_beyond : ∀ (l : List R) (d : Nat), esym K l (l.length + d + 1) = K.zero
  | [], _ => rfl
  | a :: l, d => by
    show K.add (esym K l (l.length + 1 + d + 1)) (K.mul a (esym K l (l.length + 1 + d))) = K.zero
    rw [LibPsumRatio.add_one_comm l.length d]
    have h1 : esym K l (l.length + d + 1 + 1) = K.zero := esym_beyond l (d + 1)
    rw [h1, esym_beyond l d]; lib_ring

def esumTo (l : List R) : Nat → R
  | 0 => esym K l 0
  | N + 1 => K.add (esumTo l N) (esym K l (N + 1))

def prod1p : List R → R
  | [] => K.one
  | a :: l => K.mul (K.add K.one a) (prod1p l)

theorem esumTo_cons (a : R) (l : List R) : ∀ N, esumTo K (a :: l) (N + 1) = K.add (esumTo K l (N + 1)) (K.mul a (esumTo K l N))
  | 0 => by
    show K.add K.one (K.add (esym K l 1) (K.mul a (esym K l 0))) = K.add (K.add (esym K l 0) (esym K l 1)) (K.mul a (esym K l 0))
    rw [LibEsym2Var.esym_zero_ K l]; lib_ring
  | N + 1 => by
    show K.add (esumTo K (a :: l) (N + 1)) (K.add (esym K l (N + 2)) (K.mul a (esym K l (N + 1)))) =
      K.add (K.add (esumTo K l (N + 1)) (esym K l (N + 2))) (K.mul a (K.add (esumTo K l N) (esym K l (N + 1))))
    rw [esumTo_cons a l N]; lib_ring

theorem esym_sum_prod : ∀ l : List R, esumTo K l l.length = prod1p K l
  | [] => rfl
  | a :: l => by
    show esumTo K (a :: l) (l.length + 1) = K.mul (K.add K.one a) (prod1p K l)
    rw [esumTo_cons K a l l.length, ← esym_sum_prod l]
    show K.add (K.add (esumTo K l l.length) (esym K l (l.length + 0 + 1))) (K.mul a (esumTo K l l.length)) =
      K.mul (K.add K.one a) (esumTo K l l.length)
    rw [esym_beyond K l 0]; lib_ring

end LibEsymSumProd

#print axioms LibEsymSumProd.esym_beyond
#print axioms LibEsymSumProd.esumTo_cons
#print axioms LibEsymSumProd.esym_sum_prod
