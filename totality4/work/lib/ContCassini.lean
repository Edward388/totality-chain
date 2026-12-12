/-
  lib/ContCassini.lean — T46 shared library, cycle 416 (G86): Cassini identity for continuants.

  K_n(a) = cont a g n, a' = a(· + 1), g' = g(· + 1):
    pr g n        Π_{i<n} g_i
    cassini       K_{n+2}(a) K_n(a') − K_{n+1}(a) K_{n+1}(a') = −Π_{i≤n} g_i
  (With g ≡ −1, a ≡ 1 this is Fibonacci's Cassini F_{n+3}F_{n+1} − F_{n+2}² = (−1)^{n+2}… ; difference of continued-fraction convergents.)
  (Induction on n, both continuants via ContRight.right_rec — same multipliers a_{n+2}, g_{n+1}.)
  Lean 4 core only, no axioms.
-/
import lib.CircTrace

namespace LibContCassini
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibContinuant

variable {R : Type} (K : CRing R)

def pr (g : Nat → R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (pr g n) (g n)

/-- **K_{n+2}(a)K_n(a') − K_{n+1}(a)K_{n+1}(a') = −Π_{i≤n} g_i.** -/
theorem cassini (a g : Nat → R) : ∀ n,
    K.add (K.mul (cont K a g (n + 2)) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) n))
      (K.neg (K.mul (cont K a g (n + 1)) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1))))
      = K.neg (pr K g (n + 1))
  | 0 => by
    show K.add (K.mul (K.add (K.mul (a 0) (a 1)) (K.neg (K.mul (g 0) K.one))) K.one) (K.neg (K.mul (a 0) (a 1)))
      = K.neg (K.mul K.one (g 0))
    lib_ring
  | n + 1 => by
    have ih := cassini a g n
    rw [LibContRight.right_rec K (n + 1) a g,
      LibContRight.right_rec K n (fun i => a (i + 1)) (fun i => g (i + 1))]
    show K.add (K.mul (K.add (K.mul (a (n + 2)) (cont K a g (n + 2))) (K.neg (K.mul (g (n + 1)) (cont K a g (n + 1)))))
        (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1)))
      (K.neg (K.mul (cont K a g (n + 2)) (K.add (K.mul (a (n + 2)) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1)))
        (K.neg (K.mul (g (n + 1)) (cont K (fun i => a (i + 1)) (fun i => g (i + 1)) n))))))
      = K.neg (K.mul (pr K g (n + 1)) (g (n + 1)))
    rw [show K.neg (K.mul (pr K g (n + 1)) (g (n + 1))) = K.mul (K.neg (pr K g (n + 1))) (g (n + 1)) by lib_ring, ← ih]
    generalize cont K a g (n + 2) = P2
    generalize cont K a g (n + 1) = P1
    generalize cont K (fun i => a (i + 1)) (fun i => g (i + 1)) (n + 1) = Q1
    generalize cont K (fun i => a (i + 1)) (fun i => g (i + 1)) n = Q0
    lib_ring

end LibContCassini

#print axioms LibContCassini.cassini
