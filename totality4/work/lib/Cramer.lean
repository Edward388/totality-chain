/-
  lib/Cramer.lean — T46 shared library, cycle 15: Cramer's rule (all n, over a commutative ring).

  Uses the matrix representation of DetNChain (a file identical in all four trees): matrix = list of columns (column = Nat → R),
  det K n = Laplace expansion along row 0. In A = (P, c, Q) the coefficient of column c is x, the other coefficients are xP, xQ.
    cramer        if b equals A x on n rows then  det(P, b, Q) = x · det(P, c, Q)
    cramer_solve  if det A is invertible (det A · d = 1) then  x = d · det(P, b, Q)        (solution formula)
    cramer_unique if det A is invertible, x in a solution of A x = b is determined by b (two solutions have equal coefficients in the same slot)
  Companion of DetN.kernel_trivial (over an integral domain Ax = 0 ⇒ x = 0). Ring computations via lib_ring.

  Lean 4 core only, proofs by hand, no axioms.
-/
import DetNChain
import lib.RingTac

namespace LibCramer
open DetChain DetN

variable {R : Type} (K : CRing R)

/-- **Cramer.** b = A x (on n rows) ⇒ det(P, b, Q) = x · det(P, c, Q). -/
theorem cramer (n : Nat) (P Q : List (Nat → R)) (c b : Nat → R) (xP xQ : List R) (x : R)
    (hl : (P ++ c :: Q).length = n)
    (hb : ∀ r, r < n → b r = comb K (zipL xP P ++ (x, c) :: zipL xQ Q) r) :
    det K n (P ++ b :: Q) = K.mul x (det K n (P ++ c :: Q)) := by
  have e : det K n (P ++ b :: Q) = det K n (P ++ comb K (zipL xP P ++ (x, c) :: zipL xQ Q) :: Q) := by
    apply det_congr
    exact peq_app n _ _ _ _ (peq_refl n P) ⟨fun r hr => hb r hr, peq_refl n Q⟩
  rw [e, det_comb K n P Q c hl, sumC_app]
  have hP : sumC K n P Q (zipL xP P) = K.zero := sum_in_P K n Q c P [] xP hl
  have hQ : sumC K n P Q (zipL xQ Q) = K.zero := sum_in_Q K n P c Q [] xQ hl
  rw [hP]
  show K.add K.zero (K.add (K.mul x (det K n (P ++ c :: Q))) (sumC K n P Q (zipL xQ Q))) = _
  rw [hQ]
  lib_ring

/-- **Solution formula.** det A · d = 1 ⇒ x = d · det(P, b, Q). -/
theorem cramer_solve (n : Nat) (P Q : List (Nat → R)) (c b : Nat → R) (xP xQ : List R) (x d : R)
    (hl : (P ++ c :: Q).length = n) (hd : K.mul (det K n (P ++ c :: Q)) d = K.one)
    (hb : ∀ r, r < n → b r = comb K (zipL xP P ++ (x, c) :: zipL xQ Q) r) :
    x = K.mul d (det K n (P ++ b :: Q)) := by
  rw [cramer K n P Q c b xP xQ x hl hb]
  calc x = K.mul x (K.mul (det K n (P ++ c :: Q)) d) := by rw [hd]; lib_ring
    _ = K.mul d (K.mul x (det K n (P ++ c :: Q))) := by lib_ring

/-- **Uniqueness.** If det A is invertible, two coefficient tuples giving the same b have equal coefficient in slot c. -/
theorem cramer_unique (n : Nat) (P Q : List (Nat → R)) (c b : Nat → R) (xP xQ yP yQ : List R) (x y d : R)
    (hl : (P ++ c :: Q).length = n) (hd : K.mul (det K n (P ++ c :: Q)) d = K.one)
    (hx : ∀ r, r < n → b r = comb K (zipL xP P ++ (x, c) :: zipL xQ Q) r)
    (hy : ∀ r, r < n → b r = comb K (zipL yP P ++ (y, c) :: zipL yQ Q) r) : x = y := by
  rw [cramer_solve K n P Q c b xP xQ x d hl hd hx, cramer_solve K n P Q c b yP yQ y d hl hd hy]

end LibCramer

#print axioms LibCramer.cramer
#print axioms LibCramer.cramer_solve
#print axioms LibCramer.cramer_unique
