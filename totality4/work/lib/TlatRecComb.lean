/-
  lib/TlatRecComb.lean — T46 shared library: how second-order linear recursions combine, over any commutative ring.
  Write R(A, B) for the recursion x_{k+2} = A x_{k+1} − B x_k (the sequences t and v of lib/TlatUpClosed,
  lib/TlatVseq satisfy R(a, d)).
    lin_rec     x, y in R(A, B) ⇒ p x + q y in R(A, B)                       (linearity)
    shift_rec   x in R(A, B) ⇒ the shift k ↦ x_{k+m} in R(A, B)
    scale_rec   x in R(A, B) ⇒ k ↦ c^k x_k in R(cA, c²B)                     (twisting)
    neg_rec     x in R(A, B) ⇒ k ↦ (−1)^k x_k in R(−A, B)
    cubic_of_two  x in R(A, B) and z geometric with ratio C ⇒ x + z satisfies the recursion of
                  (X² − A X + B)(X − C): x_{k+3} + z_{k+3} = (A+C)(…) − (B + AC)(…) + BC(…)
  lib/TlatSym3Seq.quartic_of_two is the companion for the product of two quadratics; the Sym² recursion of
  lib/TlatSym2Seq is the case cubic_of_two with A = v_2, B = d², C = d.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSym3Seq

namespace LibTlatRecComb
open DetChain LibRing

section
variable {V : Type} (K : CRing V)

/-- **Linearity.** -/
theorem lin_rec (A B p q : V) (x y : Nat → V)
    (hx : ∀ k, x (k + 2) = K.add (K.mul A (x (k + 1))) (K.neg (K.mul B (x k))))
    (hy : ∀ k, y (k + 2) = K.add (K.mul A (y (k + 1))) (K.neg (K.mul B (y k)))) (k : Nat) :
    K.add (K.mul p (x (k + 2))) (K.mul q (y (k + 2)))
      = K.add (K.mul A (K.add (K.mul p (x (k + 1))) (K.mul q (y (k + 1)))))
        (K.neg (K.mul B (K.add (K.mul p (x k)) (K.mul q (y k))))) := by
  rw [hx k, hy k]; lib_ring

/-- **Shifting.** -/
theorem shift_rec (A B : V) (x : Nat → V)
    (hx : ∀ k, x (k + 2) = K.add (K.mul A (x (k + 1))) (K.neg (K.mul B (x k)))) (m k : Nat) :
    x (k + m + 2) = K.add (K.mul A (x (k + m + 1))) (K.neg (K.mul B (x (k + m)))) := hx (k + m)

/-- **Twisting by c^k.** -/
theorem scale_rec (A B c : V) (x : Nat → V)
    (hx : ∀ k, x (k + 2) = K.add (K.mul A (x (k + 1))) (K.neg (K.mul B (x k)))) (k : Nat) :
    K.mul (LibTlatUpPow.pw K c (k + 2)) (x (k + 2))
      = K.add (K.mul (K.mul c A) (K.mul (LibTlatUpPow.pw K c (k + 1)) (x (k + 1))))
        (K.neg (K.mul (K.mul (K.mul c c) B) (K.mul (LibTlatUpPow.pw K c k) (x k)))) := by
  have p2 : LibTlatUpPow.pw K c (k + 2) = K.mul (LibTlatUpPow.pw K c k) (K.mul c c) := by
    refine (LibTlatUpPowMix.pw_add K c k 2).trans ?_
    show K.mul (LibTlatUpPow.pw K c k) (K.mul (K.mul K.one c) c) = _
    lib_ring
  have p1 : LibTlatUpPow.pw K c (k + 1) = K.mul (LibTlatUpPow.pw K c k) c := by
    refine (LibTlatUpPowMix.pw_add K c k 1).trans ?_
    show K.mul (LibTlatUpPow.pw K c k) (K.mul K.one c) = _
    lib_ring
  rw [p2, p1, hx k]
  lib_ring

/-- **Alternating signs.** -/
theorem neg_rec (A B : V) (x : Nat → V)
    (hx : ∀ k, x (k + 2) = K.add (K.mul A (x (k + 1))) (K.neg (K.mul B (x k)))) (k : Nat) :
    K.mul (LibTlatUpPow.pw K (K.neg K.one) (k + 2)) (x (k + 2))
      = K.add (K.mul (K.neg A) (K.mul (LibTlatUpPow.pw K (K.neg K.one) (k + 1)) (x (k + 1))))
        (K.neg (K.mul B (K.mul (LibTlatUpPow.pw K (K.neg K.one) k) (x k)))) := by
  have h := scale_rec K A B (K.neg K.one) x hx k
  refine h.trans ?_
  show K.add (K.mul (K.mul (K.neg K.one) A) (K.mul (LibTlatUpPow.pw K (K.neg K.one) (k + 1)) (x (k + 1))))
      (K.neg (K.mul (K.mul (K.mul (K.neg K.one) (K.neg K.one)) B) (K.mul (LibTlatUpPow.pw K (K.neg K.one) k) (x k)))) = _
  lib_ring

/-- **A second-order sequence plus a geometric one.** -/
theorem cubic_of_two (A B C : V) (x z : Nat → V)
    (hx : ∀ k, x (k + 2) = K.add (K.mul A (x (k + 1))) (K.neg (K.mul B (x k))))
    (hz : ∀ k, z (k + 1) = K.mul C (z k)) (k : Nat) :
    K.add (x (k + 3)) (z (k + 3))
      = K.add (K.add (K.mul (K.add A C) (K.add (x (k + 2)) (z (k + 2))))
          (K.neg (K.mul (K.add B (K.mul A C)) (K.add (x (k + 1)) (z (k + 1))))))
        (K.mul (K.mul B C) (K.add (x k) (z k))) := by
  have hx3 : x (k + 3) = K.add (K.mul A (x (k + 2))) (K.neg (K.mul B (x (k + 1)))) := hx (k + 1)
  have hx2 : x (k + 2) = K.add (K.mul A (x (k + 1))) (K.neg (K.mul B (x k))) := hx k
  have hz3 : z (k + 3) = K.mul C (z (k + 2)) := hz (k + 2)
  have hz2 : z (k + 2) = K.mul C (z (k + 1)) := hz (k + 1)
  have hz1 : z (k + 1) = K.mul C (z k) := hz k
  rw [hx3, hz3, hx2, hz2, hz1]
  lib_ring
end

end LibTlatRecComb

#print axioms LibTlatRecComb.lin_rec
#print axioms LibTlatRecComb.shift_rec
#print axioms LibTlatRecComb.scale_rec
#print axioms LibTlatRecComb.neg_rec
#print axioms LibTlatRecComb.cubic_of_two
