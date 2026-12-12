/-
  lib/PentSplit.lean — T46 shared library (G1050d): splitting (t;t)_{3T} by residues mod 3 (first step of Euler's pentagonal theorem).

    pent_split    (t;t)_{3T} = (t³;t³)_T · Π_{k<T} (1 − t^{3k+1})(1 − t^{3k+2})        (any commutative ring)
  (qp x m = Π_{i<m}(1 − x^{i+1}), prodF from LibJTPFinite.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QPoch
import lib.MacMahon

namespace LibPentSplit
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibQPoch LibMacMahon

variable {R : Type} (K : CRing R)

def od (t : R) : Nat → R := prodF K (fun k => K.mul (sub K K.one (pw K t (k + k + k + 1))) (sub K K.one (pw K t (k + k + k + 2))))

theorem pent_split (t : R) : ∀ T, qp K t (T + T + T) = K.mul (qp K (pw K t 3) T) (od K t T)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | T + 1 => by
    have ih := pent_split t T
    have e3 : T + 1 + (T + 1) + (T + 1) = (T + T + T) + 1 + 1 + 1 := by lib_nat
    rw [e3]
    show K.mul (K.mul (K.mul (qp K t (T + T + T)) (sub K K.one (pw K t (T + T + T + 1)))) (sub K K.one (pw K t (T + T + T + 1 + 1))))
        (sub K K.one (pw K t (T + T + T + 1 + 1 + 1)))
      = K.mul (K.mul (qp K (pw K t 3) T) (sub K K.one (pw K (pw K t 3) (T + 1))))
          (K.mul (od K t T) (K.mul (sub K K.one (pw K t (T + T + T + 1))) (sub K K.one (pw K t (T + T + T + 2)))))
    rw [ih, pw_pw, show 3 * (T + 1) = T + T + T + 1 + 1 + 1 by lib_nat, show T + T + T + 1 + 1 = T + T + T + 2 by lib_nat]
    generalize qp K (pw K t 3) T = A; generalize od K t T = B
    generalize pw K t (T + T + T + 1) = a; generalize pw K t (T + T + T + 2) = b; generalize pw K t (T + T + T + 1 + 1 + 1) = c
    lib_ring

end LibPentSplit

#print axioms LibPentSplit.pent_split
