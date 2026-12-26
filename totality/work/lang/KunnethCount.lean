/-
  lang/KunnethCount — LGL Shimura step, piece E9 (the Lefschetz count of a product of curves through Künneth). For
  genus one curves E, E' over F_q with Frobenius traces s = s_n(a, q), s' = s_n(a', q) over F_(q^n) and Q = q^n, the
  cohomology of E × E' is H^0 ⊗ H^0, H^1 ⊕ H^1, H^1 ⊗ H^1 ⊕ H^0 ⊗ H^2 ⊕ H^2 ⊗ H^0, H^1 ⊗ H^2 ⊕ H^2 ⊗ H^1, H^2 ⊗ H^2 with
  Frobenius traces 1, s + s', s s' + 2Q, Q (s + s'), Q², and the alternating sum is the product of the counts:
      1 − (s + s') + (s s' + 2Q) − Q (s + s') + Q² = (1 + Q − s)(1 + Q − s')          (kunneth_lef)
  so #(E × E')(F_(q^n)) = #E(F_(q^n)) #E'(F_(q^n)) is the Grothendieck–Lefschetz count of the product (count_prod,
  with s, s' the trace sequences of lang/FrobTrace2 and Q = q^n).
    kunneth_lef, count_prod
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace KunnethCount

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- **the alternating Künneth trace is the product of the counts.** -/
theorem kunneth_lef (s s' Q : R) :
    K.add (K.add (K.add (K.add K.one (K.neg (K.add s s'))) (K.add (K.mul s s') (K.add Q Q)))
      (K.neg (K.mul Q (K.add s s')))) (K.mul Q Q)
      = K.mul (K.add (K.add K.one Q) (K.neg s)) (K.add (K.add K.one Q) (K.neg s')) := by
  lib_ring

/-- **#(E × E')(F_(q^n)) as a Lefschetz count.** -/
theorem count_prod (a a' q : R) (n : Nat) :
    K.add (K.add (K.add (K.add K.one (K.neg (K.add (sN K a q n) (sN K a' q n))))
      (K.add (K.mul (sN K a q n) (sN K a' q n)) (K.add (powR K q n) (powR K q n))))
      (K.neg (K.mul (powR K q n) (K.add (sN K a q n) (sN K a' q n))))) (K.mul (powR K q n) (powR K q n))
      = K.mul (K.add (K.add K.one (powR K q n)) (K.neg (sN K a q n)))
          (K.add (K.add K.one (powR K q n)) (K.neg (sN K a' q n))) :=
  kunneth_lef K (sN K a q n) (sN K a' q n) (powR K q n)

end

end KunnethCount

#print axioms KunnethCount.kunneth_lef
#print axioms KunnethCount.count_prod
