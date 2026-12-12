/-
  ym/N0Split — T45, G78m 6f-A′-1d (first half): the n = 0 sum splits exactly into a full-ℤ part and a ϑ₄ part.
    fF x c = x^{c²} (1 − c² (1 − x²))          (full-ℤ Gaussian variance form, GaussVar)
    gA x c = x^{c²} ((1 + x²) c² − 1)           (ϑ₄-type, ThetaBound3 / ThetaDBound)
    sumT x J = Σ_{m<J} pairT x m                 (N0Small.pairT: the R_0 ≥ R_1 pairs)
    split      U_{2J+1}(fF x) + T_{2J+1}(gA x) = 4 · sumT x J      (no boundary term)
  Even c: fF + gA = 2c² x^{c²+2}; odd c: fF − gA = −2(c² − 1) x^{c²}; c = 0, 1 cancel.
  Lean 4 core only, no axioms.
-/
import ym.N0Small
import ym.ThetaDup

namespace N0Split

open YMChain LinkIntegral SU2Char N0Small

variable {R : Type} (K : DetChain.CRing R)

/-- x^{c²} (1 − c²(1 − x²)) -/
def fF (x : R) (c : Nat) : R :=
  K.mul (pwR K x (c * c)) (K.add K.one (K.neg (K.mul (cN K (c * c)) (K.add K.one (K.neg (K.mul x x))))))

/-- x^{c²} ((1 + x²) c² − 1) -/
def gA (x : R) (c : Nat) : R :=
  K.mul (pwR K x (c * c)) (K.add (K.mul (K.add K.one (K.mul x x)) (cN K (c * c))) (K.neg K.one))

/-- Σ_{m<J} pairT x m -/
def sumT (x : R) : Nat → R
  | 0 => K.zero
  | J + 1 => K.add (sumT x J) (pairT K x J)

/-- **exact split**: U_{2J+1}(fF) + T_{2J+1}(gA) = 4 Σ_{m<J} pairT -/
theorem split (x : R) : ∀ J, K.add (AltDiff.tU K (fF K x) (2 * J + 1)) (AltDiff.tS K (gA K x) (2 * J + 1))
    = K.mul (K.mul (AltDiff.two K) (AltDiff.two K)) (sumT K x J)
  | 0 => by
    show K.add (K.add (fF K x 0) (K.mul (AltDiff.two K) (fF K x 1)))
        (K.add (gA K x 0) (K.mul (AltDiff.two K) (K.mul (K.neg K.one) (gA K x 1))))
      = K.mul (K.mul (AltDiff.two K) (AltDiff.two K)) K.zero
    show K.add (K.add (K.mul K.one (K.add K.one (K.neg (K.mul K.zero (K.add K.one (K.neg (K.mul x x)))))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul K.one x)
            (K.add K.one (K.neg (K.mul (K.add K.one K.zero) (K.add K.one (K.neg (K.mul x x)))))))))
        (K.add (K.mul K.one (K.add (K.mul (K.add K.one (K.mul x x)) K.zero) (K.neg K.one)))
          (K.mul (K.add K.one K.one) (K.mul (K.neg K.one) (K.mul (K.mul K.one x)
            (K.add (K.mul (K.add K.one (K.mul x x)) (K.add K.one K.zero)) (K.neg K.one))))))
      = K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) K.zero
    lib_ring
  | J + 1 => by
    have ih := split x J
    show K.add (K.add (K.add (AltDiff.tU K (fF K x) (2 * J + 1)) (K.mul (AltDiff.two K) (fF K x (2 * (J + 1)))))
          (K.mul (AltDiff.two K) (fF K x (2 * (J + 1) + 1))))
        (K.add (K.add (AltDiff.tS K (gA K x) (2 * J + 1))
            (K.mul (AltDiff.two K) (K.mul (AltDiff.sg K (2 * (J + 1))) (gA K x (2 * (J + 1))))))
          (K.mul (AltDiff.two K) (K.mul (K.neg (AltDiff.sg K (2 * (J + 1)))) (gA K x (2 * (J + 1) + 1)))))
      = K.mul (K.mul (AltDiff.two K) (AltDiff.two K)) (K.add (sumT K x J) (pairT K x J))
    rw [ThetaDup.sg_two K (J + 1), show 2 * (J + 1) = 2 * J + 2 by lib_nat]
    show K.add (K.add (K.add (AltDiff.tU K (fF K x) (2 * J + 1))
            (K.mul (AltDiff.two K) (K.mul (pwR K x ((2 * J + 2) * (2 * J + 2)))
              (K.add K.one (K.neg (K.mul (cN K ((2 * J + 2) * (2 * J + 2))) (K.add K.one (K.neg (K.mul x x)))))))))
          (K.mul (AltDiff.two K) (K.mul (pwR K x ((2 * J + 2 + 1) * (2 * J + 2 + 1)))
              (K.add K.one (K.neg (K.mul (cN K ((2 * J + 2 + 1) * (2 * J + 2 + 1))) (K.add K.one (K.neg (K.mul x x)))))))))
        (K.add (K.add (AltDiff.tS K (gA K x) (2 * J + 1))
            (K.mul (AltDiff.two K) (K.mul K.one (K.mul (pwR K x ((2 * J + 2) * (2 * J + 2)))
              (K.add (K.mul (K.add K.one (K.mul x x)) (cN K ((2 * J + 2) * (2 * J + 2)))) (K.neg K.one))))))
          (K.mul (AltDiff.two K) (K.mul (K.neg K.one) (K.mul (pwR K x ((2 * J + 2 + 1) * (2 * J + 2 + 1)))
              (K.add (K.mul (K.add K.one (K.mul x x)) (cN K ((2 * J + 2 + 1) * (2 * J + 2 + 1)))) (K.neg K.one))))))
      = K.mul (K.mul (AltDiff.two K) (AltDiff.two K)) (K.add (sumT K x J)
          (K.add (K.mul (cN K ((2 * J + 2) * (2 * J + 2))) (K.mul (K.mul (pwR K x ((2 * J + 2) * (2 * J + 2))) x) x))
            (K.neg (K.mul (cN K ((2 * J + 2) * (2 * J + 4))) (pwR K x ((2 * J + 3) * (2 * J + 3)))))))
    rw [show 2 * J + 2 + 1 = 2 * J + 3 by lib_nat,
      show (2 * J + 3) * (2 * J + 3) = (2 * J + 2) * (2 * J + 4) + 1 by lib_nat, SU2Char.cN_add K _ 1]
    rw [show (2 * J + 2) * (2 * J + 4) + 1 = (2 * J + 3) * (2 * J + 3) by lib_nat]
    show K.add (K.add (K.add (AltDiff.tU K (fF K x) (2 * J + 1)) _) _) (K.add (K.add (AltDiff.tS K (gA K x) (2 * J + 1)) _) _)
      = K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) _
    generalize AltDiff.tU K (fF K x) (2 * J + 1) = U at ih ⊢
    generalize AltDiff.tS K (gA K x) (2 * J + 1) = S at ih ⊢
    generalize sumT K x J = sJ at ih ⊢
    generalize pwR K x ((2 * J + 2) * (2 * J + 2)) = pe
    generalize pwR K x ((2 * J + 3) * (2 * J + 3)) = po
    generalize cN K ((2 * J + 2) * (2 * J + 2)) = ce
    generalize cN K ((2 * J + 2) * (2 * J + 4)) = co
    have e : K.add (K.add (K.add U (K.mul (K.add K.one K.one) (K.mul pe (K.add K.one (K.neg (K.mul ce (K.add K.one (K.neg (K.mul x x)))))))))
          (K.mul (K.add K.one K.one) (K.mul po (K.add K.one (K.neg (K.mul (K.add co (K.add K.one K.zero)) (K.add K.one (K.neg (K.mul x x)))))))))
        (K.add (K.add S (K.mul (K.add K.one K.one) (K.mul K.one (K.mul pe (K.add (K.mul (K.add K.one (K.mul x x)) ce) (K.neg K.one))))))
          (K.mul (K.add K.one K.one) (K.mul (K.neg K.one) (K.mul po
            (K.add (K.mul (K.add K.one (K.mul x x)) (K.add co (K.add K.one K.zero))) (K.neg K.one))))))
        = K.add (K.add U S) (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one))
            (K.add (K.mul ce (K.mul (K.mul pe x) x)) (K.neg (K.mul co po)))) := by lib_ring
    have ih' : K.add U S = K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) sJ := ih
    show K.add (K.add (K.add U (K.mul (K.add K.one K.one) (K.mul pe (K.add K.one (K.neg (K.mul ce (K.add K.one (K.neg (K.mul x x)))))))))
          (K.mul (K.add K.one K.one) (K.mul po (K.add K.one (K.neg (K.mul (K.add co (K.add K.one K.zero)) (K.add K.one (K.neg (K.mul x x)))))))))
        (K.add (K.add S (K.mul (K.add K.one K.one) (K.mul K.one (K.mul pe (K.add (K.mul (K.add K.one (K.mul x x)) ce) (K.neg K.one))))))
          (K.mul (K.add K.one K.one) (K.mul (K.neg K.one) (K.mul po
            (K.add (K.mul (K.add K.one (K.mul x x)) (K.add co (K.add K.one K.zero))) (K.neg K.one))))))
      = K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.add sJ
          (K.add (K.mul ce (K.mul (K.mul pe x) x)) (K.neg (K.mul co po))))
    rw [e, ih']
    lib_ring

end N0Split

#print axioms N0Split.split
