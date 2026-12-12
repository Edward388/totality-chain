/-
  ym/GenA7S17 — T45, G54: part of the generated proof of (A) (GenA7 split by cert/A/gen/split_gen.py).
  Lean 4 core only, no axioms.
-/
import ym.GenA7B

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

namespace GenA7

open YMChain QBinom CgWindow A1Ip A2Ip MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R)

section signs

variable (O : ORing K) (x : Nat → R) (hx : ∀ j, O.le K.zero (x j))
  (hT : ∀ a w, O.le K.zero (K.add (K.mul (Zs K x (a + 1)) (Zs K x (a + w))) (K.neg (K.mul (Zs K x a) (Zs K x (a + w + 1))))))
  (hD : ∀ a k, O.le K.zero (Window.Dl K (Zs K x) a (a + k))) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include hx hT hD h1 h10 in
theorem sg17 (i w : Nat) : O.le K.zero (Lagrange.minor K (Zs K x) (Zs K (c1v K x)) i (i + w + 1)) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.add (K.mul K.zero (K.add K.zero (Zs K x (2)))) (K.neg (K.mul (Zs K x (1)) K.zero)))
      exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (1)) (Zs K x (3)))) (K.neg (K.mul (Zs K x (2)) K.zero)))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (3)) K.zero)))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (4)) K.zero)))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (5)) K.zero)))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (6)) K.zero)))
                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (7)) K.zero)))
                  exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (8)) K.zero)))
                    exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (9)) K.zero)))
                      exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (10)) K.zero)))
                        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) K.zero)))
                          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) K.zero)))
                            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) K.zero)))
                              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) K.zero)))
                                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                              | succ w =>
                                rw [show 0 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 15 by lib_nat]
                                show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (w + 14)) (Zs K x (w + 16)))) (K.neg (K.mul (Zs K x (w + 15)) K.zero)))
                                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (1)) (Zs K x (3)))) (K.neg (K.mul (Zs K x (2)) (K.add K.zero (Zs K x (2))))))
        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (2))))) := A1.Dn K O x hD (0) (1) (0) (1) (2) (1) (2) (3) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (3)) (K.add K.zero (Zs K x (2))))))
          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (3))))) := A1.Dn K O x hD (0) (2) (0) (1) (2) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (4)) (K.add K.zero (Zs K x (2))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (4))))) := A1.Dn K O x hD (0) (3) (0) (1) (2) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (5)) (K.add K.zero (Zs K x (2))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (5))))) := A1.Dn K O x hD (0) (4) (0) (1) (2) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (6)) (K.add K.zero (Zs K x (2))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (6))))) := A1.Dn K O x hD (0) (5) (0) (1) (2) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (7)) (K.add K.zero (Zs K x (2))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (7))))) := A1.Dn K O x hD (0) (6) (0) (1) (2) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (8)) (K.add K.zero (Zs K x (2))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (8))))) := A1.Dn K O x hD (0) (7) (0) (1) (2) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (9)) (K.add K.zero (Zs K x (2))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (9))))) := A1.Dn K O x hD (0) (8) (0) (1) (2) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (10)) (K.add K.zero (Zs K x (2))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (10))))) := A1.Dn K O x hD (0) (9) (0) (1) (2) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) (K.add K.zero (Zs K x (2))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (11))))) := A1.Dn K O x hD (0) (10) (0) (1) (2) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add K.zero (Zs K x (2))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (12))))) := A1.Dn K O x hD (0) (11) (0) (1) (2) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add K.zero (Zs K x (2))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (13))))) := A1.Dn K O x hD (0) (12) (0) (1) (2) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add K.zero (Zs K x (2))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (14))))) := A1.Dn K O x hD (0) (13) (0) (1) (2) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add K.zero (Zs K x (2))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (15))))) := A1.Dn K O x hD (0) (14) (0) (1) (2) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  rw [show 0 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 16 by lib_nat]
                                  show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (w + 15)) (Zs K x (w + 17)))) (K.neg (K.mul (Zs K x (w + 16)) (K.add K.zero (Zs K x (2))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 15)) (Zs K x (w + 17))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (w + 16))))) := A1.Dn K O x hD (0) (w + 15) (0) (1) (2) (w + 15) (w + 16) (w + 17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (3)) (K.add (Zs K x (1)) (Zs K x (3))))))
          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (3))))) := A1.Dn K O x hD (1) (1) (1) (2) (3) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (4)) (K.add (Zs K x (1)) (Zs K x (3))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (4))))) := A1.Dn K O x hD (1) (2) (1) (2) (3) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (5)) (K.add (Zs K x (1)) (Zs K x (3))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))))) := A1.Dn K O x hD (1) (3) (1) (2) (3) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (1)) (Zs K x (3))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (6))))) := A1.Dn K O x hD (1) (4) (1) (2) (3) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (1)) (Zs K x (3))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (7))))) := A1.Dn K O x hD (1) (5) (1) (2) (3) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (1)) (Zs K x (3))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (8))))) := A1.Dn K O x hD (1) (6) (1) (2) (3) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (1)) (Zs K x (3))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (9))))) := A1.Dn K O x hD (1) (7) (1) (2) (3) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (1)) (Zs K x (3))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (10))))) := A1.Dn K O x hD (1) (8) (1) (2) (3) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (1)) (Zs K x (3))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (11))))) := A1.Dn K O x hD (1) (9) (1) (2) (3) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (1)) (Zs K x (3))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (12))))) := A1.Dn K O x hD (1) (10) (1) (2) (3) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (1)) (Zs K x (3))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (13))))) := A1.Dn K O x hD (1) (11) (1) (2) (3) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (1)) (Zs K x (3))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (14))))) := A1.Dn K O x hD (1) (12) (1) (2) (3) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (1)) (Zs K x (3))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (15))))) := A1.Dn K O x hD (1) (13) (1) (2) (3) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (1)) (Zs K x (3))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (16))))) := A1.Dn K O x hD (1) (14) (1) (2) (3) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    rw [show 0 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 17 by lib_nat]
                                    show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (w + 16)) (Zs K x (w + 18)))) (K.neg (K.mul (Zs K x (w + 17)) (K.add (Zs K x (1)) (Zs K x (3))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 16)) (Zs K x (w + 18))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (w + 17))))) := A1.Dn K O x hD (1) (w + 15) (1) (2) (3) (w + 16) (w + 17) (w + 18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (4)) (K.add (Zs K x (2)) (Zs K x (4))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (4))))) := A1.Dn K O x hD (2) (1) (2) (3) (4) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (5)) (K.add (Zs K x (2)) (Zs K x (4))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (5))))) := A1.Dn K O x hD (2) (2) (2) (3) (4) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (2)) (Zs K x (4))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))))) := A1.Dn K O x hD (2) (3) (2) (3) (4) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (2)) (Zs K x (4))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (7))))) := A1.Dn K O x hD (2) (4) (2) (3) (4) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (2)) (Zs K x (4))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (8))))) := A1.Dn K O x hD (2) (5) (2) (3) (4) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (2)) (Zs K x (4))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (9))))) := A1.Dn K O x hD (2) (6) (2) (3) (4) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (2)) (Zs K x (4))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (10))))) := A1.Dn K O x hD (2) (7) (2) (3) (4) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (2)) (Zs K x (4))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (11))))) := A1.Dn K O x hD (2) (8) (2) (3) (4) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (2)) (Zs K x (4))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (12))))) := A1.Dn K O x hD (2) (9) (2) (3) (4) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (2)) (Zs K x (4))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (13))))) := A1.Dn K O x hD (2) (10) (2) (3) (4) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (2)) (Zs K x (4))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (14))))) := A1.Dn K O x hD (2) (11) (2) (3) (4) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (2)) (Zs K x (4))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (15))))) := A1.Dn K O x hD (2) (12) (2) (3) (4) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (2)) (Zs K x (4))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (16))))) := A1.Dn K O x hD (2) (13) (2) (3) (4) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (2)) (Zs K x (4))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (17))))) := A1.Dn K O x hD (2) (14) (2) (3) (4) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 18 by lib_nat]
                                      show O.le K.zero (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (w + 17)) (Zs K x (w + 19)))) (K.neg (K.mul (Zs K x (w + 18)) (K.add (Zs K x (2)) (Zs K x (4))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 17)) (Zs K x (w + 19))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (w + 18))))) := A1.Dn K O x hD (2) (w + 15) (2) (3) (4) (w + 17) (w + 18) (w + 19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ i =>
          cases i with
          | zero =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (5)) (K.add (Zs K x (3)) (Zs K x (5))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (5))))) := A1.Dn K O x hD (3) (1) (3) (4) (5) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (3)) (Zs K x (5))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (6))))) := A1.Dn K O x hD (3) (2) (3) (4) (5) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (3)) (Zs K x (5))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))))) := A1.Dn K O x hD (3) (3) (3) (4) (5) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (3)) (Zs K x (5))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (8))))) := A1.Dn K O x hD (3) (4) (3) (4) (5) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (3)) (Zs K x (5))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (9))))) := A1.Dn K O x hD (3) (5) (3) (4) (5) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (3)) (Zs K x (5))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (10))))) := A1.Dn K O x hD (3) (6) (3) (4) (5) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (3)) (Zs K x (5))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (11))))) := A1.Dn K O x hD (3) (7) (3) (4) (5) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (3)) (Zs K x (5))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (12))))) := A1.Dn K O x hD (3) (8) (3) (4) (5) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (3)) (Zs K x (5))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (13))))) := A1.Dn K O x hD (3) (9) (3) (4) (5) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (3)) (Zs K x (5))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (14))))) := A1.Dn K O x hD (3) (10) (3) (4) (5) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (3)) (Zs K x (5))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (15))))) := A1.Dn K O x hD (3) (11) (3) (4) (5) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (3)) (Zs K x (5))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (16))))) := A1.Dn K O x hD (3) (12) (3) (4) (5) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (3)) (Zs K x (5))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (17))))) := A1.Dn K O x hD (3) (13) (3) (4) (5) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (3)) (Zs K x (5))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (18))))) := A1.Dn K O x hD (3) (14) (3) (4) (5) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        rw [show 0 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 19 by lib_nat]
                                        show O.le K.zero (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (w + 18)) (Zs K x (w + 20)))) (K.neg (K.mul (Zs K x (w + 19)) (K.add (Zs K x (3)) (Zs K x (5))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 18)) (Zs K x (w + 20))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (w + 19))))) := A1.Dn K O x hD (3) (w + 15) (3) (4) (5) (w + 18) (w + 19) (w + 20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ i =>
            cases i with
            | zero =>
              cases w with
              | zero =>
                show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (4)) (Zs K x (6))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (6))))) := A1.Dn K O x hD (4) (1) (4) (5) (6) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (4)) (Zs K x (6))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (7))))) := A1.Dn K O x hD (4) (2) (4) (5) (6) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (4)) (Zs K x (6))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))))) := A1.Dn K O x hD (4) (3) (4) (5) (6) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (4)) (Zs K x (6))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (9))))) := A1.Dn K O x hD (4) (4) (4) (5) (6) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (4)) (Zs K x (6))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (10))))) := A1.Dn K O x hD (4) (5) (4) (5) (6) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (4)) (Zs K x (6))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (11))))) := A1.Dn K O x hD (4) (6) (4) (5) (6) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (4)) (Zs K x (6))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (12))))) := A1.Dn K O x hD (4) (7) (4) (5) (6) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (4)) (Zs K x (6))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (13))))) := A1.Dn K O x hD (4) (8) (4) (5) (6) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (4)) (Zs K x (6))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (14))))) := A1.Dn K O x hD (4) (9) (4) (5) (6) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (4)) (Zs K x (6))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (15))))) := A1.Dn K O x hD (4) (10) (4) (5) (6) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (4)) (Zs K x (6))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (16))))) := A1.Dn K O x hD (4) (11) (4) (5) (6) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (4)) (Zs K x (6))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (17))))) := A1.Dn K O x hD (4) (12) (4) (5) (6) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (4)) (Zs K x (6))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (18))))) := A1.Dn K O x hD (4) (13) (4) (5) (6) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (4)) (Zs K x (6))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (19))))) := A1.Dn K O x hD (4) (14) (4) (5) (6) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          rw [show 0 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 20 by lib_nat]
                                          show O.le K.zero (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (w + 19)) (Zs K x (w + 21)))) (K.neg (K.mul (Zs K x (w + 20)) (K.add (Zs K x (4)) (Zs K x (6))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 19)) (Zs K x (w + 21))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (w + 20))))) := A1.Dn K O x hD (4) (w + 15) (4) (5) (6) (w + 19) (w + 20) (w + 21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ i =>
              cases i with
              | zero =>
                cases w with
                | zero =>
                  show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (5)) (Zs K x (7))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (7))))) := A1.Dn K O x hD (5) (1) (5) (6) (7) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (5)) (Zs K x (7))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (8))))) := A1.Dn K O x hD (5) (2) (5) (6) (7) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (5)) (Zs K x (7))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))))) := A1.Dn K O x hD (5) (3) (5) (6) (7) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (5)) (Zs K x (7))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (10))))) := A1.Dn K O x hD (5) (4) (5) (6) (7) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (5)) (Zs K x (7))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (11))))) := A1.Dn K O x hD (5) (5) (5) (6) (7) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (5)) (Zs K x (7))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (12))))) := A1.Dn K O x hD (5) (6) (5) (6) (7) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (5)) (Zs K x (7))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (13))))) := A1.Dn K O x hD (5) (7) (5) (6) (7) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (5)) (Zs K x (7))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (14))))) := A1.Dn K O x hD (5) (8) (5) (6) (7) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (5)) (Zs K x (7))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (15))))) := A1.Dn K O x hD (5) (9) (5) (6) (7) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (5)) (Zs K x (7))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (16))))) := A1.Dn K O x hD (5) (10) (5) (6) (7) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (5)) (Zs K x (7))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (17))))) := A1.Dn K O x hD (5) (11) (5) (6) (7) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (5)) (Zs K x (7))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (18))))) := A1.Dn K O x hD (5) (12) (5) (6) (7) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (5)) (Zs K x (7))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (19))))) := A1.Dn K O x hD (5) (13) (5) (6) (7) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (5)) (Zs K x (7))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (20))))) := A1.Dn K O x hD (5) (14) (5) (6) (7) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 21 by lib_nat]
                                            show O.le K.zero (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (w + 20)) (Zs K x (w + 22)))) (K.neg (K.mul (Zs K x (w + 21)) (K.add (Zs K x (5)) (Zs K x (7))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 20)) (Zs K x (w + 22))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (w + 21))))) := A1.Dn K O x hD (5) (w + 15) (5) (6) (7) (w + 20) (w + 21) (w + 22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ i =>
                cases i with
                | zero =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (6)) (Zs K x (8))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (8))))) := A1.Dn K O x hD (6) (1) (6) (7) (8) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (6)) (Zs K x (8))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (9))))) := A1.Dn K O x hD (6) (2) (6) (7) (8) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (6)) (Zs K x (8))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))))) := A1.Dn K O x hD (6) (3) (6) (7) (8) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (6)) (Zs K x (8))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (11))))) := A1.Dn K O x hD (6) (4) (6) (7) (8) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (6)) (Zs K x (8))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (12))))) := A1.Dn K O x hD (6) (5) (6) (7) (8) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (6)) (Zs K x (8))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (13))))) := A1.Dn K O x hD (6) (6) (6) (7) (8) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (6)) (Zs K x (8))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (14))))) := A1.Dn K O x hD (6) (7) (6) (7) (8) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (6)) (Zs K x (8))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (15))))) := A1.Dn K O x hD (6) (8) (6) (7) (8) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (6)) (Zs K x (8))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (16))))) := A1.Dn K O x hD (6) (9) (6) (7) (8) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (6)) (Zs K x (8))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (17))))) := A1.Dn K O x hD (6) (10) (6) (7) (8) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (6)) (Zs K x (8))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (18))))) := A1.Dn K O x hD (6) (11) (6) (7) (8) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (6)) (Zs K x (8))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (19))))) := A1.Dn K O x hD (6) (12) (6) (7) (8) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (6)) (Zs K x (8))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (20))))) := A1.Dn K O x hD (6) (13) (6) (7) (8) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (21)) (K.add (Zs K x (6)) (Zs K x (8))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (21))))) := A1.Dn K O x hD (6) (14) (6) (7) (8) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 22 by lib_nat]
                                              show O.le K.zero (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (w + 21)) (Zs K x (w + 23)))) (K.neg (K.mul (Zs K x (w + 22)) (K.add (Zs K x (6)) (Zs K x (8))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 21)) (Zs K x (w + 23))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (w + 22))))) := A1.Dn K O x hD (6) (w + 15) (6) (7) (8) (w + 21) (w + 22) (w + 23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ i =>
                  cases i with
                  | zero =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (7)) (Zs K x (9))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (9))))) := A1.Dn K O x hD (7) (1) (7) (8) (9) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (7)) (Zs K x (9))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (10))))) := A1.Dn K O x hD (7) (2) (7) (8) (9) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (7)) (Zs K x (9))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))))) := A1.Dn K O x hD (7) (3) (7) (8) (9) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (7)) (Zs K x (9))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (12))))) := A1.Dn K O x hD (7) (4) (7) (8) (9) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (7)) (Zs K x (9))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (13))))) := A1.Dn K O x hD (7) (5) (7) (8) (9) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (7)) (Zs K x (9))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (14))))) := A1.Dn K O x hD (7) (6) (7) (8) (9) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (7)) (Zs K x (9))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (15))))) := A1.Dn K O x hD (7) (7) (7) (8) (9) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (7)) (Zs K x (9))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (16))))) := A1.Dn K O x hD (7) (8) (7) (8) (9) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (7)) (Zs K x (9))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (17))))) := A1.Dn K O x hD (7) (9) (7) (8) (9) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (7)) (Zs K x (9))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (18))))) := A1.Dn K O x hD (7) (10) (7) (8) (9) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (7)) (Zs K x (9))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (19))))) := A1.Dn K O x hD (7) (11) (7) (8) (9) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (7)) (Zs K x (9))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (20))))) := A1.Dn K O x hD (7) (12) (7) (8) (9) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (21)) (K.add (Zs K x (7)) (Zs K x (9))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (21))))) := A1.Dn K O x hD (7) (13) (7) (8) (9) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (21)) (Zs K x (23)))) (K.neg (K.mul (Zs K x (22)) (K.add (Zs K x (7)) (Zs K x (9))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (22))))) := A1.Dn K O x hD (7) (14) (7) (8) (9) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 23 by lib_nat]
                                                show O.le K.zero (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (w + 22)) (Zs K x (w + 24)))) (K.neg (K.mul (Zs K x (w + 23)) (K.add (Zs K x (7)) (Zs K x (9))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 22)) (Zs K x (w + 24))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (w + 23))))) := A1.Dn K O x hD (7) (w + 15) (7) (8) (9) (w + 22) (w + 23) (w + 24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ i =>
                    cases i with
                    | zero =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (8)) (Zs K x (10))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (10))))) := A1.Dn K O x hD (8) (1) (8) (9) (10) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (8)) (Zs K x (10))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (11))))) := A1.Dn K O x hD (8) (2) (8) (9) (10) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (8)) (Zs K x (10))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))))) := A1.Dn K O x hD (8) (3) (8) (9) (10) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (8)) (Zs K x (10))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (13))))) := A1.Dn K O x hD (8) (4) (8) (9) (10) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (14))))) := A1.Dn K O x hD (8) (5) (8) (9) (10) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (15))))) := A1.Dn K O x hD (8) (6) (8) (9) (10) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (16))))) := A1.Dn K O x hD (8) (7) (8) (9) (10) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (17))))) := A1.Dn K O x hD (8) (8) (8) (9) (10) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (18))))) := A1.Dn K O x hD (8) (9) (8) (9) (10) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (19))))) := A1.Dn K O x hD (8) (10) (8) (9) (10) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (20))))) := A1.Dn K O x hD (8) (11) (8) (9) (10) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (21)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (21))))) := A1.Dn K O x hD (8) (12) (8) (9) (10) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (21)) (Zs K x (23)))) (K.neg (K.mul (Zs K x (22)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (22))))) := A1.Dn K O x hD (8) (13) (8) (9) (10) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (22)) (Zs K x (24)))) (K.neg (K.mul (Zs K x (23)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (23))))) := A1.Dn K O x hD (8) (14) (8) (9) (10) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 24 by lib_nat]
                                                  show O.le K.zero (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (w + 23)) (Zs K x (w + 25)))) (K.neg (K.mul (Zs K x (w + 24)) (K.add (Zs K x (8)) (Zs K x (10))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 23)) (Zs K x (w + 25))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (w + 24))))) := A1.Dn K O x hD (8) (w + 15) (8) (9) (10) (w + 23) (w + 24) (w + 25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ i =>
                      cases i with
                      | zero =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (9)) (Zs K x (11))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (11))))) := A1.Dn K O x hD (9) (1) (9) (10) (11) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (9)) (Zs K x (11))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (12))))) := A1.Dn K O x hD (9) (2) (9) (10) (11) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (9)) (Zs K x (11))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))))) := A1.Dn K O x hD (9) (3) (9) (10) (11) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (14))))) := A1.Dn K O x hD (9) (4) (9) (10) (11) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (15))))) := A1.Dn K O x hD (9) (5) (9) (10) (11) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (16))))) := A1.Dn K O x hD (9) (6) (9) (10) (11) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (17))))) := A1.Dn K O x hD (9) (7) (9) (10) (11) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (18))))) := A1.Dn K O x hD (9) (8) (9) (10) (11) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (19))))) := A1.Dn K O x hD (9) (9) (9) (10) (11) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (20))))) := A1.Dn K O x hD (9) (10) (9) (10) (11) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (21)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (21))))) := A1.Dn K O x hD (9) (11) (9) (10) (11) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (21)) (Zs K x (23)))) (K.neg (K.mul (Zs K x (22)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (22))))) := A1.Dn K O x hD (9) (12) (9) (10) (11) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (22)) (Zs K x (24)))) (K.neg (K.mul (Zs K x (23)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (23))))) := A1.Dn K O x hD (9) (13) (9) (10) (11) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (23)) (Zs K x (25)))) (K.neg (K.mul (Zs K x (24)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (24))))) := A1.Dn K O x hD (9) (14) (9) (10) (11) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 25 by lib_nat]
                                                    show O.le K.zero (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (w + 24)) (Zs K x (w + 26)))) (K.neg (K.mul (Zs K x (w + 25)) (K.add (Zs K x (9)) (Zs K x (11))))))
                                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 24)) (Zs K x (w + 26))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (w + 25))))) := A1.Dn K O x hD (9) (w + 15) (9) (10) (11) (w + 24) (w + 25) (w + 26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ i =>
                        cases i with
                        | zero =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (10)) (Zs K x (12))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (12))))) := A1.Dn K O x hD (10) (1) (10) (11) (12) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (10)) (Zs K x (12))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (13))))) := A1.Dn K O x hD (10) (2) (10) (11) (12) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))))) := A1.Dn K O x hD (10) (3) (10) (11) (12) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (15))))) := A1.Dn K O x hD (10) (4) (10) (11) (12) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (16))))) := A1.Dn K O x hD (10) (5) (10) (11) (12) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (17))))) := A1.Dn K O x hD (10) (6) (10) (11) (12) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (18))))) := A1.Dn K O x hD (10) (7) (10) (11) (12) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (19))))) := A1.Dn K O x hD (10) (8) (10) (11) (12) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (20))))) := A1.Dn K O x hD (10) (9) (10) (11) (12) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (21)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (21))))) := A1.Dn K O x hD (10) (10) (10) (11) (12) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (21)) (Zs K x (23)))) (K.neg (K.mul (Zs K x (22)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (22))))) := A1.Dn K O x hD (10) (11) (10) (11) (12) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (22)) (Zs K x (24)))) (K.neg (K.mul (Zs K x (23)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (23))))) := A1.Dn K O x hD (10) (12) (10) (11) (12) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (23)) (Zs K x (25)))) (K.neg (K.mul (Zs K x (24)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (24))))) := A1.Dn K O x hD (10) (13) (10) (11) (12) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (24)) (Zs K x (26)))) (K.neg (K.mul (Zs K x (25)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (25))))) := A1.Dn K O x hD (10) (14) (10) (11) (12) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                    | succ w =>
                                                      rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 26 by lib_nat]
                                                      show O.le K.zero (K.add (K.mul (Zs K x (11)) (K.add (Zs K x (w + 25)) (Zs K x (w + 27)))) (K.neg (K.mul (Zs K x (w + 26)) (K.add (Zs K x (10)) (Zs K x (12))))))
                                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 25)) (Zs K x (w + 27))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (w + 26))))) := A1.Dn K O x hD (10) (w + 15) (10) (11) (12) (w + 25) (w + 26) (w + 27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ i =>
                          cases i with
                          | zero =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (11)) (Zs K x (13))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (13))))) := A1.Dn K O x hD (11) (1) (11) (12) (13) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (14))))) := A1.Dn K O x hD (11) (2) (11) (12) (13) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))))) := A1.Dn K O x hD (11) (3) (11) (12) (13) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (16))))) := A1.Dn K O x hD (11) (4) (11) (12) (13) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (17))))) := A1.Dn K O x hD (11) (5) (11) (12) (13) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (18))))) := A1.Dn K O x hD (11) (6) (11) (12) (13) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (19))))) := A1.Dn K O x hD (11) (7) (11) (12) (13) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (20))))) := A1.Dn K O x hD (11) (8) (11) (12) (13) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (21)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (21))))) := A1.Dn K O x hD (11) (9) (11) (12) (13) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (21)) (Zs K x (23)))) (K.neg (K.mul (Zs K x (22)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (22))))) := A1.Dn K O x hD (11) (10) (11) (12) (13) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (22)) (Zs K x (24)))) (K.neg (K.mul (Zs K x (23)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (23))))) := A1.Dn K O x hD (11) (11) (11) (12) (13) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (23)) (Zs K x (25)))) (K.neg (K.mul (Zs K x (24)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (24))))) := A1.Dn K O x hD (11) (12) (11) (12) (13) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (24)) (Zs K x (26)))) (K.neg (K.mul (Zs K x (25)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (25))))) := A1.Dn K O x hD (11) (13) (11) (12) (13) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (25)) (Zs K x (27)))) (K.neg (K.mul (Zs K x (26)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (26))))) := A1.Dn K O x hD (11) (14) (11) (12) (13) (25) (26) (27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                      | succ w =>
                                                        rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 27 by lib_nat]
                                                        show O.le K.zero (K.add (K.mul (Zs K x (12)) (K.add (Zs K x (w + 26)) (Zs K x (w + 28)))) (K.neg (K.mul (Zs K x (w + 27)) (K.add (Zs K x (11)) (Zs K x (13))))))
                                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 26)) (Zs K x (w + 28))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (w + 27))))) := A1.Dn K O x hD (11) (w + 15) (11) (12) (13) (w + 26) (w + 27) (w + 28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ a =>
                            cases w with
                            | zero =>
                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0 + 1 = a + 14 by lib_nat]
                              show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 13)) (Zs K x (a + 15)))) (K.neg (K.mul (Zs K x (a + 14)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 13)) (Zs K x (a + 15))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 14))))) := A1.Dn K O x hD (a + 12) (1) (a + 12) (a + 13) (a + 14) (a + 13) (a + 14) (a + 15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 15 by lib_nat]
                                show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 14)) (Zs K x (a + 16)))) (K.neg (K.mul (Zs K x (a + 15)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 14)) (Zs K x (a + 16))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 15))))) := A1.Dn K O x hD (a + 12) (2) (a + 12) (a + 13) (a + 14) (a + 14) (a + 15) (a + 16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 16 by lib_nat]
                                  show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 15)) (Zs K x (a + 17)))) (K.neg (K.mul (Zs K x (a + 16)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 15)) (Zs K x (a + 17))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 16))))) := A1.Dn K O x hD (a + 12) (3) (a + 12) (a + 13) (a + 14) (a + 15) (a + 16) (a + 17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1) + 1 = a + 17 by lib_nat]
                                    show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 16)) (Zs K x (a + 18)))) (K.neg (K.mul (Zs K x (a + 17)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 17))))) := A1.Dn K O x hD (a + 12) (4) (a + 12) (a + 13) (a + 14) (a + 16) (a + 17) (a + 18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1) + 1 = a + 18 by lib_nat]
                                      show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 17)) (Zs K x (a + 19)))) (K.neg (K.mul (Zs K x (a + 18)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 17)) (Zs K x (a + 19))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 18))))) := A1.Dn K O x hD (a + 12) (5) (a + 12) (a + 13) (a + 14) (a + 17) (a + 18) (a + 19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1) + 1 = a + 19 by lib_nat]
                                        show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 18)) (Zs K x (a + 20)))) (K.neg (K.mul (Zs K x (a + 19)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 18)) (Zs K x (a + 20))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 19))))) := A1.Dn K O x hD (a + 12) (6) (a + 12) (a + 13) (a + 14) (a + 18) (a + 19) (a + 20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 20 by lib_nat]
                                          show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 19)) (Zs K x (a + 21)))) (K.neg (K.mul (Zs K x (a + 20)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 19)) (Zs K x (a + 21))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 20))))) := A1.Dn K O x hD (a + 12) (7) (a + 12) (a + 13) (a + 14) (a + 19) (a + 20) (a + 21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 21 by lib_nat]
                                            show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 20)) (Zs K x (a + 22)))) (K.neg (K.mul (Zs K x (a + 21)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 20)) (Zs K x (a + 22))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 21))))) := A1.Dn K O x hD (a + 12) (8) (a + 12) (a + 13) (a + 14) (a + 20) (a + 21) (a + 22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 22 by lib_nat]
                                              show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 21)) (Zs K x (a + 23)))) (K.neg (K.mul (Zs K x (a + 22)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 21)) (Zs K x (a + 23))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 22))))) := A1.Dn K O x hD (a + 12) (9) (a + 12) (a + 13) (a + 14) (a + 21) (a + 22) (a + 23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 23 by lib_nat]
                                                show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 22)) (Zs K x (a + 24)))) (K.neg (K.mul (Zs K x (a + 23)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 22)) (Zs K x (a + 24))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 23))))) := A1.Dn K O x hD (a + 12) (10) (a + 12) (a + 13) (a + 14) (a + 22) (a + 23) (a + 24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 24 by lib_nat]
                                                  show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 23)) (Zs K x (a + 25)))) (K.neg (K.mul (Zs K x (a + 24)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 23)) (Zs K x (a + 25))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 24))))) := A1.Dn K O x hD (a + 12) (11) (a + 12) (a + 13) (a + 14) (a + 23) (a + 24) (a + 25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 25 by lib_nat]
                                                    show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 24)) (Zs K x (a + 26)))) (K.neg (K.mul (Zs K x (a + 25)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 24)) (Zs K x (a + 26))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 25))))) := A1.Dn K O x hD (a + 12) (12) (a + 12) (a + 13) (a + 14) (a + 24) (a + 25) (a + 26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 26 by lib_nat]
                                                      show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 25)) (Zs K x (a + 27)))) (K.neg (K.mul (Zs K x (a + 26)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 25)) (Zs K x (a + 27))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 26))))) := A1.Dn K O x hD (a + 12) (13) (a + 12) (a + 13) (a + 14) (a + 25) (a + 26) (a + 27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 27 by lib_nat]
                                                        show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 26)) (Zs K x (a + 28)))) (K.neg (K.mul (Zs K x (a + 27)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 26)) (Zs K x (a + 28))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 27))))) := A1.Dn K O x hD (a + 12) (14) (a + 12) (a + 13) (a + 14) (a + 26) (a + 27) (a + 28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                      | succ w =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + w + 28 by lib_nat]
                                                        show O.le K.zero (K.add (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + w + 27)) (Zs K x (a + w + 29)))) (K.neg (K.mul (Zs K x (a + w + 28)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14))))))
                                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + w + 27)) (Zs K x (a + w + 29))) (Zs K x (a + 13))) (K.neg (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + w + 28))))) := A1.Dn K O x hD (a + 12) (w + 15) (a + 12) (a + 13) (a + 14) (a + w + 27) (a + w + 28) (a + w + 29) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)

end signs

end GenA7
