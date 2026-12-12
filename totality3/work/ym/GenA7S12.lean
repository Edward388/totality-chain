/-
  ym/GenA7S12 — T45, G54: part of the generated proof of (A) (GenA7 split by cert/A/gen/split_gen.py).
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
theorem sg12 (i w : Nat) : O.le K.zero (K.neg (Lagrange.minor K (Zs K (Zs K (Zs K x))) (Zs K (c1v K x)) i (i + w + 1))) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add K.zero (Zs K x (2)))) (K.neg (K.mul K.zero K.zero))))
      exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (1)) (Zs K x (3)))) (K.neg (K.mul K.zero K.zero))))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (1)) K.zero))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (2)) K.zero))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (3)) K.zero))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (4)) K.zero))))
                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (5)) K.zero))))
                  exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (6)) K.zero))))
                    exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (7)) K.zero))))
                      exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (8)) K.zero))))
                        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) K.zero))))
                          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) K.zero))))
                            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) K.zero))))
                              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) K.zero))))
                                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
                              | succ w =>
                                rw [show 0 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (w + 14)) (Zs K x (w + 16)))) (K.neg (K.mul (Zs K x (w + 13)) K.zero))))
                                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (1)) (Zs K x (3)))) (K.neg (K.mul K.zero (K.add K.zero (Zs K x (2)))))))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (1)) (K.add K.zero (Zs K x (2)))))))
          have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (0)) (hx (1))
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (2)) (K.add K.zero (Zs K x (2)))))))
            have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (1)) (hx (1))
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (3)) (K.add K.zero (Zs K x (2)))))))
              have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (1)) (hx (2))
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (4)) (K.add K.zero (Zs K x (2)))))))
                have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (1)) (hx (3))
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (5)) (K.add K.zero (Zs K x (2)))))))
                  have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (1)) (hx (4))
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (6)) (K.add K.zero (Zs K x (2)))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (1)) (hx (5))
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (7)) (K.add K.zero (Zs K x (2)))))))
                      have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (1)) (hx (6))
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (8)) (K.add K.zero (Zs K x (2)))))))
                        have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (1)) (hx (7))
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) (K.add K.zero (Zs K x (2)))))))
                          have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (1)) (hx (8))
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add K.zero (Zs K x (2)))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (1)) (hx (9))
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add K.zero (Zs K x (2)))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (1)) (hx (10))
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add K.zero (Zs K x (2)))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (1)) (hx (11))
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add K.zero (Zs K x (2)))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (1)) (hx (12))
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  rw [show 0 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (w + 15)) (Zs K x (w + 17)))) (K.neg (K.mul (Zs K x (w + 14)) (K.add K.zero (Zs K x (2)))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (w + 14))) := O.mul_nonneg _ _ (hx (1)) (hx (w + 13))
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (1)) (K.add (Zs K x (1)) (Zs K x (3)))))))
          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (2))))) := A1.Dn K O x hD (0) (1) (0) (1) (2) (1) (2) (3) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (1)) (hx (1))
          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (2)) (K.add (Zs K x (1)) (Zs K x (3)))))))
            have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (0)) (hx (1))
            have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (1)) (hx (2))
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (3)) (K.add (Zs K x (1)) (Zs K x (3)))))))
              have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (0)) (hx (2))
              have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (2)) (hx (2))
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (4)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (0)) (hx (3))
                have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (2)) (hx (3))
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (5)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                  have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (0)) (hx (4))
                  have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (2)) (hx (4))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (0)) (hx (5))
                    have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (2)) (hx (5))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                      have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (0)) (hx (6))
                      have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                        have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (0)) (hx (7))
                        have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (2)) (hx (7))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                          have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (0)) (hx (8))
                          have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (2)) (hx (8))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (0)) (hx (9))
                            have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (2)) (hx (9))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (0)) (hx (10))
                              have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (2)) (hx (10))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (0)) (hx (11))
                                have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (2)) (hx (11))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (0)) (hx (12))
                                  have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (2)) (hx (12))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (0)) (hx (13))
                                    have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (2)) (hx (13))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    rw [show 0 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (w + 16)) (Zs K x (w + 18)))) (K.neg (K.mul (Zs K x (w + 15)) (K.add (Zs K x (1)) (Zs K x (3)))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (0)) (hx (w + 14))
                                    have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (2)) (hx (w + 14))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (2)) (K.add (Zs K x (2)) (Zs K x (4)))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (5))) (K.neg (K.mul (Zs K x (3)) (Zs K x (3)))))) := by
              have h := A2.mk K O x hT (2) (0) (1)
              try rw [show (0) + (1) + 1 + (2) = 4 by lib_nat] at h
              try rw [show (0) + (1) + 1 = 2 by lib_nat] at h
              try rw [show (0) + (2) = 2 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (3))))) := A1.Dn K O x hD (1) (1) (1) (2) (3) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (3)) (K.add (Zs K x (2)) (Zs K x (4)))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (4))) (K.neg (K.mul (Zs K x (2)) (Zs K x (3)))))) := by
                have h := A2.mk K O x hT (2) (0) (0)
                try rw [show (0) + (0) + 1 + (2) = 3 by lib_nat] at h
                try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                try rw [show (0) + (2) = 2 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (6))) (K.neg (K.mul (Zs K x (3)) (Zs K x (4)))))) := by
                have h := A2.mk K O x hT (3) (0) (1)
                try rw [show (0) + (1) + 1 + (3) = 5 by lib_nat] at h
                try rw [show (0) + (1) + 1 = 2 by lib_nat] at h
                try rw [show (0) + (3) = 3 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (4)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (5))) (K.neg (K.mul (Zs K x (2)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT (3) (0) (0)
                  try rw [show (0) + (0) + 1 + (3) = 4 by lib_nat] at h
                  try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                  try rw [show (0) + (3) = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (7))) (K.neg (K.mul (Zs K x (4)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT (3) (0) (2)
                  try rw [show (0) + (2) + 1 + (3) = 6 by lib_nat] at h
                  try rw [show (0) + (2) + 1 = 3 by lib_nat] at h
                  try rw [show (0) + (3) = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (5)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (6))) (K.neg (K.mul (Zs K x (2)) (Zs K x (5)))))) := by
                    have h := A2.mk K O x hT (4) (0) (0)
                    try rw [show (0) + (0) + 1 + (4) = 5 by lib_nat] at h
                    try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                    try rw [show (0) + (4) = 4 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (8))) (K.neg (K.mul (Zs K x (4)) (Zs K x (5)))))) := by
                    have h := A2.mk K O x hT (4) (0) (2)
                    try rw [show (0) + (2) + 1 + (4) = 7 by lib_nat] at h
                    try rw [show (0) + (2) + 1 = 3 by lib_nat] at h
                    try rw [show (0) + (4) = 4 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (7))) (K.neg (K.mul (Zs K x (2)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (5) (0) (0)
                      try rw [show (0) + (0) + 1 + (5) = 6 by lib_nat] at h
                      try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                      try rw [show (0) + (5) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (9))) (K.neg (K.mul (Zs K x (4)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (5) (0) (2)
                      try rw [show (0) + (2) + 1 + (5) = 8 by lib_nat] at h
                      try rw [show (0) + (2) + 1 = 3 by lib_nat] at h
                      try rw [show (0) + (5) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (8))) (K.neg (K.mul (Zs K x (2)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (6) (0) (0)
                        try rw [show (0) + (0) + 1 + (6) = 7 by lib_nat] at h
                        try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                        try rw [show (0) + (6) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (10))) (K.neg (K.mul (Zs K x (4)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (6) (0) (2)
                        try rw [show (0) + (2) + 1 + (6) = 9 by lib_nat] at h
                        try rw [show (0) + (2) + 1 = 3 by lib_nat] at h
                        try rw [show (0) + (6) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (9))) (K.neg (K.mul (Zs K x (2)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (7) (0) (0)
                          try rw [show (0) + (0) + 1 + (7) = 8 by lib_nat] at h
                          try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                          try rw [show (0) + (7) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (11))) (K.neg (K.mul (Zs K x (4)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (7) (0) (2)
                          try rw [show (0) + (2) + 1 + (7) = 10 by lib_nat] at h
                          try rw [show (0) + (2) + 1 = 3 by lib_nat] at h
                          try rw [show (0) + (7) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (10))) (K.neg (K.mul (Zs K x (9)) (Zs K x (2)))))) := by
                            have h := A2.mk K O x hT (1) (0) (7)
                            try rw [show (0) + (7) + 1 + (1) = 9 by lib_nat] at h
                            try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                            try rw [show (0) + (1) = 1 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (12))) (K.neg (K.mul (Zs K x (9)) (Zs K x (4)))))) := by
                            have h := A2.mk K O x hT (3) (0) (7)
                            try rw [show (0) + (7) + 1 + (3) = 11 by lib_nat] at h
                            try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                            try rw [show (0) + (3) = 3 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (11))) (K.neg (K.mul (Zs K x (10)) (Zs K x (2)))))) := by
                              have h := A2.mk K O x hT (1) (0) (8)
                              try rw [show (0) + (8) + 1 + (1) = 10 by lib_nat] at h
                              try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                              try rw [show (0) + (1) = 1 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (4)))))) := by
                              have h := A2.mk K O x hT (3) (0) (8)
                              try rw [show (0) + (8) + 1 + (3) = 12 by lib_nat] at h
                              try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                              try rw [show (0) + (3) = 3 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (2)))))) := by
                                have h := A2.mk K O x hT (1) (0) (9)
                                try rw [show (0) + (9) + 1 + (1) = 11 by lib_nat] at h
                                try rw [show (0) + (9) + 1 = 10 by lib_nat] at h
                                try rw [show (0) + (1) = 1 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (4)))))) := by
                                have h := A2.mk K O x hT (3) (0) (9)
                                try rw [show (0) + (9) + 1 + (3) = 13 by lib_nat] at h
                                try rw [show (0) + (9) + 1 = 10 by lib_nat] at h
                                try rw [show (0) + (3) = 3 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (2)))))) := by
                                  have h := A2.mk K O x hT (1) (0) (10)
                                  try rw [show (0) + (10) + 1 + (1) = 12 by lib_nat] at h
                                  try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                                  try rw [show (0) + (1) = 1 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (4)))))) := by
                                  have h := A2.mk K O x hT (3) (0) (10)
                                  try rw [show (0) + (10) + 1 + (3) = 14 by lib_nat] at h
                                  try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                                  try rw [show (0) + (3) = 3 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (2)))))) := by
                                    have h := A2.mk K O x hT (1) (0) (11)
                                    try rw [show (0) + (11) + 1 + (1) = 13 by lib_nat] at h
                                    try rw [show (0) + (11) + 1 = 12 by lib_nat] at h
                                    try rw [show (0) + (1) = 1 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (4)))))) := by
                                    have h := A2.mk K O x hT (3) (0) (11)
                                    try rw [show (0) + (11) + 1 + (3) = 15 by lib_nat] at h
                                    try rw [show (0) + (11) + 1 = 12 by lib_nat] at h
                                    try rw [show (0) + (3) = 3 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (2)))))) := by
                                      have h := A2.mk K O x hT (1) (0) (12)
                                      try rw [show (0) + (12) + 1 + (1) = 14 by lib_nat] at h
                                      try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                      try rw [show (0) + (1) = 1 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (4)))))) := by
                                      have h := A2.mk K O x hT (3) (0) (12)
                                      try rw [show (0) + (12) + 1 + (3) = 16 by lib_nat] at h
                                      try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                      try rw [show (0) + (3) = 3 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (2)))))) := by
                                        have h := A2.mk K O x hT (1) (0) (13)
                                        try rw [show (0) + (13) + 1 + (1) = 15 by lib_nat] at h
                                        try rw [show (0) + (13) + 1 = 14 by lib_nat] at h
                                        try rw [show (0) + (1) = 1 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (4)))))) := by
                                        have h := A2.mk K O x hT (3) (0) (13)
                                        try rw [show (0) + (13) + 1 + (3) = 17 by lib_nat] at h
                                        try rw [show (0) + (13) + 1 = 14 by lib_nat] at h
                                        try rw [show (0) + (3) = 3 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (w + 17)) (Zs K x (w + 19)))) (K.neg (K.mul (Zs K x (w + 16)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 17))) (K.neg (K.mul (Zs K x (2)) (Zs K x (w + 16)))))) := by
                                        have h := A2.mk K O x hT (w + 15) (0) (0)
                                        try rw [show (0) + (0) + 1 + (w + 15) = w + 16 by lib_nat] at h
                                        try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                                        try rw [show (0) + (w + 15) = w + 15 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 19))) (K.neg (K.mul (Zs K x (4)) (Zs K x (w + 16)))))) := by
                                        have h := A2.mk K O x hT (w + 15) (0) (2)
                                        try rw [show (0) + (2) + 1 + (w + 15) = w + 18 by lib_nat] at h
                                        try rw [show (0) + (2) + 1 = 3 by lib_nat] at h
                                        try rw [show (0) + (w + 15) = w + 15 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
        | succ i =>
          cases i with
          | zero =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (3)) (K.add (Zs K x (3)) (Zs K x (5)))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (6))) (K.neg (K.mul (Zs K x (4)) (Zs K x (4)))))) := by
                have h := A2.mk K O x hT (2) (1) (1)
                try rw [show (1) + (1) + 1 + (2) = 5 by lib_nat] at h
                try rw [show (1) + (1) + 1 = 3 by lib_nat] at h
                try rw [show (1) + (2) = 3 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (4))))) := A1.Dn K O x hD (2) (1) (2) (3) (4) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (4)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (5))) (K.neg (K.mul (Zs K x (3)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT (2) (1) (0)
                  try rw [show (1) + (0) + 1 + (2) = 4 by lib_nat] at h
                  try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
                  try rw [show (1) + (2) = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (7))) (K.neg (K.mul (Zs K x (4)) (Zs K x (5)))))) := by
                  have h := A2.mk K O x hT (3) (1) (1)
                  try rw [show (1) + (1) + 1 + (3) = 6 by lib_nat] at h
                  try rw [show (1) + (1) + 1 = 3 by lib_nat] at h
                  try rw [show (1) + (3) = 4 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (5)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (6))) (K.neg (K.mul (Zs K x (3)) (Zs K x (5)))))) := by
                    have h := A2.mk K O x hT (3) (1) (0)
                    try rw [show (1) + (0) + 1 + (3) = 5 by lib_nat] at h
                    try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
                    try rw [show (1) + (3) = 4 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (8))) (K.neg (K.mul (Zs K x (5)) (Zs K x (5)))))) := by
                    have h := A2.mk K O x hT (3) (1) (2)
                    try rw [show (1) + (2) + 1 + (3) = 7 by lib_nat] at h
                    try rw [show (1) + (2) + 1 = 4 by lib_nat] at h
                    try rw [show (1) + (3) = 4 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (7))) (K.neg (K.mul (Zs K x (3)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (4) (1) (0)
                      try rw [show (1) + (0) + 1 + (4) = 6 by lib_nat] at h
                      try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
                      try rw [show (1) + (4) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (9))) (K.neg (K.mul (Zs K x (5)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (4) (1) (2)
                      try rw [show (1) + (2) + 1 + (4) = 8 by lib_nat] at h
                      try rw [show (1) + (2) + 1 = 4 by lib_nat] at h
                      try rw [show (1) + (4) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (8))) (K.neg (K.mul (Zs K x (3)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (5) (1) (0)
                        try rw [show (1) + (0) + 1 + (5) = 7 by lib_nat] at h
                        try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
                        try rw [show (1) + (5) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (10))) (K.neg (K.mul (Zs K x (5)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (5) (1) (2)
                        try rw [show (1) + (2) + 1 + (5) = 9 by lib_nat] at h
                        try rw [show (1) + (2) + 1 = 4 by lib_nat] at h
                        try rw [show (1) + (5) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (9))) (K.neg (K.mul (Zs K x (3)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (6) (1) (0)
                          try rw [show (1) + (0) + 1 + (6) = 8 by lib_nat] at h
                          try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
                          try rw [show (1) + (6) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (11))) (K.neg (K.mul (Zs K x (5)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (6) (1) (2)
                          try rw [show (1) + (2) + 1 + (6) = 10 by lib_nat] at h
                          try rw [show (1) + (2) + 1 = 4 by lib_nat] at h
                          try rw [show (1) + (6) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (10))) (K.neg (K.mul (Zs K x (3)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (7) (1) (0)
                            try rw [show (1) + (0) + 1 + (7) = 9 by lib_nat] at h
                            try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
                            try rw [show (1) + (7) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (12))) (K.neg (K.mul (Zs K x (5)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (7) (1) (2)
                            try rw [show (1) + (2) + 1 + (7) = 11 by lib_nat] at h
                            try rw [show (1) + (2) + 1 = 4 by lib_nat] at h
                            try rw [show (1) + (7) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (11))) (K.neg (K.mul (Zs K x (10)) (Zs K x (3)))))) := by
                              have h := A2.mk K O x hT (1) (1) (7)
                              try rw [show (1) + (7) + 1 + (1) = 10 by lib_nat] at h
                              try rw [show (1) + (7) + 1 = 9 by lib_nat] at h
                              try rw [show (1) + (1) = 2 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (5)))))) := by
                              have h := A2.mk K O x hT (3) (1) (7)
                              try rw [show (1) + (7) + 1 + (3) = 12 by lib_nat] at h
                              try rw [show (1) + (7) + 1 = 9 by lib_nat] at h
                              try rw [show (1) + (3) = 4 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (3)))))) := by
                                have h := A2.mk K O x hT (1) (1) (8)
                                try rw [show (1) + (8) + 1 + (1) = 11 by lib_nat] at h
                                try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                                try rw [show (1) + (1) = 2 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (5)))))) := by
                                have h := A2.mk K O x hT (3) (1) (8)
                                try rw [show (1) + (8) + 1 + (3) = 13 by lib_nat] at h
                                try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                                try rw [show (1) + (3) = 4 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (3)))))) := by
                                  have h := A2.mk K O x hT (1) (1) (9)
                                  try rw [show (1) + (9) + 1 + (1) = 12 by lib_nat] at h
                                  try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                                  try rw [show (1) + (1) = 2 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (5)))))) := by
                                  have h := A2.mk K O x hT (3) (1) (9)
                                  try rw [show (1) + (9) + 1 + (3) = 14 by lib_nat] at h
                                  try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                                  try rw [show (1) + (3) = 4 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (3)))))) := by
                                    have h := A2.mk K O x hT (1) (1) (10)
                                    try rw [show (1) + (10) + 1 + (1) = 13 by lib_nat] at h
                                    try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                                    try rw [show (1) + (1) = 2 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (5)))))) := by
                                    have h := A2.mk K O x hT (3) (1) (10)
                                    try rw [show (1) + (10) + 1 + (3) = 15 by lib_nat] at h
                                    try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                                    try rw [show (1) + (3) = 4 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (3)))))) := by
                                      have h := A2.mk K O x hT (1) (1) (11)
                                      try rw [show (1) + (11) + 1 + (1) = 14 by lib_nat] at h
                                      try rw [show (1) + (11) + 1 = 13 by lib_nat] at h
                                      try rw [show (1) + (1) = 2 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (5)))))) := by
                                      have h := A2.mk K O x hT (3) (1) (11)
                                      try rw [show (1) + (11) + 1 + (3) = 16 by lib_nat] at h
                                      try rw [show (1) + (11) + 1 = 13 by lib_nat] at h
                                      try rw [show (1) + (3) = 4 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (3)))))) := by
                                        have h := A2.mk K O x hT (1) (1) (12)
                                        try rw [show (1) + (12) + 1 + (1) = 15 by lib_nat] at h
                                        try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                        try rw [show (1) + (1) = 2 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (5)))))) := by
                                        have h := A2.mk K O x hT (3) (1) (12)
                                        try rw [show (1) + (12) + 1 + (3) = 17 by lib_nat] at h
                                        try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                        try rw [show (1) + (3) = 4 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (3)))))) := by
                                          have h := A2.mk K O x hT (1) (1) (13)
                                          try rw [show (1) + (13) + 1 + (1) = 16 by lib_nat] at h
                                          try rw [show (1) + (13) + 1 = 15 by lib_nat] at h
                                          try rw [show (1) + (1) = 2 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (5)))))) := by
                                          have h := A2.mk K O x hT (3) (1) (13)
                                          try rw [show (1) + (13) + 1 + (3) = 18 by lib_nat] at h
                                          try rw [show (1) + (13) + 1 = 15 by lib_nat] at h
                                          try rw [show (1) + (3) = 4 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        rw [show 0 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (w + 18)) (Zs K x (w + 20)))) (K.neg (K.mul (Zs K x (w + 17)) (K.add (Zs K x (3)) (Zs K x (5)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 18))) (K.neg (K.mul (Zs K x (3)) (Zs K x (w + 17)))))) := by
                                          have h := A2.mk K O x hT (w + 15) (1) (0)
                                          try rw [show (1) + (0) + 1 + (w + 15) = w + 17 by lib_nat] at h
                                          try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
                                          try rw [show (1) + (w + 15) = w + 16 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 20))) (K.neg (K.mul (Zs K x (5)) (Zs K x (w + 17)))))) := by
                                          have h := A2.mk K O x hT (w + 15) (1) (2)
                                          try rw [show (1) + (2) + 1 + (w + 15) = w + 19 by lib_nat] at h
                                          try rw [show (1) + (2) + 1 = 4 by lib_nat] at h
                                          try rw [show (1) + (w + 15) = w + 16 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
          | succ i =>
            cases i with
            | zero =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (4)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (7))) (K.neg (K.mul (Zs K x (5)) (Zs K x (5)))))) := by
                  have h := A2.mk K O x hT (2) (2) (1)
                  try rw [show (2) + (1) + 1 + (2) = 6 by lib_nat] at h
                  try rw [show (2) + (1) + 1 = 4 by lib_nat] at h
                  try rw [show (2) + (2) = 4 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (5))))) := A1.Dn K O x hD (3) (1) (3) (4) (5) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (5)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (6))) (K.neg (K.mul (Zs K x (4)) (Zs K x (5)))))) := by
                    have h := A2.mk K O x hT (2) (2) (0)
                    try rw [show (2) + (0) + 1 + (2) = 5 by lib_nat] at h
                    try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                    try rw [show (2) + (2) = 4 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (8))) (K.neg (K.mul (Zs K x (5)) (Zs K x (6)))))) := by
                    have h := A2.mk K O x hT (3) (2) (1)
                    try rw [show (2) + (1) + 1 + (3) = 7 by lib_nat] at h
                    try rw [show (2) + (1) + 1 = 4 by lib_nat] at h
                    try rw [show (2) + (3) = 5 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (7))) (K.neg (K.mul (Zs K x (4)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (3) (2) (0)
                      try rw [show (2) + (0) + 1 + (3) = 6 by lib_nat] at h
                      try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                      try rw [show (2) + (3) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (9))) (K.neg (K.mul (Zs K x (6)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (3) (2) (2)
                      try rw [show (2) + (2) + 1 + (3) = 8 by lib_nat] at h
                      try rw [show (2) + (2) + 1 = 5 by lib_nat] at h
                      try rw [show (2) + (3) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (8))) (K.neg (K.mul (Zs K x (4)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (4) (2) (0)
                        try rw [show (2) + (0) + 1 + (4) = 7 by lib_nat] at h
                        try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                        try rw [show (2) + (4) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (10))) (K.neg (K.mul (Zs K x (6)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (4) (2) (2)
                        try rw [show (2) + (2) + 1 + (4) = 9 by lib_nat] at h
                        try rw [show (2) + (2) + 1 = 5 by lib_nat] at h
                        try rw [show (2) + (4) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (9))) (K.neg (K.mul (Zs K x (4)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (5) (2) (0)
                          try rw [show (2) + (0) + 1 + (5) = 8 by lib_nat] at h
                          try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                          try rw [show (2) + (5) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (11))) (K.neg (K.mul (Zs K x (6)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (5) (2) (2)
                          try rw [show (2) + (2) + 1 + (5) = 10 by lib_nat] at h
                          try rw [show (2) + (2) + 1 = 5 by lib_nat] at h
                          try rw [show (2) + (5) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (10))) (K.neg (K.mul (Zs K x (4)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (6) (2) (0)
                            try rw [show (2) + (0) + 1 + (6) = 9 by lib_nat] at h
                            try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                            try rw [show (2) + (6) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (12))) (K.neg (K.mul (Zs K x (6)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (6) (2) (2)
                            try rw [show (2) + (2) + 1 + (6) = 11 by lib_nat] at h
                            try rw [show (2) + (2) + 1 = 5 by lib_nat] at h
                            try rw [show (2) + (6) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (11))) (K.neg (K.mul (Zs K x (4)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (7) (2) (0)
                              try rw [show (2) + (0) + 1 + (7) = 10 by lib_nat] at h
                              try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                              try rw [show (2) + (7) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (13))) (K.neg (K.mul (Zs K x (6)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (7) (2) (2)
                              try rw [show (2) + (2) + 1 + (7) = 12 by lib_nat] at h
                              try rw [show (2) + (2) + 1 = 5 by lib_nat] at h
                              try rw [show (2) + (7) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (4)))))) := by
                                have h := A2.mk K O x hT (1) (2) (7)
                                try rw [show (2) + (7) + 1 + (1) = 11 by lib_nat] at h
                                try rw [show (2) + (7) + 1 = 10 by lib_nat] at h
                                try rw [show (2) + (1) = 3 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (6)))))) := by
                                have h := A2.mk K O x hT (3) (2) (7)
                                try rw [show (2) + (7) + 1 + (3) = 13 by lib_nat] at h
                                try rw [show (2) + (7) + 1 = 10 by lib_nat] at h
                                try rw [show (2) + (3) = 5 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (4)))))) := by
                                  have h := A2.mk K O x hT (1) (2) (8)
                                  try rw [show (2) + (8) + 1 + (1) = 12 by lib_nat] at h
                                  try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                                  try rw [show (2) + (1) = 3 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (6)))))) := by
                                  have h := A2.mk K O x hT (3) (2) (8)
                                  try rw [show (2) + (8) + 1 + (3) = 14 by lib_nat] at h
                                  try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                                  try rw [show (2) + (3) = 5 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (4)))))) := by
                                    have h := A2.mk K O x hT (1) (2) (9)
                                    try rw [show (2) + (9) + 1 + (1) = 13 by lib_nat] at h
                                    try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                                    try rw [show (2) + (1) = 3 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (6)))))) := by
                                    have h := A2.mk K O x hT (3) (2) (9)
                                    try rw [show (2) + (9) + 1 + (3) = 15 by lib_nat] at h
                                    try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                                    try rw [show (2) + (3) = 5 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (4)))))) := by
                                      have h := A2.mk K O x hT (1) (2) (10)
                                      try rw [show (2) + (10) + 1 + (1) = 14 by lib_nat] at h
                                      try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                      try rw [show (2) + (1) = 3 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (6)))))) := by
                                      have h := A2.mk K O x hT (3) (2) (10)
                                      try rw [show (2) + (10) + 1 + (3) = 16 by lib_nat] at h
                                      try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                      try rw [show (2) + (3) = 5 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (4)))))) := by
                                        have h := A2.mk K O x hT (1) (2) (11)
                                        try rw [show (2) + (11) + 1 + (1) = 15 by lib_nat] at h
                                        try rw [show (2) + (11) + 1 = 14 by lib_nat] at h
                                        try rw [show (2) + (1) = 3 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (6)))))) := by
                                        have h := A2.mk K O x hT (3) (2) (11)
                                        try rw [show (2) + (11) + 1 + (3) = 17 by lib_nat] at h
                                        try rw [show (2) + (11) + 1 = 14 by lib_nat] at h
                                        try rw [show (2) + (3) = 5 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (4)))))) := by
                                          have h := A2.mk K O x hT (1) (2) (12)
                                          try rw [show (2) + (12) + 1 + (1) = 16 by lib_nat] at h
                                          try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                          try rw [show (2) + (1) = 3 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (6)))))) := by
                                          have h := A2.mk K O x hT (3) (2) (12)
                                          try rw [show (2) + (12) + 1 + (3) = 18 by lib_nat] at h
                                          try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                          try rw [show (2) + (3) = 5 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (4)))))) := by
                                            have h := A2.mk K O x hT (1) (2) (13)
                                            try rw [show (2) + (13) + 1 + (1) = 17 by lib_nat] at h
                                            try rw [show (2) + (13) + 1 = 16 by lib_nat] at h
                                            try rw [show (2) + (1) = 3 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (6)))))) := by
                                            have h := A2.mk K O x hT (3) (2) (13)
                                            try rw [show (2) + (13) + 1 + (3) = 19 by lib_nat] at h
                                            try rw [show (2) + (13) + 1 = 16 by lib_nat] at h
                                            try rw [show (2) + (3) = 5 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          rw [show 0 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (Zs K x (w + 19)) (Zs K x (w + 21)))) (K.neg (K.mul (Zs K x (w + 18)) (K.add (Zs K x (4)) (Zs K x (6)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 19))) (K.neg (K.mul (Zs K x (4)) (Zs K x (w + 18)))))) := by
                                            have h := A2.mk K O x hT (w + 15) (2) (0)
                                            try rw [show (2) + (0) + 1 + (w + 15) = w + 18 by lib_nat] at h
                                            try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                                            try rw [show (2) + (w + 15) = w + 17 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 21))) (K.neg (K.mul (Zs K x (6)) (Zs K x (w + 18)))))) := by
                                            have h := A2.mk K O x hT (w + 15) (2) (2)
                                            try rw [show (2) + (2) + 1 + (w + 15) = w + 20 by lib_nat] at h
                                            try rw [show (2) + (2) + 1 = 5 by lib_nat] at h
                                            try rw [show (2) + (w + 15) = w + 17 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
            | succ i =>
              cases i with
              | zero =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul (Zs K x (5)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (8))) (K.neg (K.mul (Zs K x (6)) (Zs K x (6)))))) := by
                    have h := A2.mk K O x hT (2) (3) (1)
                    try rw [show (3) + (1) + 1 + (2) = 7 by lib_nat] at h
                    try rw [show (3) + (1) + 1 = 5 by lib_nat] at h
                    try rw [show (3) + (2) = 5 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (6))))) := A1.Dn K O x hD (4) (1) (4) (5) (6) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (7))) (K.neg (K.mul (Zs K x (5)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (2) (3) (0)
                      try rw [show (3) + (0) + 1 + (2) = 6 by lib_nat] at h
                      try rw [show (3) + (0) + 1 = 4 by lib_nat] at h
                      try rw [show (3) + (2) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (9))) (K.neg (K.mul (Zs K x (6)) (Zs K x (7)))))) := by
                      have h := A2.mk K O x hT (3) (3) (1)
                      try rw [show (3) + (1) + 1 + (3) = 8 by lib_nat] at h
                      try rw [show (3) + (1) + 1 = 5 by lib_nat] at h
                      try rw [show (3) + (3) = 6 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (8))) (K.neg (K.mul (Zs K x (5)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (3) (3) (0)
                        try rw [show (3) + (0) + 1 + (3) = 7 by lib_nat] at h
                        try rw [show (3) + (0) + 1 = 4 by lib_nat] at h
                        try rw [show (3) + (3) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (10))) (K.neg (K.mul (Zs K x (7)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (3) (3) (2)
                        try rw [show (3) + (2) + 1 + (3) = 9 by lib_nat] at h
                        try rw [show (3) + (2) + 1 = 6 by lib_nat] at h
                        try rw [show (3) + (3) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (9))) (K.neg (K.mul (Zs K x (5)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (4) (3) (0)
                          try rw [show (3) + (0) + 1 + (4) = 8 by lib_nat] at h
                          try rw [show (3) + (0) + 1 = 4 by lib_nat] at h
                          try rw [show (3) + (4) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (11))) (K.neg (K.mul (Zs K x (7)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (4) (3) (2)
                          try rw [show (3) + (2) + 1 + (4) = 10 by lib_nat] at h
                          try rw [show (3) + (2) + 1 = 6 by lib_nat] at h
                          try rw [show (3) + (4) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (10))) (K.neg (K.mul (Zs K x (5)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (5) (3) (0)
                            try rw [show (3) + (0) + 1 + (5) = 9 by lib_nat] at h
                            try rw [show (3) + (0) + 1 = 4 by lib_nat] at h
                            try rw [show (3) + (5) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (12))) (K.neg (K.mul (Zs K x (7)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (5) (3) (2)
                            try rw [show (3) + (2) + 1 + (5) = 11 by lib_nat] at h
                            try rw [show (3) + (2) + 1 = 6 by lib_nat] at h
                            try rw [show (3) + (5) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (11))) (K.neg (K.mul (Zs K x (5)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (6) (3) (0)
                              try rw [show (3) + (0) + 1 + (6) = 10 by lib_nat] at h
                              try rw [show (3) + (0) + 1 = 4 by lib_nat] at h
                              try rw [show (3) + (6) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (13))) (K.neg (K.mul (Zs K x (7)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (6) (3) (2)
                              try rw [show (3) + (2) + 1 + (6) = 12 by lib_nat] at h
                              try rw [show (3) + (2) + 1 = 6 by lib_nat] at h
                              try rw [show (3) + (6) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (12))) (K.neg (K.mul (Zs K x (5)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (7) (3) (0)
                                try rw [show (3) + (0) + 1 + (7) = 11 by lib_nat] at h
                                try rw [show (3) + (0) + 1 = 4 by lib_nat] at h
                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (14))) (K.neg (K.mul (Zs K x (7)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (7) (3) (2)
                                try rw [show (3) + (2) + 1 + (7) = 13 by lib_nat] at h
                                try rw [show (3) + (2) + 1 = 6 by lib_nat] at h
                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (5)))))) := by
                                  have h := A2.mk K O x hT (1) (3) (7)
                                  try rw [show (3) + (7) + 1 + (1) = 12 by lib_nat] at h
                                  try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                                  try rw [show (3) + (1) = 4 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (7)))))) := by
                                  have h := A2.mk K O x hT (3) (3) (7)
                                  try rw [show (3) + (7) + 1 + (3) = 14 by lib_nat] at h
                                  try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                                  try rw [show (3) + (3) = 6 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (5)))))) := by
                                    have h := A2.mk K O x hT (1) (3) (8)
                                    try rw [show (3) + (8) + 1 + (1) = 13 by lib_nat] at h
                                    try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                    try rw [show (3) + (1) = 4 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (7)))))) := by
                                    have h := A2.mk K O x hT (3) (3) (8)
                                    try rw [show (3) + (8) + 1 + (3) = 15 by lib_nat] at h
                                    try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                    try rw [show (3) + (3) = 6 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (5)))))) := by
                                      have h := A2.mk K O x hT (1) (3) (9)
                                      try rw [show (3) + (9) + 1 + (1) = 14 by lib_nat] at h
                                      try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                      try rw [show (3) + (1) = 4 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7)))))) := by
                                      have h := A2.mk K O x hT (3) (3) (9)
                                      try rw [show (3) + (9) + 1 + (3) = 16 by lib_nat] at h
                                      try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                      try rw [show (3) + (3) = 6 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (5)))))) := by
                                        have h := A2.mk K O x hT (1) (3) (10)
                                        try rw [show (3) + (10) + 1 + (1) = 15 by lib_nat] at h
                                        try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                        try rw [show (3) + (1) = 4 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (7)))))) := by
                                        have h := A2.mk K O x hT (3) (3) (10)
                                        try rw [show (3) + (10) + 1 + (3) = 17 by lib_nat] at h
                                        try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                        try rw [show (3) + (3) = 6 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (5)))))) := by
                                          have h := A2.mk K O x hT (1) (3) (11)
                                          try rw [show (3) + (11) + 1 + (1) = 16 by lib_nat] at h
                                          try rw [show (3) + (11) + 1 = 15 by lib_nat] at h
                                          try rw [show (3) + (1) = 4 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (7)))))) := by
                                          have h := A2.mk K O x hT (3) (3) (11)
                                          try rw [show (3) + (11) + 1 + (3) = 18 by lib_nat] at h
                                          try rw [show (3) + (11) + 1 = 15 by lib_nat] at h
                                          try rw [show (3) + (3) = 6 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (5)))))) := by
                                            have h := A2.mk K O x hT (1) (3) (12)
                                            try rw [show (3) + (12) + 1 + (1) = 17 by lib_nat] at h
                                            try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                            try rw [show (3) + (1) = 4 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (7)))))) := by
                                            have h := A2.mk K O x hT (3) (3) (12)
                                            try rw [show (3) + (12) + 1 + (3) = 19 by lib_nat] at h
                                            try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                            try rw [show (3) + (3) = 6 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (5)))))) := by
                                              have h := A2.mk K O x hT (1) (3) (13)
                                              try rw [show (3) + (13) + 1 + (1) = 18 by lib_nat] at h
                                              try rw [show (3) + (13) + 1 = 17 by lib_nat] at h
                                              try rw [show (3) + (1) = 4 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (7)))))) := by
                                              have h := A2.mk K O x hT (3) (3) (13)
                                              try rw [show (3) + (13) + 1 + (3) = 20 by lib_nat] at h
                                              try rw [show (3) + (13) + 1 = 17 by lib_nat] at h
                                              try rw [show (3) + (3) = 6 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (Zs K x (w + 20)) (Zs K x (w + 22)))) (K.neg (K.mul (Zs K x (w + 19)) (K.add (Zs K x (5)) (Zs K x (7)))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 20))) (K.neg (K.mul (Zs K x (5)) (Zs K x (w + 19)))))) := by
                                              have h := A2.mk K O x hT (w + 15) (3) (0)
                                              try rw [show (3) + (0) + 1 + (w + 15) = w + 19 by lib_nat] at h
                                              try rw [show (3) + (0) + 1 = 4 by lib_nat] at h
                                              try rw [show (3) + (w + 15) = w + 18 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 22))) (K.neg (K.mul (Zs K x (7)) (Zs K x (w + 19)))))) := by
                                              have h := A2.mk K O x hT (w + 15) (3) (2)
                                              try rw [show (3) + (2) + 1 + (w + 15) = w + 21 by lib_nat] at h
                                              try rw [show (3) + (2) + 1 = 6 by lib_nat] at h
                                              try rw [show (3) + (w + 15) = w + 18 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
              | succ i =>
                cases i with
                | zero =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (7)) (Zs K x (9)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (9))) (K.neg (K.mul (Zs K x (7)) (Zs K x (7)))))) := by
                      have h := A2.mk K O x hT (2) (4) (1)
                      try rw [show (4) + (1) + 1 + (2) = 8 by lib_nat] at h
                      try rw [show (4) + (1) + 1 = 6 by lib_nat] at h
                      try rw [show (4) + (2) = 6 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (7))))) := A1.Dn K O x hD (5) (1) (5) (6) (7) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (8))) (K.neg (K.mul (Zs K x (6)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (2) (4) (0)
                        try rw [show (4) + (0) + 1 + (2) = 7 by lib_nat] at h
                        try rw [show (4) + (0) + 1 = 5 by lib_nat] at h
                        try rw [show (4) + (2) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (10))) (K.neg (K.mul (Zs K x (7)) (Zs K x (8)))))) := by
                        have h := A2.mk K O x hT (3) (4) (1)
                        try rw [show (4) + (1) + 1 + (3) = 9 by lib_nat] at h
                        try rw [show (4) + (1) + 1 = 6 by lib_nat] at h
                        try rw [show (4) + (3) = 7 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (9))) (K.neg (K.mul (Zs K x (6)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (3) (4) (0)
                          try rw [show (4) + (0) + 1 + (3) = 8 by lib_nat] at h
                          try rw [show (4) + (0) + 1 = 5 by lib_nat] at h
                          try rw [show (4) + (3) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (11))) (K.neg (K.mul (Zs K x (8)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (3) (4) (2)
                          try rw [show (4) + (2) + 1 + (3) = 10 by lib_nat] at h
                          try rw [show (4) + (2) + 1 = 7 by lib_nat] at h
                          try rw [show (4) + (3) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (10))) (K.neg (K.mul (Zs K x (6)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (4) (4) (0)
                            try rw [show (4) + (0) + 1 + (4) = 9 by lib_nat] at h
                            try rw [show (4) + (0) + 1 = 5 by lib_nat] at h
                            try rw [show (4) + (4) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (12))) (K.neg (K.mul (Zs K x (8)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (4) (4) (2)
                            try rw [show (4) + (2) + 1 + (4) = 11 by lib_nat] at h
                            try rw [show (4) + (2) + 1 = 7 by lib_nat] at h
                            try rw [show (4) + (4) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (11))) (K.neg (K.mul (Zs K x (6)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (5) (4) (0)
                              try rw [show (4) + (0) + 1 + (5) = 10 by lib_nat] at h
                              try rw [show (4) + (0) + 1 = 5 by lib_nat] at h
                              try rw [show (4) + (5) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (13))) (K.neg (K.mul (Zs K x (8)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (5) (4) (2)
                              try rw [show (4) + (2) + 1 + (5) = 12 by lib_nat] at h
                              try rw [show (4) + (2) + 1 = 7 by lib_nat] at h
                              try rw [show (4) + (5) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (12))) (K.neg (K.mul (Zs K x (6)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (6) (4) (0)
                                try rw [show (4) + (0) + 1 + (6) = 11 by lib_nat] at h
                                try rw [show (4) + (0) + 1 = 5 by lib_nat] at h
                                try rw [show (4) + (6) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (14))) (K.neg (K.mul (Zs K x (8)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (6) (4) (2)
                                try rw [show (4) + (2) + 1 + (6) = 13 by lib_nat] at h
                                try rw [show (4) + (2) + 1 = 7 by lib_nat] at h
                                try rw [show (4) + (6) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (13))) (K.neg (K.mul (Zs K x (6)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (0)
                                  try rw [show (4) + (0) + 1 + (7) = 12 by lib_nat] at h
                                  try rw [show (4) + (0) + 1 = 5 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (15))) (K.neg (K.mul (Zs K x (8)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (2)
                                  try rw [show (4) + (2) + 1 + (7) = 14 by lib_nat] at h
                                  try rw [show (4) + (2) + 1 = 7 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (6)))))) := by
                                    have h := A2.mk K O x hT (1) (4) (7)
                                    try rw [show (4) + (7) + 1 + (1) = 13 by lib_nat] at h
                                    try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                                    try rw [show (4) + (1) = 5 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8)))))) := by
                                    have h := A2.mk K O x hT (3) (4) (7)
                                    try rw [show (4) + (7) + 1 + (3) = 15 by lib_nat] at h
                                    try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                                    try rw [show (4) + (3) = 7 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (6)))))) := by
                                      have h := A2.mk K O x hT (1) (4) (8)
                                      try rw [show (4) + (8) + 1 + (1) = 14 by lib_nat] at h
                                      try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                      try rw [show (4) + (1) = 5 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                                      have h := A2.mk K O x hT (3) (4) (8)
                                      try rw [show (4) + (8) + 1 + (3) = 16 by lib_nat] at h
                                      try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                      try rw [show (4) + (3) = 7 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (6)))))) := by
                                        have h := A2.mk K O x hT (1) (4) (9)
                                        try rw [show (4) + (9) + 1 + (1) = 15 by lib_nat] at h
                                        try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                        try rw [show (4) + (1) = 5 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (3) (4) (9)
                                        try rw [show (4) + (9) + 1 + (3) = 17 by lib_nat] at h
                                        try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                        try rw [show (4) + (3) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (6)))))) := by
                                          have h := A2.mk K O x hT (1) (4) (10)
                                          try rw [show (4) + (10) + 1 + (1) = 16 by lib_nat] at h
                                          try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                          try rw [show (4) + (1) = 5 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                                          have h := A2.mk K O x hT (3) (4) (10)
                                          try rw [show (4) + (10) + 1 + (3) = 18 by lib_nat] at h
                                          try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                          try rw [show (4) + (3) = 7 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (6)))))) := by
                                            have h := A2.mk K O x hT (1) (4) (11)
                                            try rw [show (4) + (11) + 1 + (1) = 17 by lib_nat] at h
                                            try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                            try rw [show (4) + (1) = 5 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                                            have h := A2.mk K O x hT (3) (4) (11)
                                            try rw [show (4) + (11) + 1 + (3) = 19 by lib_nat] at h
                                            try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                            try rw [show (4) + (3) = 7 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (6)))))) := by
                                              have h := A2.mk K O x hT (1) (4) (12)
                                              try rw [show (4) + (12) + 1 + (1) = 18 by lib_nat] at h
                                              try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                              try rw [show (4) + (1) = 5 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (3) (4) (12)
                                              try rw [show (4) + (12) + 1 + (3) = 20 by lib_nat] at h
                                              try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                              try rw [show (4) + (3) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (6)))))) := by
                                                have h := A2.mk K O x hT (1) (4) (13)
                                                try rw [show (4) + (13) + 1 + (1) = 19 by lib_nat] at h
                                                try rw [show (4) + (13) + 1 = 18 by lib_nat] at h
                                                try rw [show (4) + (1) = 5 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (3) (4) (13)
                                                try rw [show (4) + (13) + 1 + (3) = 21 by lib_nat] at h
                                                try rw [show (4) + (13) + 1 = 18 by lib_nat] at h
                                                try rw [show (4) + (3) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (Zs K x (w + 21)) (Zs K x (w + 23)))) (K.neg (K.mul (Zs K x (w + 20)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 21))) (K.neg (K.mul (Zs K x (6)) (Zs K x (w + 20)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (4) (0)
                                                try rw [show (4) + (0) + 1 + (w + 15) = w + 20 by lib_nat] at h
                                                try rw [show (4) + (0) + 1 = 5 by lib_nat] at h
                                                try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 23))) (K.neg (K.mul (Zs K x (8)) (Zs K x (w + 20)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (4) (2)
                                                try rw [show (4) + (2) + 1 + (w + 15) = w + 22 by lib_nat] at h
                                                try rw [show (4) + (2) + 1 = 7 by lib_nat] at h
                                                try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                | succ i =>
                  cases i with
                  | zero =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (8)) (Zs K x (10)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (10))) (K.neg (K.mul (Zs K x (8)) (Zs K x (8)))))) := by
                        have h := A2.mk K O x hT (2) (5) (1)
                        try rw [show (5) + (1) + 1 + (2) = 9 by lib_nat] at h
                        try rw [show (5) + (1) + 1 = 7 by lib_nat] at h
                        try rw [show (5) + (2) = 7 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (8))))) := A1.Dn K O x hD (6) (1) (6) (7) (8) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (9))) (K.neg (K.mul (Zs K x (7)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (2) (5) (0)
                          try rw [show (5) + (0) + 1 + (2) = 8 by lib_nat] at h
                          try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                          try rw [show (5) + (2) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (11))) (K.neg (K.mul (Zs K x (8)) (Zs K x (9)))))) := by
                          have h := A2.mk K O x hT (3) (5) (1)
                          try rw [show (5) + (1) + 1 + (3) = 10 by lib_nat] at h
                          try rw [show (5) + (1) + 1 = 7 by lib_nat] at h
                          try rw [show (5) + (3) = 8 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (10))) (K.neg (K.mul (Zs K x (7)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (3) (5) (0)
                            try rw [show (5) + (0) + 1 + (3) = 9 by lib_nat] at h
                            try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                            try rw [show (5) + (3) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (12))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (3) (5) (2)
                            try rw [show (5) + (2) + 1 + (3) = 11 by lib_nat] at h
                            try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                            try rw [show (5) + (3) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (11))) (K.neg (K.mul (Zs K x (7)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (4) (5) (0)
                              try rw [show (5) + (0) + 1 + (4) = 10 by lib_nat] at h
                              try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                              try rw [show (5) + (4) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (13))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (4) (5) (2)
                              try rw [show (5) + (2) + 1 + (4) = 12 by lib_nat] at h
                              try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                              try rw [show (5) + (4) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (12))) (K.neg (K.mul (Zs K x (7)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (5) (5) (0)
                                try rw [show (5) + (0) + 1 + (5) = 11 by lib_nat] at h
                                try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                                try rw [show (5) + (5) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (5) (5) (2)
                                try rw [show (5) + (2) + 1 + (5) = 13 by lib_nat] at h
                                try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                                try rw [show (5) + (5) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (13))) (K.neg (K.mul (Zs K x (7)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (6) (5) (0)
                                  try rw [show (5) + (0) + 1 + (6) = 12 by lib_nat] at h
                                  try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                                  try rw [show (5) + (6) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (6) (5) (2)
                                  try rw [show (5) + (2) + 1 + (6) = 14 by lib_nat] at h
                                  try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                                  try rw [show (5) + (6) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (14))) (K.neg (K.mul (Zs K x (7)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (0)
                                    try rw [show (5) + (0) + 1 + (7) = 13 by lib_nat] at h
                                    try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (2)
                                    try rw [show (5) + (2) + 1 + (7) = 15 by lib_nat] at h
                                    try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7)))))) := by
                                      have h := A2.mk K O x hT (1) (5) (7)
                                      try rw [show (5) + (7) + 1 + (1) = 14 by lib_nat] at h
                                      try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                      try rw [show (5) + (1) = 6 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9)))))) := by
                                      have h := A2.mk K O x hT (3) (5) (7)
                                      try rw [show (5) + (7) + 1 + (3) = 16 by lib_nat] at h
                                      try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                      try rw [show (5) + (3) = 8 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (7)))))) := by
                                        have h := A2.mk K O x hT (1) (5) (8)
                                        try rw [show (5) + (8) + 1 + (1) = 15 by lib_nat] at h
                                        try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                        try rw [show (5) + (1) = 6 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                                        have h := A2.mk K O x hT (3) (5) (8)
                                        try rw [show (5) + (8) + 1 + (3) = 17 by lib_nat] at h
                                        try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                        try rw [show (5) + (3) = 8 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (7)))))) := by
                                          have h := A2.mk K O x hT (1) (5) (9)
                                          try rw [show (5) + (9) + 1 + (1) = 16 by lib_nat] at h
                                          try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                          try rw [show (5) + (1) = 6 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                                          have h := A2.mk K O x hT (3) (5) (9)
                                          try rw [show (5) + (9) + 1 + (3) = 18 by lib_nat] at h
                                          try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                          try rw [show (5) + (3) = 8 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (7)))))) := by
                                            have h := A2.mk K O x hT (1) (5) (10)
                                            try rw [show (5) + (10) + 1 + (1) = 17 by lib_nat] at h
                                            try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                            try rw [show (5) + (1) = 6 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                                            have h := A2.mk K O x hT (3) (5) (10)
                                            try rw [show (5) + (10) + 1 + (3) = 19 by lib_nat] at h
                                            try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                            try rw [show (5) + (3) = 8 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (7)))))) := by
                                              have h := A2.mk K O x hT (1) (5) (11)
                                              try rw [show (5) + (11) + 1 + (1) = 18 by lib_nat] at h
                                              try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                              try rw [show (5) + (1) = 6 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (9)))))) := by
                                              have h := A2.mk K O x hT (3) (5) (11)
                                              try rw [show (5) + (11) + 1 + (3) = 20 by lib_nat] at h
                                              try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                              try rw [show (5) + (3) = 8 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (7)))))) := by
                                                have h := A2.mk K O x hT (1) (5) (12)
                                                try rw [show (5) + (12) + 1 + (1) = 19 by lib_nat] at h
                                                try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                                try rw [show (5) + (1) = 6 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (9)))))) := by
                                                have h := A2.mk K O x hT (3) (5) (12)
                                                try rw [show (5) + (12) + 1 + (3) = 21 by lib_nat] at h
                                                try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                                try rw [show (5) + (3) = 8 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (21)) (Zs K x (23)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (7)))))) := by
                                                  have h := A2.mk K O x hT (1) (5) (13)
                                                  try rw [show (5) + (13) + 1 + (1) = 20 by lib_nat] at h
                                                  try rw [show (5) + (13) + 1 = 19 by lib_nat] at h
                                                  try rw [show (5) + (1) = 6 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (20)) (Zs K x (9)))))) := by
                                                  have h := A2.mk K O x hT (3) (5) (13)
                                                  try rw [show (5) + (13) + 1 + (3) = 22 by lib_nat] at h
                                                  try rw [show (5) + (13) + 1 = 19 by lib_nat] at h
                                                  try rw [show (5) + (3) = 8 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (Zs K x (w + 22)) (Zs K x (w + 24)))) (K.neg (K.mul (Zs K x (w + 21)) (K.add (Zs K x (7)) (Zs K x (9)))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 22))) (K.neg (K.mul (Zs K x (7)) (Zs K x (w + 21)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (5) (0)
                                                  try rw [show (5) + (0) + 1 + (w + 15) = w + 21 by lib_nat] at h
                                                  try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                                                  try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 24))) (K.neg (K.mul (Zs K x (9)) (Zs K x (w + 21)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (5) (2)
                                                  try rw [show (5) + (2) + 1 + (w + 15) = w + 23 by lib_nat] at h
                                                  try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                                                  try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                  | succ i =>
                    cases i with
                    | zero =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (9)) (Zs K x (11)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (11))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9)))))) := by
                          have h := A2.mk K O x hT (2) (6) (1)
                          try rw [show (6) + (1) + 1 + (2) = 10 by lib_nat] at h
                          try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
                          try rw [show (6) + (2) = 8 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (9))))) := A1.Dn K O x hD (7) (1) (7) (8) (9) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (10))) (K.neg (K.mul (Zs K x (8)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (2) (6) (0)
                            try rw [show (6) + (0) + 1 + (2) = 9 by lib_nat] at h
                            try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                            try rw [show (6) + (2) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (12))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
                            have h := A2.mk K O x hT (3) (6) (1)
                            try rw [show (6) + (1) + 1 + (3) = 11 by lib_nat] at h
                            try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
                            try rw [show (6) + (3) = 9 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (11))) (K.neg (K.mul (Zs K x (8)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (3) (6) (0)
                              try rw [show (6) + (0) + 1 + (3) = 10 by lib_nat] at h
                              try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                              try rw [show (6) + (3) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (3) (6) (2)
                              try rw [show (6) + (2) + 1 + (3) = 12 by lib_nat] at h
                              try rw [show (6) + (2) + 1 = 9 by lib_nat] at h
                              try rw [show (6) + (3) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (12))) (K.neg (K.mul (Zs K x (8)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (4) (6) (0)
                                try rw [show (6) + (0) + 1 + (4) = 11 by lib_nat] at h
                                try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                                try rw [show (6) + (4) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (4) (6) (2)
                                try rw [show (6) + (2) + 1 + (4) = 13 by lib_nat] at h
                                try rw [show (6) + (2) + 1 = 9 by lib_nat] at h
                                try rw [show (6) + (4) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (13))) (K.neg (K.mul (Zs K x (8)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (5) (6) (0)
                                  try rw [show (6) + (0) + 1 + (5) = 12 by lib_nat] at h
                                  try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                                  try rw [show (6) + (5) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (5) (6) (2)
                                  try rw [show (6) + (2) + 1 + (5) = 14 by lib_nat] at h
                                  try rw [show (6) + (2) + 1 = 9 by lib_nat] at h
                                  try rw [show (6) + (5) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (14))) (K.neg (K.mul (Zs K x (8)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (6) (6) (0)
                                    try rw [show (6) + (0) + 1 + (6) = 13 by lib_nat] at h
                                    try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                                    try rw [show (6) + (6) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (6) (6) (2)
                                    try rw [show (6) + (2) + 1 + (6) = 15 by lib_nat] at h
                                    try rw [show (6) + (2) + 1 = 9 by lib_nat] at h
                                    try rw [show (6) + (6) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (15))) (K.neg (K.mul (Zs K x (8)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (7) (6) (0)
                                      try rw [show (6) + (0) + 1 + (7) = 14 by lib_nat] at h
                                      try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                                      try rw [show (6) + (7) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (7) (6) (2)
                                      try rw [show (6) + (2) + 1 + (7) = 16 by lib_nat] at h
                                      try rw [show (6) + (2) + 1 = 9 by lib_nat] at h
                                      try rw [show (6) + (7) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (1) (6) (7)
                                        try rw [show (6) + (7) + 1 + (1) = 15 by lib_nat] at h
                                        try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                        try rw [show (6) + (1) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                                        have h := A2.mk K O x hT (3) (6) (7)
                                        try rw [show (6) + (7) + 1 + (3) = 17 by lib_nat] at h
                                        try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                        try rw [show (6) + (3) = 9 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                                          have h := A2.mk K O x hT (1) (6) (8)
                                          try rw [show (6) + (8) + 1 + (1) = 16 by lib_nat] at h
                                          try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                                          try rw [show (6) + (1) = 7 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                                          have h := A2.mk K O x hT (3) (6) (8)
                                          try rw [show (6) + (8) + 1 + (3) = 18 by lib_nat] at h
                                          try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                                          try rw [show (6) + (3) = 9 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                                            have h := A2.mk K O x hT (1) (6) (9)
                                            try rw [show (6) + (9) + 1 + (1) = 17 by lib_nat] at h
                                            try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                            try rw [show (6) + (1) = 7 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                            have h := A2.mk K O x hT (3) (6) (9)
                                            try rw [show (6) + (9) + 1 + (3) = 19 by lib_nat] at h
                                            try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                            try rw [show (6) + (3) = 9 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (1) (6) (10)
                                              try rw [show (6) + (10) + 1 + (1) = 18 by lib_nat] at h
                                              try rw [show (6) + (10) + 1 = 17 by lib_nat] at h
                                              try rw [show (6) + (1) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                                              have h := A2.mk K O x hT (3) (6) (10)
                                              try rw [show (6) + (10) + 1 + (3) = 20 by lib_nat] at h
                                              try rw [show (6) + (10) + 1 = 17 by lib_nat] at h
                                              try rw [show (6) + (3) = 9 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (1) (6) (11)
                                                try rw [show (6) + (11) + 1 + (1) = 19 by lib_nat] at h
                                                try rw [show (6) + (11) + 1 = 18 by lib_nat] at h
                                                try rw [show (6) + (1) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10)))))) := by
                                                have h := A2.mk K O x hT (3) (6) (11)
                                                try rw [show (6) + (11) + 1 + (3) = 21 by lib_nat] at h
                                                try rw [show (6) + (11) + 1 = 18 by lib_nat] at h
                                                try rw [show (6) + (3) = 9 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (21)) (Zs K x (23)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (8)))))) := by
                                                  have h := A2.mk K O x hT (1) (6) (12)
                                                  try rw [show (6) + (12) + 1 + (1) = 20 by lib_nat] at h
                                                  try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                                  try rw [show (6) + (1) = 7 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (20)) (Zs K x (10)))))) := by
                                                  have h := A2.mk K O x hT (3) (6) (12)
                                                  try rw [show (6) + (12) + 1 + (3) = 22 by lib_nat] at h
                                                  try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                                  try rw [show (6) + (3) = 9 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (22)) (Zs K x (24)))) (K.neg (K.mul (Zs K x (21)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (8)))))) := by
                                                    have h := A2.mk K O x hT (1) (6) (13)
                                                    try rw [show (6) + (13) + 1 + (1) = 21 by lib_nat] at h
                                                    try rw [show (6) + (13) + 1 = 20 by lib_nat] at h
                                                    try rw [show (6) + (1) = 7 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (24))) (K.neg (K.mul (Zs K x (21)) (Zs K x (10)))))) := by
                                                    have h := A2.mk K O x hT (3) (6) (13)
                                                    try rw [show (6) + (13) + 1 + (3) = 23 by lib_nat] at h
                                                    try rw [show (6) + (13) + 1 = 20 by lib_nat] at h
                                                    try rw [show (6) + (3) = 9 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                | succ w =>
                                                  rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (K.add (Zs K x (w + 23)) (Zs K x (w + 25)))) (K.neg (K.mul (Zs K x (w + 22)) (K.add (Zs K x (8)) (Zs K x (10)))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 23))) (K.neg (K.mul (Zs K x (8)) (Zs K x (w + 22)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (6) (0)
                                                    try rw [show (6) + (0) + 1 + (w + 15) = w + 22 by lib_nat] at h
                                                    try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                                                    try rw [show (6) + (w + 15) = w + 21 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 25))) (K.neg (K.mul (Zs K x (10)) (Zs K x (w + 22)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (6) (2)
                                                    try rw [show (6) + (2) + 1 + (w + 15) = w + 24 by lib_nat] at h
                                                    try rw [show (6) + (2) + 1 = 9 by lib_nat] at h
                                                    try rw [show (6) + (w + 15) = w + 21 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                    | succ i =>
                      cases i with
                      | zero =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (10)) (Zs K x (12)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (12))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10)))))) := by
                            have h := A2.mk K O x hT (2) (7) (1)
                            try rw [show (7) + (1) + 1 + (2) = 11 by lib_nat] at h
                            try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                            try rw [show (7) + (2) = 9 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (10))))) := A1.Dn K O x hD (8) (1) (8) (9) (10) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (11))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (2) (7) (0)
                              try rw [show (7) + (0) + 1 + (2) = 10 by lib_nat] at h
                              try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                              try rw [show (7) + (2) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (3) (7) (1)
                              try rw [show (7) + (1) + 1 + (3) = 12 by lib_nat] at h
                              try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                              try rw [show (7) + (3) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (12))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (3) (7) (0)
                                try rw [show (7) + (0) + 1 + (3) = 11 by lib_nat] at h
                                try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                                try rw [show (7) + (3) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (3) (7) (2)
                                try rw [show (7) + (2) + 1 + (3) = 13 by lib_nat] at h
                                try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                                try rw [show (7) + (3) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (13))) (K.neg (K.mul (Zs K x (9)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (4) (7) (0)
                                  try rw [show (7) + (0) + 1 + (4) = 12 by lib_nat] at h
                                  try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                                  try rw [show (7) + (4) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (4) (7) (2)
                                  try rw [show (7) + (2) + 1 + (4) = 14 by lib_nat] at h
                                  try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                                  try rw [show (7) + (4) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (5) (7) (0)
                                    try rw [show (7) + (0) + 1 + (5) = 13 by lib_nat] at h
                                    try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                                    try rw [show (7) + (5) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (5) (7) (2)
                                    try rw [show (7) + (2) + 1 + (5) = 15 by lib_nat] at h
                                    try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                                    try rw [show (7) + (5) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (6) (7) (0)
                                      try rw [show (7) + (0) + 1 + (6) = 14 by lib_nat] at h
                                      try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                                      try rw [show (7) + (6) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (6) (7) (2)
                                      try rw [show (7) + (2) + 1 + (6) = 16 by lib_nat] at h
                                      try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                                      try rw [show (7) + (6) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (7) (7) (0)
                                        try rw [show (7) + (0) + 1 + (7) = 15 by lib_nat] at h
                                        try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                                        try rw [show (7) + (7) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (7) (7) (2)
                                        try rw [show (7) + (2) + 1 + (7) = 17 by lib_nat] at h
                                        try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                                        try rw [show (7) + (7) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                                          have h := A2.mk K O x hT (1) (7) (7)
                                          try rw [show (7) + (7) + 1 + (1) = 16 by lib_nat] at h
                                          try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                          try rw [show (7) + (1) = 8 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                                          have h := A2.mk K O x hT (3) (7) (7)
                                          try rw [show (7) + (7) + 1 + (3) = 18 by lib_nat] at h
                                          try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                          try rw [show (7) + (3) = 10 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                                            have h := A2.mk K O x hT (1) (7) (8)
                                            try rw [show (7) + (8) + 1 + (1) = 17 by lib_nat] at h
                                            try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                                            try rw [show (7) + (1) = 8 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                            have h := A2.mk K O x hT (3) (7) (8)
                                            try rw [show (7) + (8) + 1 + (3) = 19 by lib_nat] at h
                                            try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                                            try rw [show (7) + (3) = 10 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (9)))))) := by
                                              have h := A2.mk K O x hT (1) (7) (9)
                                              try rw [show (7) + (9) + 1 + (1) = 18 by lib_nat] at h
                                              try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                              try rw [show (7) + (1) = 8 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                              have h := A2.mk K O x hT (3) (7) (9)
                                              try rw [show (7) + (9) + 1 + (3) = 20 by lib_nat] at h
                                              try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                              try rw [show (7) + (3) = 10 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (9)))))) := by
                                                have h := A2.mk K O x hT (1) (7) (10)
                                                try rw [show (7) + (10) + 1 + (1) = 19 by lib_nat] at h
                                                try rw [show (7) + (10) + 1 = 18 by lib_nat] at h
                                                try rw [show (7) + (1) = 8 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                                have h := A2.mk K O x hT (3) (7) (10)
                                                try rw [show (7) + (10) + 1 + (3) = 21 by lib_nat] at h
                                                try rw [show (7) + (10) + 1 = 18 by lib_nat] at h
                                                try rw [show (7) + (3) = 10 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (21)) (Zs K x (23)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (9)))))) := by
                                                  have h := A2.mk K O x hT (1) (7) (11)
                                                  try rw [show (7) + (11) + 1 + (1) = 20 by lib_nat] at h
                                                  try rw [show (7) + (11) + 1 = 19 by lib_nat] at h
                                                  try rw [show (7) + (1) = 8 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (20)) (Zs K x (11)))))) := by
                                                  have h := A2.mk K O x hT (3) (7) (11)
                                                  try rw [show (7) + (11) + 1 + (3) = 22 by lib_nat] at h
                                                  try rw [show (7) + (11) + 1 = 19 by lib_nat] at h
                                                  try rw [show (7) + (3) = 10 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (22)) (Zs K x (24)))) (K.neg (K.mul (Zs K x (21)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (9)))))) := by
                                                    have h := A2.mk K O x hT (1) (7) (12)
                                                    try rw [show (7) + (12) + 1 + (1) = 21 by lib_nat] at h
                                                    try rw [show (7) + (12) + 1 = 20 by lib_nat] at h
                                                    try rw [show (7) + (1) = 8 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (24))) (K.neg (K.mul (Zs K x (21)) (Zs K x (11)))))) := by
                                                    have h := A2.mk K O x hT (3) (7) (12)
                                                    try rw [show (7) + (12) + 1 + (3) = 23 by lib_nat] at h
                                                    try rw [show (7) + (12) + 1 = 20 by lib_nat] at h
                                                    try rw [show (7) + (3) = 10 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (23)) (Zs K x (25)))) (K.neg (K.mul (Zs K x (22)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (9)))))) := by
                                                      have h := A2.mk K O x hT (1) (7) (13)
                                                      try rw [show (7) + (13) + 1 + (1) = 22 by lib_nat] at h
                                                      try rw [show (7) + (13) + 1 = 21 by lib_nat] at h
                                                      try rw [show (7) + (1) = 8 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (25))) (K.neg (K.mul (Zs K x (22)) (Zs K x (11)))))) := by
                                                      have h := A2.mk K O x hT (3) (7) (13)
                                                      try rw [show (7) + (13) + 1 + (3) = 24 by lib_nat] at h
                                                      try rw [show (7) + (13) + 1 = 21 by lib_nat] at h
                                                      try rw [show (7) + (3) = 10 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                  | succ w =>
                                                    rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (K.add (Zs K x (w + 24)) (Zs K x (w + 26)))) (K.neg (K.mul (Zs K x (w + 23)) (K.add (Zs K x (9)) (Zs K x (11)))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (w + 24))) (K.neg (K.mul (Zs K x (9)) (Zs K x (w + 23)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (7) (0)
                                                      try rw [show (7) + (0) + 1 + (w + 15) = w + 23 by lib_nat] at h
                                                      try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                                                      try rw [show (7) + (w + 15) = w + 22 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (11)) (Zs K x (w + 23)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (7) (2)
                                                      try rw [show (7) + (2) + 1 + (w + 15) = w + 25 by lib_nat] at h
                                                      try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                                                      try rw [show (7) + (w + 15) = w + 22 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                      | succ i =>
                        cases i with
                        | zero =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (11)) (Zs K x (13)))) (K.neg (K.mul (Zs K x (10)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (13))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (2) (8) (1)
                              try rw [show (8) + (1) + 1 + (2) = 12 by lib_nat] at h
                              try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                              try rw [show (8) + (2) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (11))))) := A1.Dn K O x hD (9) (1) (9) (10) (11) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (12))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (2) (8) (0)
                                try rw [show (8) + (0) + 1 + (2) = 11 by lib_nat] at h
                                try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                                try rw [show (8) + (2) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                                have h := A2.mk K O x hT (3) (8) (1)
                                try rw [show (8) + (1) + 1 + (3) = 13 by lib_nat] at h
                                try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                                try rw [show (8) + (3) = 11 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (3) (8) (0)
                                  try rw [show (8) + (0) + 1 + (3) = 12 by lib_nat] at h
                                  try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                                  try rw [show (8) + (3) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (3) (8) (2)
                                  try rw [show (8) + (2) + 1 + (3) = 14 by lib_nat] at h
                                  try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                                  try rw [show (8) + (3) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (4) (8) (0)
                                    try rw [show (8) + (0) + 1 + (4) = 13 by lib_nat] at h
                                    try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                                    try rw [show (8) + (4) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (4) (8) (2)
                                    try rw [show (8) + (2) + 1 + (4) = 15 by lib_nat] at h
                                    try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                                    try rw [show (8) + (4) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (5) (8) (0)
                                      try rw [show (8) + (0) + 1 + (5) = 14 by lib_nat] at h
                                      try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                                      try rw [show (8) + (5) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (5) (8) (2)
                                      try rw [show (8) + (2) + 1 + (5) = 16 by lib_nat] at h
                                      try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                                      try rw [show (8) + (5) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (6) (8) (0)
                                        try rw [show (8) + (0) + 1 + (6) = 15 by lib_nat] at h
                                        try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                                        try rw [show (8) + (6) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (6) (8) (2)
                                        try rw [show (8) + (2) + 1 + (6) = 17 by lib_nat] at h
                                        try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                                        try rw [show (8) + (6) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (7) (8) (0)
                                          try rw [show (8) + (0) + 1 + (7) = 16 by lib_nat] at h
                                          try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                                          try rw [show (8) + (7) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (7) (8) (2)
                                          try rw [show (8) + (2) + 1 + (7) = 18 by lib_nat] at h
                                          try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                                          try rw [show (8) + (7) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                            have h := A2.mk K O x hT (1) (8) (7)
                                            try rw [show (8) + (7) + 1 + (1) = 17 by lib_nat] at h
                                            try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                            try rw [show (8) + (1) = 9 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                                            have h := A2.mk K O x hT (3) (8) (7)
                                            try rw [show (8) + (7) + 1 + (3) = 19 by lib_nat] at h
                                            try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                            try rw [show (8) + (3) = 11 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                                              have h := A2.mk K O x hT (1) (8) (8)
                                              try rw [show (8) + (8) + 1 + (1) = 18 by lib_nat] at h
                                              try rw [show (8) + (8) + 1 = 17 by lib_nat] at h
                                              try rw [show (8) + (1) = 9 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                                              have h := A2.mk K O x hT (3) (8) (8)
                                              try rw [show (8) + (8) + 1 + (3) = 20 by lib_nat] at h
                                              try rw [show (8) + (8) + 1 = 17 by lib_nat] at h
                                              try rw [show (8) + (3) = 11 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10)))))) := by
                                                have h := A2.mk K O x hT (1) (8) (9)
                                                try rw [show (8) + (9) + 1 + (1) = 19 by lib_nat] at h
                                                try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                                try rw [show (8) + (1) = 9 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                                have h := A2.mk K O x hT (3) (8) (9)
                                                try rw [show (8) + (9) + 1 + (3) = 21 by lib_nat] at h
                                                try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                                try rw [show (8) + (3) = 11 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (21)) (Zs K x (23)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (10)))))) := by
                                                  have h := A2.mk K O x hT (1) (8) (10)
                                                  try rw [show (8) + (10) + 1 + (1) = 20 by lib_nat] at h
                                                  try rw [show (8) + (10) + 1 = 19 by lib_nat] at h
                                                  try rw [show (8) + (1) = 9 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (20)) (Zs K x (12)))))) := by
                                                  have h := A2.mk K O x hT (3) (8) (10)
                                                  try rw [show (8) + (10) + 1 + (3) = 22 by lib_nat] at h
                                                  try rw [show (8) + (10) + 1 = 19 by lib_nat] at h
                                                  try rw [show (8) + (3) = 11 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (22)) (Zs K x (24)))) (K.neg (K.mul (Zs K x (21)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (10)))))) := by
                                                    have h := A2.mk K O x hT (1) (8) (11)
                                                    try rw [show (8) + (11) + 1 + (1) = 21 by lib_nat] at h
                                                    try rw [show (8) + (11) + 1 = 20 by lib_nat] at h
                                                    try rw [show (8) + (1) = 9 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (21)) (Zs K x (12)))))) := by
                                                    have h := A2.mk K O x hT (3) (8) (11)
                                                    try rw [show (8) + (11) + 1 + (3) = 23 by lib_nat] at h
                                                    try rw [show (8) + (11) + 1 = 20 by lib_nat] at h
                                                    try rw [show (8) + (3) = 11 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (23)) (Zs K x (25)))) (K.neg (K.mul (Zs K x (22)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (10)))))) := by
                                                      have h := A2.mk K O x hT (1) (8) (12)
                                                      try rw [show (8) + (12) + 1 + (1) = 22 by lib_nat] at h
                                                      try rw [show (8) + (12) + 1 = 21 by lib_nat] at h
                                                      try rw [show (8) + (1) = 9 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (25))) (K.neg (K.mul (Zs K x (22)) (Zs K x (12)))))) := by
                                                      have h := A2.mk K O x hT (3) (8) (12)
                                                      try rw [show (8) + (12) + 1 + (3) = 24 by lib_nat] at h
                                                      try rw [show (8) + (12) + 1 = 21 by lib_nat] at h
                                                      try rw [show (8) + (3) = 11 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (24)) (Zs K x (26)))) (K.neg (K.mul (Zs K x (23)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (10)))))) := by
                                                        have h := A2.mk K O x hT (1) (8) (13)
                                                        try rw [show (8) + (13) + 1 + (1) = 23 by lib_nat] at h
                                                        try rw [show (8) + (13) + 1 = 22 by lib_nat] at h
                                                        try rw [show (8) + (1) = 9 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (26))) (K.neg (K.mul (Zs K x (23)) (Zs K x (12)))))) := by
                                                        have h := A2.mk K O x hT (3) (8) (13)
                                                        try rw [show (8) + (13) + 1 + (3) = 25 by lib_nat] at h
                                                        try rw [show (8) + (13) + 1 = 22 by lib_nat] at h
                                                        try rw [show (8) + (3) = 11 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                    | succ w =>
                                                      rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (K.add (Zs K x (w + 25)) (Zs K x (w + 27)))) (K.neg (K.mul (Zs K x (w + 24)) (K.add (Zs K x (10)) (Zs K x (12)))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (w + 25))) (K.neg (K.mul (Zs K x (10)) (Zs K x (w + 24)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (8) (0)
                                                        try rw [show (8) + (0) + 1 + (w + 15) = w + 24 by lib_nat] at h
                                                        try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                                                        try rw [show (8) + (w + 15) = w + 23 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (12)) (Zs K x (w + 24)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (8) (2)
                                                        try rw [show (8) + (2) + 1 + (w + 15) = w + 26 by lib_nat] at h
                                                        try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                                                        try rw [show (8) + (w + 15) = w + 23 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ i =>
                          cases i with
                          | zero =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (12)) (Zs K x (14)))) (K.neg (K.mul (Zs K x (11)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (14))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12)))))) := by
                                have h := A2.mk K O x hT (2) (9) (1)
                                try rw [show (9) + (1) + 1 + (2) = 13 by lib_nat] at h
                                try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                                try rw [show (9) + (2) = 11 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (12))))) := A1.Dn K O x hD (10) (1) (10) (11) (12) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (13)) (Zs K x (15)))) (K.neg (K.mul (Zs K x (12)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (13))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (2) (9) (0)
                                  try rw [show (9) + (0) + 1 + (2) = 12 by lib_nat] at h
                                  try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                                  try rw [show (9) + (2) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                                  have h := A2.mk K O x hT (3) (9) (1)
                                  try rw [show (9) + (1) + 1 + (3) = 14 by lib_nat] at h
                                  try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                                  try rw [show (9) + (3) = 12 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (14)) (Zs K x (16)))) (K.neg (K.mul (Zs K x (13)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (3) (9) (0)
                                    try rw [show (9) + (0) + 1 + (3) = 13 by lib_nat] at h
                                    try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                                    try rw [show (9) + (3) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (3) (9) (2)
                                    try rw [show (9) + (2) + 1 + (3) = 15 by lib_nat] at h
                                    try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                                    try rw [show (9) + (3) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (15)) (Zs K x (17)))) (K.neg (K.mul (Zs K x (14)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (4) (9) (0)
                                      try rw [show (9) + (0) + 1 + (4) = 14 by lib_nat] at h
                                      try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                                      try rw [show (9) + (4) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (4) (9) (2)
                                      try rw [show (9) + (2) + 1 + (4) = 16 by lib_nat] at h
                                      try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                                      try rw [show (9) + (4) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (16)) (Zs K x (18)))) (K.neg (K.mul (Zs K x (15)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (5) (9) (0)
                                        try rw [show (9) + (0) + 1 + (5) = 15 by lib_nat] at h
                                        try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                                        try rw [show (9) + (5) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (5) (9) (2)
                                        try rw [show (9) + (2) + 1 + (5) = 17 by lib_nat] at h
                                        try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                                        try rw [show (9) + (5) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (17)) (Zs K x (19)))) (K.neg (K.mul (Zs K x (16)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (6) (9) (0)
                                          try rw [show (9) + (0) + 1 + (6) = 16 by lib_nat] at h
                                          try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                                          try rw [show (9) + (6) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (6) (9) (2)
                                          try rw [show (9) + (2) + 1 + (6) = 18 by lib_nat] at h
                                          try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                                          try rw [show (9) + (6) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (18)) (Zs K x (20)))) (K.neg (K.mul (Zs K x (17)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (7) (9) (0)
                                            try rw [show (9) + (0) + 1 + (7) = 17 by lib_nat] at h
                                            try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                                            try rw [show (9) + (7) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (7) (9) (2)
                                            try rw [show (9) + (2) + 1 + (7) = 19 by lib_nat] at h
                                            try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                                            try rw [show (9) + (7) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (19)) (Zs K x (21)))) (K.neg (K.mul (Zs K x (18)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                              have h := A2.mk K O x hT (1) (9) (7)
                                              try rw [show (9) + (7) + 1 + (1) = 18 by lib_nat] at h
                                              try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                              try rw [show (9) + (1) = 10 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13)))))) := by
                                              have h := A2.mk K O x hT (3) (9) (7)
                                              try rw [show (9) + (7) + 1 + (3) = 20 by lib_nat] at h
                                              try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                              try rw [show (9) + (3) = 12 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (20)) (Zs K x (22)))) (K.neg (K.mul (Zs K x (19)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                                have h := A2.mk K O x hT (1) (9) (8)
                                                try rw [show (9) + (8) + 1 + (1) = 19 by lib_nat] at h
                                                try rw [show (9) + (8) + 1 = 18 by lib_nat] at h
                                                try rw [show (9) + (1) = 10 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                                have h := A2.mk K O x hT (3) (9) (8)
                                                try rw [show (9) + (8) + 1 + (3) = 21 by lib_nat] at h
                                                try rw [show (9) + (8) + 1 = 18 by lib_nat] at h
                                                try rw [show (9) + (3) = 12 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (21)) (Zs K x (23)))) (K.neg (K.mul (Zs K x (20)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (11)))))) := by
                                                  have h := A2.mk K O x hT (1) (9) (9)
                                                  try rw [show (9) + (9) + 1 + (1) = 20 by lib_nat] at h
                                                  try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                                  try rw [show (9) + (1) = 10 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (23))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                                  have h := A2.mk K O x hT (3) (9) (9)
                                                  try rw [show (9) + (9) + 1 + (3) = 22 by lib_nat] at h
                                                  try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                                  try rw [show (9) + (3) = 12 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (22)) (Zs K x (24)))) (K.neg (K.mul (Zs K x (21)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (11)))))) := by
                                                    have h := A2.mk K O x hT (1) (9) (10)
                                                    try rw [show (9) + (10) + 1 + (1) = 21 by lib_nat] at h
                                                    try rw [show (9) + (10) + 1 = 20 by lib_nat] at h
                                                    try rw [show (9) + (1) = 10 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (21)) (Zs K x (13)))))) := by
                                                    have h := A2.mk K O x hT (3) (9) (10)
                                                    try rw [show (9) + (10) + 1 + (3) = 23 by lib_nat] at h
                                                    try rw [show (9) + (10) + 1 = 20 by lib_nat] at h
                                                    try rw [show (9) + (3) = 12 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (23)) (Zs K x (25)))) (K.neg (K.mul (Zs K x (22)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (11)))))) := by
                                                      have h := A2.mk K O x hT (1) (9) (11)
                                                      try rw [show (9) + (11) + 1 + (1) = 22 by lib_nat] at h
                                                      try rw [show (9) + (11) + 1 = 21 by lib_nat] at h
                                                      try rw [show (9) + (1) = 10 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (22)) (Zs K x (13)))))) := by
                                                      have h := A2.mk K O x hT (3) (9) (11)
                                                      try rw [show (9) + (11) + 1 + (3) = 24 by lib_nat] at h
                                                      try rw [show (9) + (11) + 1 = 21 by lib_nat] at h
                                                      try rw [show (9) + (3) = 12 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (24)) (Zs K x (26)))) (K.neg (K.mul (Zs K x (23)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (11)))))) := by
                                                        have h := A2.mk K O x hT (1) (9) (12)
                                                        try rw [show (9) + (12) + 1 + (1) = 23 by lib_nat] at h
                                                        try rw [show (9) + (12) + 1 = 22 by lib_nat] at h
                                                        try rw [show (9) + (1) = 10 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (26))) (K.neg (K.mul (Zs K x (23)) (Zs K x (13)))))) := by
                                                        have h := A2.mk K O x hT (3) (9) (12)
                                                        try rw [show (9) + (12) + 1 + (3) = 25 by lib_nat] at h
                                                        try rw [show (9) + (12) + 1 = 22 by lib_nat] at h
                                                        try rw [show (9) + (3) = 12 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (25)) (Zs K x (27)))) (K.neg (K.mul (Zs K x (24)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (11)))))) := by
                                                          have h := A2.mk K O x hT (1) (9) (13)
                                                          try rw [show (9) + (13) + 1 + (1) = 24 by lib_nat] at h
                                                          try rw [show (9) + (13) + 1 = 23 by lib_nat] at h
                                                          try rw [show (9) + (1) = 10 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (27))) (K.neg (K.mul (Zs K x (24)) (Zs K x (13)))))) := by
                                                          have h := A2.mk K O x hT (3) (9) (13)
                                                          try rw [show (9) + (13) + 1 + (3) = 26 by lib_nat] at h
                                                          try rw [show (9) + (13) + 1 = 23 by lib_nat] at h
                                                          try rw [show (9) + (3) = 12 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                      | succ w =>
                                                        rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (K.add (Zs K x (w + 26)) (Zs K x (w + 28)))) (K.neg (K.mul (Zs K x (w + 25)) (K.add (Zs K x (11)) (Zs K x (13)))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (11)) (Zs K x (w + 25)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (9) (0)
                                                          try rw [show (9) + (0) + 1 + (w + 15) = w + 25 by lib_nat] at h
                                                          try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                                                          try rw [show (9) + (w + 15) = w + 24 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (13)) (Zs K x (w + 25)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (9) (2)
                                                          try rw [show (9) + (2) + 1 + (w + 15) = w + 27 by lib_nat] at h
                                                          try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                                                          try rw [show (9) + (w + 15) = w + 24 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ a =>
                            cases w with
                            | zero =>
                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0 + 1 = a + 14 by lib_nat]
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 13)) (Zs K x (a + 15)))) (K.neg (K.mul (Zs K x (a + 12)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 13))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 12)))))) := by
                                have h := A2.mk K O x hT (1) (a + 10) (0)
                                try rw [show (a + 10) + (0) + 1 + (1) = a + 12 by lib_nat] at h
                                try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                try rw [show (a + 10) + (1) = a + 11 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 15))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 14)))))) := by
                                have h := A2.mk K O x hT (3) (a + 10) (0)
                                try rw [show (a + 10) + (0) + 1 + (3) = a + 14 by lib_nat] at h
                                try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                try rw [show (a + 10) + (3) = a + 13 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 14)) (Zs K x (a + 16)))) (K.neg (K.mul (Zs K x (a + 13)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 14))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 13)))))) := by
                                  have h := A2.mk K O x hT (2) (a + 10) (0)
                                  try rw [show (a + 10) + (0) + 1 + (2) = a + 13 by lib_nat] at h
                                  try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                  try rw [show (a + 10) + (2) = a + 12 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 16))) (K.neg (K.mul (Zs K x (a + 13)) (Zs K x (a + 14)))))) := by
                                  have h := A2.mk K O x hT (3) (a + 10) (1)
                                  try rw [show (a + 10) + (1) + 1 + (3) = a + 15 by lib_nat] at h
                                  try rw [show (a + 10) + (1) + 1 = a + 12 by lib_nat] at h
                                  try rw [show (a + 10) + (3) = a + 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 15)) (Zs K x (a + 17)))) (K.neg (K.mul (Zs K x (a + 14)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 15))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 14)))))) := by
                                    have h := A2.mk K O x hT (3) (a + 10) (0)
                                    try rw [show (a + 10) + (0) + 1 + (3) = a + 14 by lib_nat] at h
                                    try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                    try rw [show (a + 10) + (3) = a + 13 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 17))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 14)))))) := by
                                    have h := A2.mk K O x hT (3) (a + 10) (2)
                                    try rw [show (a + 10) + (2) + 1 + (3) = a + 16 by lib_nat] at h
                                    try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                    try rw [show (a + 10) + (3) = a + 13 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1) + 1 = a + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 16)) (Zs K x (a + 18)))) (K.neg (K.mul (Zs K x (a + 15)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 16))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 15)))))) := by
                                      have h := A2.mk K O x hT (4) (a + 10) (0)
                                      try rw [show (a + 10) + (0) + 1 + (4) = a + 15 by lib_nat] at h
                                      try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                      try rw [show (a + 10) + (4) = a + 14 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 18))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 15)))))) := by
                                      have h := A2.mk K O x hT (4) (a + 10) (2)
                                      try rw [show (a + 10) + (2) + 1 + (4) = a + 17 by lib_nat] at h
                                      try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                      try rw [show (a + 10) + (4) = a + 14 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1) + 1 = a + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 17)) (Zs K x (a + 19)))) (K.neg (K.mul (Zs K x (a + 16)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 17))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 16)))))) := by
                                        have h := A2.mk K O x hT (5) (a + 10) (0)
                                        try rw [show (a + 10) + (0) + 1 + (5) = a + 16 by lib_nat] at h
                                        try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                        try rw [show (a + 10) + (5) = a + 15 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 19))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 16)))))) := by
                                        have h := A2.mk K O x hT (5) (a + 10) (2)
                                        try rw [show (a + 10) + (2) + 1 + (5) = a + 18 by lib_nat] at h
                                        try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                        try rw [show (a + 10) + (5) = a + 15 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1) + 1 = a + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 18)) (Zs K x (a + 20)))) (K.neg (K.mul (Zs K x (a + 17)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 18))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 17)))))) := by
                                          have h := A2.mk K O x hT (6) (a + 10) (0)
                                          try rw [show (a + 10) + (0) + 1 + (6) = a + 17 by lib_nat] at h
                                          try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                          try rw [show (a + 10) + (6) = a + 16 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 20))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 17)))))) := by
                                          have h := A2.mk K O x hT (6) (a + 10) (2)
                                          try rw [show (a + 10) + (2) + 1 + (6) = a + 19 by lib_nat] at h
                                          try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                          try rw [show (a + 10) + (6) = a + 16 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 19)) (Zs K x (a + 21)))) (K.neg (K.mul (Zs K x (a + 18)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 19))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 18)))))) := by
                                            have h := A2.mk K O x hT (7) (a + 10) (0)
                                            try rw [show (a + 10) + (0) + 1 + (7) = a + 18 by lib_nat] at h
                                            try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                            try rw [show (a + 10) + (7) = a + 17 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 18)))))) := by
                                            have h := A2.mk K O x hT (7) (a + 10) (2)
                                            try rw [show (a + 10) + (2) + 1 + (7) = a + 20 by lib_nat] at h
                                            try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                            try rw [show (a + 10) + (7) = a + 17 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 20)) (Zs K x (a + 22)))) (K.neg (K.mul (Zs K x (a + 19)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 20))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 19)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 10) (0)
                                              try rw [show (a + 10) + (0) + 1 + (8) = a + 19 by lib_nat] at h
                                              try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                              try rw [show (a + 10) + (8) = a + 18 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 19)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 10) (2)
                                              try rw [show (a + 10) + (2) + 1 + (8) = a + 21 by lib_nat] at h
                                              try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                              try rw [show (a + 10) + (8) = a + 18 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 21)) (Zs K x (a + 23)))) (K.neg (K.mul (Zs K x (a + 20)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 20)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 10) (0)
                                                try rw [show (a + 10) + (0) + 1 + (9) = a + 20 by lib_nat] at h
                                                try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                                try rw [show (a + 10) + (9) = a + 19 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 20)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 10) (2)
                                                try rw [show (a + 10) + (2) + 1 + (9) = a + 22 by lib_nat] at h
                                                try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                                try rw [show (a + 10) + (9) = a + 19 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 22)) (Zs K x (a + 24)))) (K.neg (K.mul (Zs K x (a + 21)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 21)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 10) (0)
                                                  try rw [show (a + 10) + (0) + 1 + (10) = a + 21 by lib_nat] at h
                                                  try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                                  try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 21)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 10) (2)
                                                  try rw [show (a + 10) + (2) + 1 + (10) = a + 23 by lib_nat] at h
                                                  try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                                  try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 23)) (Zs K x (a + 25)))) (K.neg (K.mul (Zs K x (a + 22)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 22)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 10) (0)
                                                    try rw [show (a + 10) + (0) + 1 + (11) = a + 22 by lib_nat] at h
                                                    try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                                    try rw [show (a + 10) + (11) = a + 21 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 22)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 10) (2)
                                                    try rw [show (a + 10) + (2) + 1 + (11) = a + 24 by lib_nat] at h
                                                    try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                                    try rw [show (a + 10) + (11) = a + 21 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 24)) (Zs K x (a + 26)))) (K.neg (K.mul (Zs K x (a + 23)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 23)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 10) (0)
                                                      try rw [show (a + 10) + (0) + 1 + (12) = a + 23 by lib_nat] at h
                                                      try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                                      try rw [show (a + 10) + (12) = a + 22 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 23)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 10) (2)
                                                      try rw [show (a + 10) + (2) + 1 + (12) = a + 25 by lib_nat] at h
                                                      try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                                      try rw [show (a + 10) + (12) = a + 22 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 25)) (Zs K x (a + 27)))) (K.neg (K.mul (Zs K x (a + 24)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 24)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 10) (0)
                                                        try rw [show (a + 10) + (0) + 1 + (13) = a + 24 by lib_nat] at h
                                                        try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                                        try rw [show (a + 10) + (13) = a + 23 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 24)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 10) (2)
                                                        try rw [show (a + 10) + (2) + 1 + (13) = a + 26 by lib_nat] at h
                                                        try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                                        try rw [show (a + 10) + (13) = a + 23 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + 26)) (Zs K x (a + 28)))) (K.neg (K.mul (Zs K x (a + 25)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 25)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 10) (0)
                                                          try rw [show (a + 10) + (0) + 1 + (14) = a + 25 by lib_nat] at h
                                                          try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                                          try rw [show (a + 10) + (14) = a + 24 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 25)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 10) (2)
                                                          try rw [show (a + 10) + (2) + 1 + (14) = a + 27 by lib_nat] at h
                                                          try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                                          try rw [show (a + 10) + (14) = a + 24 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                      | succ w =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + w + 28 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (K.add (Zs K x (a + w + 27)) (Zs K x (a + w + 29)))) (K.neg (K.mul (Zs K x (a + w + 26)) (K.add (Zs K x (a + 12)) (Zs K x (a + 14)))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + w + 27))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + w + 26)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 10) (0)
                                                          try rw [show (a + 10) + (0) + 1 + (w + 15) = a + w + 26 by lib_nat] at h
                                                          try rw [show (a + 10) + (0) + 1 = a + 11 by lib_nat] at h
                                                          try rw [show (a + 10) + (w + 15) = a + w + 25 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + w + 29))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + w + 26)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 10) (2)
                                                          try rw [show (a + 10) + (2) + 1 + (w + 15) = a + w + 28 by lib_nat] at h
                                                          try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                                          try rw [show (a + 10) + (w + 15) = a + w + 25 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)

end signs

end GenA7
