/-
  ym/GenA7S08 — T45, G54: part of the generated proof of (A) (GenA7 split by cert/A/gen/split_gen.py).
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
theorem sg8 (i w : Nat) : O.le K.zero (K.neg (Lagrange.minor K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x)))))) (fun i => x (i + 7)) i (i + w + 1))) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (9))) (K.neg (K.mul K.zero (Zs K x (8))))))
      exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (10))) (K.neg (K.mul K.zero (Zs K x (8))))))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (11))) (K.neg (K.mul K.zero (Zs K x (8))))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (12))) (K.neg (K.mul K.zero (Zs K x (8))))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (13))) (K.neg (K.mul K.zero (Zs K x (8))))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (14))) (K.neg (K.mul (Zs K x (1)) (Zs K x (8))))))
                have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (0)) (hx (7))
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (15))) (K.neg (K.mul (Zs K x (2)) (Zs K x (8))))))
                  have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (1)) (hx (7))
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (16))) (K.neg (K.mul (Zs K x (3)) (Zs K x (8))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (2)) (hx (7))
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (17))) (K.neg (K.mul (Zs K x (4)) (Zs K x (8))))))
                      have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (3)) (hx (7))
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (18))) (K.neg (K.mul (Zs K x (5)) (Zs K x (8))))))
                        have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (8))))))
                          have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (8))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (8))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (7)) (hx (7))
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (8))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                rw [show 0 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 23))) (K.neg (K.mul (Zs K x (w + 10)) (Zs K x (8))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (w + 10))) := O.mul_nonneg _ _ (hx (7)) (hx (w + 9))
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (10))) (K.neg (K.mul K.zero (Zs K x (9))))))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (11))) (K.neg (K.mul K.zero (Zs K x (9))))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (12))) (K.neg (K.mul K.zero (Zs K x (9))))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (13))) (K.neg (K.mul K.zero (Zs K x (9))))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (14))) (K.neg (K.mul (Zs K x (1)) (Zs K x (9))))))
                have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (0)) (hx (8))
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (15))) (K.neg (K.mul (Zs K x (2)) (Zs K x (9))))))
                  have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (1)) (hx (8))
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (16))) (K.neg (K.mul (Zs K x (3)) (Zs K x (9))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (2)) (hx (8))
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (17))) (K.neg (K.mul (Zs K x (4)) (Zs K x (9))))))
                      have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (3)) (hx (8))
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (18))) (K.neg (K.mul (Zs K x (5)) (Zs K x (9))))))
                        have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (4)) (hx (8))
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (9))))))
                          have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (5)) (hx (8))
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (9))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (6)) (hx (8))
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (9))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (8)) (hx (8))
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (9))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (8)) (hx (9))
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  rw [show 0 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 24))) (K.neg (K.mul (Zs K x (w + 11)) (Zs K x (9))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (w + 11))) := O.mul_nonneg _ _ (hx (8)) (hx (w + 10))
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (11))) (K.neg (K.mul K.zero (Zs K x (10))))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (12))) (K.neg (K.mul K.zero (Zs K x (10))))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (13))) (K.neg (K.mul K.zero (Zs K x (10))))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (14))) (K.neg (K.mul (Zs K x (1)) (Zs K x (10))))))
                have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (0)) (hx (9))
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (15))) (K.neg (K.mul (Zs K x (2)) (Zs K x (10))))))
                  have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (1)) (hx (9))
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (16))) (K.neg (K.mul (Zs K x (3)) (Zs K x (10))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (2)) (hx (9))
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (17))) (K.neg (K.mul (Zs K x (4)) (Zs K x (10))))))
                      have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (3)) (hx (9))
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (18))) (K.neg (K.mul (Zs K x (5)) (Zs K x (10))))))
                        have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (4)) (hx (9))
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (10))))))
                          have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (5)) (hx (9))
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (10))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (6)) (hx (9))
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (10))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (7)) (hx (9))
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (8)) (hx (9))
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (9)) (hx (9))
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (10))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (9)) (hx (10))
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    rw [show 0 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 25))) (K.neg (K.mul (Zs K x (w + 12)) (Zs K x (10))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (w + 12))) := O.mul_nonneg _ _ (hx (9)) (hx (w + 11))
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (12))) (K.neg (K.mul K.zero (Zs K x (11))))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (13))) (K.neg (K.mul K.zero (Zs K x (11))))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (14))) (K.neg (K.mul (Zs K x (1)) (Zs K x (11))))))
                have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (0)) (hx (10))
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (15))) (K.neg (K.mul (Zs K x (2)) (Zs K x (11))))))
                  have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (1)) (hx (10))
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (16))) (K.neg (K.mul (Zs K x (3)) (Zs K x (11))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (2)) (hx (10))
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (17))) (K.neg (K.mul (Zs K x (4)) (Zs K x (11))))))
                      have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (3)) (hx (10))
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (18))) (K.neg (K.mul (Zs K x (5)) (Zs K x (11))))))
                        have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (4)) (hx (10))
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (11))))))
                          have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (5)) (hx (10))
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (11))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (6)) (hx (10))
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (11))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (7)) (hx (10))
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (8)) (hx (10))
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (9)) (hx (10))
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (10)) (hx (10))
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (25))) (K.neg (K.mul (Zs K x (12)) (Zs K x (11))))))
                                      have t0 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (10)) (hx (11))
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (w + 13)) (Zs K x (11))))))
                                      have t0 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (w + 13))) := O.mul_nonneg _ _ (hx (10)) (hx (w + 12))
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ i =>
          cases i with
          | zero =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (13))) (K.neg (K.mul K.zero (Zs K x (12))))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (14))) (K.neg (K.mul (Zs K x (1)) (Zs K x (12))))))
                have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (0)) (hx (11))
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (15))) (K.neg (K.mul (Zs K x (2)) (Zs K x (12))))))
                  have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (1)) (hx (11))
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (16))) (K.neg (K.mul (Zs K x (3)) (Zs K x (12))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (2)) (hx (11))
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (17))) (K.neg (K.mul (Zs K x (4)) (Zs K x (12))))))
                      have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (3)) (hx (11))
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (18))) (K.neg (K.mul (Zs K x (5)) (Zs K x (12))))))
                        have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (4)) (hx (11))
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (12))))))
                          have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (5)) (hx (11))
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (12))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (6)) (hx (11))
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (12))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (7)) (hx (11))
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (12))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (8)) (hx (11))
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (9)) (hx (11))
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (10)) (hx (11))
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (25))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12))))))
                                      have t0 : O.le K.zero (K.mul (Zs K x (12)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (11)) (hx (11))
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (26))) (K.neg (K.mul (Zs K x (13)) (Zs K x (12))))))
                                        have t0 : O.le K.zero (K.mul (Zs K x (12)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (11)) (hx (12))
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        rw [show 0 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (w + 14)) (Zs K x (12))))))
                                        have t0 : O.le K.zero (K.mul (Zs K x (12)) (Zs K x (w + 14))) := O.mul_nonneg _ _ (hx (11)) (hx (w + 13))
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ i =>
            cases i with
            | zero =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (14))) (K.neg (K.mul (Zs K x (1)) (Zs K x (13))))))
                have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (0)) (hx (12))
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (15))) (K.neg (K.mul (Zs K x (2)) (Zs K x (13))))))
                  have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (1)) (hx (12))
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (16))) (K.neg (K.mul (Zs K x (3)) (Zs K x (13))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (2)) (hx (12))
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (17))) (K.neg (K.mul (Zs K x (4)) (Zs K x (13))))))
                      have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (3)) (hx (12))
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (18))) (K.neg (K.mul (Zs K x (5)) (Zs K x (13))))))
                        have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (4)) (hx (12))
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (13))))))
                          have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (5)) (hx (12))
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (13))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (6)) (hx (12))
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (13))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (7)) (hx (12))
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (13))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (8)) (hx (12))
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (13))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (9)) (hx (12))
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (10)) (hx (12))
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (25))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13))))))
                                      have t0 : O.le K.zero (K.mul (Zs K x (12)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (11)) (hx (12))
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (26))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13))))))
                                        have t0 : O.le K.zero (K.mul (Zs K x (13)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (12)) (hx (12))
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (27))) (K.neg (K.mul (Zs K x (14)) (Zs K x (13))))))
                                          have t0 : O.le K.zero (K.mul (Zs K x (13)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (12)) (hx (13))
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          rw [show 0 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (w + 15)) (Zs K x (13))))))
                                          have t0 : O.le K.zero (K.mul (Zs K x (13)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (12)) (hx (w + 14))
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ i =>
              cases i with
              | zero =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (2)) (Zs K x (14))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (2)))))) := by
                    have h := A2.mk K O x hT (1) (0) (12)
                    try rw [show (0) + (12) + 1 + (1) = 14 by lib_nat] at h
                    try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                    try rw [show (0) + (1) = 1 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (3)) (Zs K x (14))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (3)))))) := by
                      have h := A2.mk K O x hT (2) (0) (12)
                      try rw [show (0) + (12) + 1 + (2) = 15 by lib_nat] at h
                      try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                      try rw [show (0) + (2) = 2 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (17))) (K.neg (K.mul (Zs K x (4)) (Zs K x (14))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (4)))))) := by
                        have h := A2.mk K O x hT (3) (0) (12)
                        try rw [show (0) + (12) + 1 + (3) = 16 by lib_nat] at h
                        try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                        try rw [show (0) + (3) = 3 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (18))) (K.neg (K.mul (Zs K x (5)) (Zs K x (14))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (5)))))) := by
                          have h := A2.mk K O x hT (4) (0) (12)
                          try rw [show (0) + (12) + 1 + (4) = 17 by lib_nat] at h
                          try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                          try rw [show (0) + (4) = 4 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (14))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (6)))))) := by
                            have h := A2.mk K O x hT (5) (0) (12)
                            try rw [show (0) + (12) + 1 + (5) = 18 by lib_nat] at h
                            try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                            try rw [show (0) + (5) = 5 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (14))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7)))))) := by
                              have h := A2.mk K O x hT (6) (0) (12)
                              try rw [show (0) + (12) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                              try rw [show (0) + (6) = 6 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (14))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (7) (0) (12)
                                try rw [show (0) + (12) + 1 + (7) = 20 by lib_nat] at h
                                try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                try rw [show (0) + (7) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (14))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (7) (0) (13)
                                  try rw [show (0) + (13) + 1 + (7) = 21 by lib_nat] at h
                                  try rw [show (0) + (13) + 1 = 14 by lib_nat] at h
                                  try rw [show (0) + (7) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (6) (7) (0)
                                  try rw [show (7) + (0) + 1 + (6) = 14 by lib_nat] at h
                                  try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                                  try rw [show (7) + (6) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (14))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                                    have h := A2.mk K O x hT (7) (0) (14)
                                    try rw [show (0) + (14) + 1 + (7) = 22 by lib_nat] at h
                                    try rw [show (0) + (14) + 1 = 15 by lib_nat] at h
                                    try rw [show (0) + (7) = 7 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (14)))))) := by
                                    have h := A2.mk K O x hT (6) (7) (1)
                                    try rw [show (7) + (1) + 1 + (6) = 15 by lib_nat] at h
                                    try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                                    try rw [show (7) + (6) = 13 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (14))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                                      have h := A2.mk K O x hT (7) (0) (15)
                                      try rw [show (0) + (15) + 1 + (7) = 23 by lib_nat] at h
                                      try rw [show (0) + (15) + 1 = 16 by lib_nat] at h
                                      try rw [show (0) + (7) = 7 by lib_nat] at h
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
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (25))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (7) (0) (16)
                                        try rw [show (0) + (16) + 1 + (7) = 24 by lib_nat] at h
                                        try rw [show (0) + (16) + 1 = 17 by lib_nat] at h
                                        try rw [show (0) + (7) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14)))))) := by
                                        have h := A2.mk K O x hT (6) (7) (3)
                                        try rw [show (7) + (3) + 1 + (6) = 17 by lib_nat] at h
                                        try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                                        try rw [show (7) + (6) = 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (26))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (8)))))) := by
                                          have h := A2.mk K O x hT (7) (0) (17)
                                          try rw [show (0) + (17) + 1 + (7) = 25 by lib_nat] at h
                                          try rw [show (0) + (17) + 1 = 18 by lib_nat] at h
                                          try rw [show (0) + (7) = 7 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                                          have h := A2.mk K O x hT (6) (7) (4)
                                          try rw [show (7) + (4) + 1 + (6) = 18 by lib_nat] at h
                                          try rw [show (7) + (4) + 1 = 12 by lib_nat] at h
                                          try rw [show (7) + (6) = 13 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (27))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (8)))))) := by
                                            have h := A2.mk K O x hT (7) (0) (18)
                                            try rw [show (0) + (18) + 1 + (7) = 26 by lib_nat] at h
                                            try rw [show (0) + (18) + 1 = 19 by lib_nat] at h
                                            try rw [show (0) + (7) = 7 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (6) (7) (5)
                                            try rw [show (7) + (5) + 1 + (6) = 19 by lib_nat] at h
                                            try rw [show (7) + (5) + 1 = 13 by lib_nat] at h
                                            try rw [show (7) + (6) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (28))) (K.neg (K.mul (Zs K x (15)) (Zs K x (14))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (7) (0) (19)
                                              try rw [show (0) + (19) + 1 + (7) = 27 by lib_nat] at h
                                              try rw [show (0) + (19) + 1 = 20 by lib_nat] at h
                                              try rw [show (0) + (7) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (7) (7) (5)
                                              try rw [show (7) + (5) + 1 + (7) = 20 by lib_nat] at h
                                              try rw [show (7) + (5) + 1 = 13 by lib_nat] at h
                                              try rw [show (7) + (7) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (w + 16)) (Zs K x (14))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (14)) (Zs K x (w + 16)))))) := by
                                              have h := A2.mk K O x hT (w + 15) (0) (12)
                                              try rw [show (0) + (12) + 1 + (w + 15) = w + 28 by lib_nat] at h
                                              try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                              try rw [show (0) + (w + 15) = w + 15 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ i =>
                cases i with
                | zero =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (3)) (Zs K x (15))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (3)))))) := by
                      have h := A2.mk K O x hT (1) (1) (12)
                      try rw [show (1) + (12) + 1 + (1) = 15 by lib_nat] at h
                      try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                      try rw [show (1) + (1) = 2 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (4)) (Zs K x (15))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (4)))))) := by
                        have h := A2.mk K O x hT (2) (1) (12)
                        try rw [show (1) + (12) + 1 + (2) = 16 by lib_nat] at h
                        try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                        try rw [show (1) + (2) = 3 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (5)) (Zs K x (15))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (5)))))) := by
                          have h := A2.mk K O x hT (3) (1) (12)
                          try rw [show (1) + (12) + 1 + (3) = 17 by lib_nat] at h
                          try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                          try rw [show (1) + (3) = 4 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (15))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (6)))))) := by
                            have h := A2.mk K O x hT (4) (1) (12)
                            try rw [show (1) + (12) + 1 + (4) = 18 by lib_nat] at h
                            try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                            try rw [show (1) + (4) = 5 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (15))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (7)))))) := by
                              have h := A2.mk K O x hT (5) (1) (12)
                              try rw [show (1) + (12) + 1 + (5) = 19 by lib_nat] at h
                              try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                              try rw [show (1) + (5) = 6 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (15))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (6) (1) (12)
                                try rw [show (1) + (12) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                try rw [show (1) + (6) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (15))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (7) (1) (12)
                                  try rw [show (1) + (12) + 1 + (7) = 21 by lib_nat] at h
                                  try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                  try rw [show (1) + (7) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (15))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (3)))))) := by
                                    have h := A2.mk K O x hT (1) (1) (19)
                                    try rw [show (1) + (19) + 1 + (1) = 22 by lib_nat] at h
                                    try rw [show (1) + (19) + 1 = 21 by lib_nat] at h
                                    try rw [show (1) + (1) = 2 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (7) (2) (11)
                                    try rw [show (2) + (11) + 1 + (7) = 21 by lib_nat] at h
                                    try rw [show (2) + (11) + 1 = 14 by lib_nat] at h
                                    try rw [show (2) + (7) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (15))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (4)))))) := by
                                      have h := A2.mk K O x hT (2) (1) (19)
                                      try rw [show (1) + (19) + 1 + (2) = 23 by lib_nat] at h
                                      try rw [show (1) + (19) + 1 = 21 by lib_nat] at h
                                      try rw [show (1) + (2) = 3 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (7) (3) (10)
                                      try rw [show (3) + (10) + 1 + (7) = 21 by lib_nat] at h
                                      try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                      try rw [show (3) + (7) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (25))) (K.neg (K.mul (Zs K x (12)) (Zs K x (15))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (25))) (K.neg (K.mul (Zs K x (22)) (Zs K x (5)))))) := by
                                        have h := A2.mk K O x hT (3) (1) (19)
                                        try rw [show (1) + (19) + 1 + (3) = 24 by lib_nat] at h
                                        try rw [show (1) + (19) + 1 = 21 by lib_nat] at h
                                        try rw [show (1) + (3) = 4 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (7) (4) (9)
                                        try rw [show (4) + (9) + 1 + (7) = 21 by lib_nat] at h
                                        try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                        try rw [show (4) + (7) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (26))) (K.neg (K.mul (Zs K x (13)) (Zs K x (15))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (26))) (K.neg (K.mul (Zs K x (22)) (Zs K x (6)))))) := by
                                          have h := A2.mk K O x hT (4) (1) (19)
                                          try rw [show (1) + (19) + 1 + (4) = 25 by lib_nat] at h
                                          try rw [show (1) + (19) + 1 = 21 by lib_nat] at h
                                          try rw [show (1) + (4) = 5 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (7) (5) (8)
                                          try rw [show (5) + (8) + 1 + (7) = 21 by lib_nat] at h
                                          try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (27))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (27))) (K.neg (K.mul (Zs K x (22)) (Zs K x (7)))))) := by
                                            have h := A2.mk K O x hT (5) (1) (19)
                                            try rw [show (1) + (19) + 1 + (5) = 26 by lib_nat] at h
                                            try rw [show (1) + (19) + 1 = 21 by lib_nat] at h
                                            try rw [show (1) + (5) = 6 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (7) (6) (7)
                                            try rw [show (6) + (7) + 1 + (7) = 21 by lib_nat] at h
                                            try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                            try rw [show (6) + (7) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (28))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (28))) (K.neg (K.mul (Zs K x (22)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (6) (1) (19)
                                              try rw [show (1) + (19) + 1 + (6) = 27 by lib_nat] at h
                                              try rw [show (1) + (19) + 1 = 21 by lib_nat] at h
                                              try rw [show (1) + (6) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (7) (7) (6)
                                              try rw [show (7) + (6) + 1 + (7) = 21 by lib_nat] at h
                                              try rw [show (7) + (6) + 1 = 14 by lib_nat] at h
                                              try rw [show (7) + (7) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (29))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (29))) (K.neg (K.mul (Zs K x (23)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (6) (1) (20)
                                                try rw [show (1) + (20) + 1 + (6) = 28 by lib_nat] at h
                                                try rw [show (1) + (20) + 1 = 22 by lib_nat] at h
                                                try rw [show (1) + (6) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (7) (7) (7)
                                                try rw [show (7) + (7) + 1 + (7) = 22 by lib_nat] at h
                                                try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                                try rw [show (7) + (7) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (w + 17)) (Zs K x (15))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (15)) (Zs K x (w + 17)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (1) (12)
                                                try rw [show (1) + (12) + 1 + (w + 15) = w + 29 by lib_nat] at h
                                                try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                                try rw [show (1) + (w + 15) = w + 16 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ i =>
                  cases i with
                  | zero =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (4)) (Zs K x (16))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (4)))))) := by
                        have h := A2.mk K O x hT (1) (2) (12)
                        try rw [show (2) + (12) + 1 + (1) = 16 by lib_nat] at h
                        try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                        try rw [show (2) + (1) = 3 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (5)) (Zs K x (16))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (5)))))) := by
                          have h := A2.mk K O x hT (2) (2) (12)
                          try rw [show (2) + (12) + 1 + (2) = 17 by lib_nat] at h
                          try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                          try rw [show (2) + (2) = 4 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (16))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (6)))))) := by
                            have h := A2.mk K O x hT (3) (2) (12)
                            try rw [show (2) + (12) + 1 + (3) = 18 by lib_nat] at h
                            try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                            try rw [show (2) + (3) = 5 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (16))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (7)))))) := by
                              have h := A2.mk K O x hT (4) (2) (12)
                              try rw [show (2) + (12) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                              try rw [show (2) + (4) = 6 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (16))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (5) (2) (12)
                                try rw [show (2) + (12) + 1 + (5) = 20 by lib_nat] at h
                                try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                try rw [show (2) + (5) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (16))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (6) (2) (12)
                                  try rw [show (2) + (12) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                  try rw [show (2) + (6) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (16))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (7) (2) (12)
                                    try rw [show (2) + (12) + 1 + (7) = 22 by lib_nat] at h
                                    try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                    try rw [show (2) + (7) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (16))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (4)))))) := by
                                      have h := A2.mk K O x hT (1) (2) (19)
                                      try rw [show (2) + (19) + 1 + (1) = 23 by lib_nat] at h
                                      try rw [show (2) + (19) + 1 = 22 by lib_nat] at h
                                      try rw [show (2) + (1) = 3 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (7) (3) (11)
                                      try rw [show (3) + (11) + 1 + (7) = 22 by lib_nat] at h
                                      try rw [show (3) + (11) + 1 = 15 by lib_nat] at h
                                      try rw [show (3) + (7) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (25))) (K.neg (K.mul (Zs K x (12)) (Zs K x (16))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (5)))))) := by
                                        have h := A2.mk K O x hT (2) (2) (19)
                                        try rw [show (2) + (19) + 1 + (2) = 24 by lib_nat] at h
                                        try rw [show (2) + (19) + 1 = 22 by lib_nat] at h
                                        try rw [show (2) + (2) = 4 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (7) (4) (10)
                                        try rw [show (4) + (10) + 1 + (7) = 22 by lib_nat] at h
                                        try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                        try rw [show (4) + (7) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (26))) (K.neg (K.mul (Zs K x (13)) (Zs K x (16))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (26))) (K.neg (K.mul (Zs K x (23)) (Zs K x (6)))))) := by
                                          have h := A2.mk K O x hT (3) (2) (19)
                                          try rw [show (2) + (19) + 1 + (3) = 25 by lib_nat] at h
                                          try rw [show (2) + (19) + 1 = 22 by lib_nat] at h
                                          try rw [show (2) + (3) = 5 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (7) (5) (9)
                                          try rw [show (5) + (9) + 1 + (7) = 22 by lib_nat] at h
                                          try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (27))) (K.neg (K.mul (Zs K x (14)) (Zs K x (16))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (27))) (K.neg (K.mul (Zs K x (23)) (Zs K x (7)))))) := by
                                            have h := A2.mk K O x hT (4) (2) (19)
                                            try rw [show (2) + (19) + 1 + (4) = 26 by lib_nat] at h
                                            try rw [show (2) + (19) + 1 = 22 by lib_nat] at h
                                            try rw [show (2) + (4) = 6 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (7) (6) (8)
                                            try rw [show (6) + (8) + 1 + (7) = 22 by lib_nat] at h
                                            try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                                            try rw [show (6) + (7) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (28))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (28))) (K.neg (K.mul (Zs K x (23)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (5) (2) (19)
                                              try rw [show (2) + (19) + 1 + (5) = 27 by lib_nat] at h
                                              try rw [show (2) + (19) + 1 = 22 by lib_nat] at h
                                              try rw [show (2) + (5) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (7) (7) (7)
                                              try rw [show (7) + (7) + 1 + (7) = 22 by lib_nat] at h
                                              try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                              try rw [show (7) + (7) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (29))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (29))) (K.neg (K.mul (Zs K x (23)) (Zs K x (9)))))) := by
                                                have h := A2.mk K O x hT (6) (2) (19)
                                                try rw [show (2) + (19) + 1 + (6) = 28 by lib_nat] at h
                                                try rw [show (2) + (19) + 1 = 22 by lib_nat] at h
                                                try rw [show (2) + (6) = 8 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (7) (8) (6)
                                                try rw [show (8) + (6) + 1 + (7) = 22 by lib_nat] at h
                                                try rw [show (8) + (6) + 1 = 15 by lib_nat] at h
                                                try rw [show (8) + (7) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (30))) (K.neg (K.mul (Zs K x (17)) (Zs K x (16))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (30))) (K.neg (K.mul (Zs K x (24)) (Zs K x (9)))))) := by
                                                  have h := A2.mk K O x hT (6) (2) (20)
                                                  try rw [show (2) + (20) + 1 + (6) = 29 by lib_nat] at h
                                                  try rw [show (2) + (20) + 1 = 23 by lib_nat] at h
                                                  try rw [show (2) + (6) = 8 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (7) (8) (7)
                                                  try rw [show (8) + (7) + 1 + (7) = 23 by lib_nat] at h
                                                  try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                                  try rw [show (8) + (7) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (w + 18)) (Zs K x (16))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (16)) (Zs K x (w + 18)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (2) (12)
                                                  try rw [show (2) + (12) + 1 + (w + 15) = w + 30 by lib_nat] at h
                                                  try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                                  try rw [show (2) + (w + 15) = w + 17 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ i =>
                    cases i with
                    | zero =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (5)) (Zs K x (17))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (5)))))) := by
                          have h := A2.mk K O x hT (1) (3) (12)
                          try rw [show (3) + (12) + 1 + (1) = 17 by lib_nat] at h
                          try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                          try rw [show (3) + (1) = 4 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (17))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (6)))))) := by
                            have h := A2.mk K O x hT (2) (3) (12)
                            try rw [show (3) + (12) + 1 + (2) = 18 by lib_nat] at h
                            try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                            try rw [show (3) + (2) = 5 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (17))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (7)))))) := by
                              have h := A2.mk K O x hT (3) (3) (12)
                              try rw [show (3) + (12) + 1 + (3) = 19 by lib_nat] at h
                              try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                              try rw [show (3) + (3) = 6 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (17))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (4) (3) (12)
                                try rw [show (3) + (12) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                try rw [show (3) + (4) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (17))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (5) (3) (12)
                                  try rw [show (3) + (12) + 1 + (5) = 21 by lib_nat] at h
                                  try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                  try rw [show (3) + (5) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (17))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (6) (3) (12)
                                    try rw [show (3) + (12) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                    try rw [show (3) + (6) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (17))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (7) (3) (12)
                                      try rw [show (3) + (12) + 1 + (7) = 23 by lib_nat] at h
                                      try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                      try rw [show (3) + (7) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (25))) (K.neg (K.mul (Zs K x (12)) (Zs K x (17))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (5)))))) := by
                                        have h := A2.mk K O x hT (1) (3) (19)
                                        try rw [show (3) + (19) + 1 + (1) = 24 by lib_nat] at h
                                        try rw [show (3) + (19) + 1 = 23 by lib_nat] at h
                                        try rw [show (3) + (1) = 4 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (7) (4) (11)
                                        try rw [show (4) + (11) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                        try rw [show (4) + (7) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (26))) (K.neg (K.mul (Zs K x (13)) (Zs K x (17))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (6)))))) := by
                                          have h := A2.mk K O x hT (2) (3) (19)
                                          try rw [show (3) + (19) + 1 + (2) = 25 by lib_nat] at h
                                          try rw [show (3) + (19) + 1 = 23 by lib_nat] at h
                                          try rw [show (3) + (2) = 5 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (7) (5) (10)
                                          try rw [show (5) + (10) + 1 + (7) = 23 by lib_nat] at h
                                          try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (27))) (K.neg (K.mul (Zs K x (14)) (Zs K x (17))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (27))) (K.neg (K.mul (Zs K x (24)) (Zs K x (7)))))) := by
                                            have h := A2.mk K O x hT (3) (3) (19)
                                            try rw [show (3) + (19) + 1 + (3) = 26 by lib_nat] at h
                                            try rw [show (3) + (19) + 1 = 23 by lib_nat] at h
                                            try rw [show (3) + (3) = 6 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (7) (6) (9)
                                            try rw [show (6) + (9) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                            try rw [show (6) + (7) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (28))) (K.neg (K.mul (Zs K x (15)) (Zs K x (17))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (28))) (K.neg (K.mul (Zs K x (24)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (4) (3) (19)
                                              try rw [show (3) + (19) + 1 + (4) = 27 by lib_nat] at h
                                              try rw [show (3) + (19) + 1 = 23 by lib_nat] at h
                                              try rw [show (3) + (4) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (7) (7) (8)
                                              try rw [show (7) + (8) + 1 + (7) = 23 by lib_nat] at h
                                              try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                                              try rw [show (7) + (7) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (29))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (29))) (K.neg (K.mul (Zs K x (24)) (Zs K x (9)))))) := by
                                                have h := A2.mk K O x hT (5) (3) (19)
                                                try rw [show (3) + (19) + 1 + (5) = 28 by lib_nat] at h
                                                try rw [show (3) + (19) + 1 = 23 by lib_nat] at h
                                                try rw [show (3) + (5) = 8 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (7) (8) (7)
                                                try rw [show (8) + (7) + 1 + (7) = 23 by lib_nat] at h
                                                try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                                try rw [show (8) + (7) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (30))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (30))) (K.neg (K.mul (Zs K x (24)) (Zs K x (10)))))) := by
                                                  have h := A2.mk K O x hT (6) (3) (19)
                                                  try rw [show (3) + (19) + 1 + (6) = 29 by lib_nat] at h
                                                  try rw [show (3) + (19) + 1 = 23 by lib_nat] at h
                                                  try rw [show (3) + (6) = 9 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (7) (9) (6)
                                                  try rw [show (9) + (6) + 1 + (7) = 23 by lib_nat] at h
                                                  try rw [show (9) + (6) + 1 = 16 by lib_nat] at h
                                                  try rw [show (9) + (7) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (31))) (K.neg (K.mul (Zs K x (18)) (Zs K x (17))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (31))) (K.neg (K.mul (Zs K x (25)) (Zs K x (10)))))) := by
                                                    have h := A2.mk K O x hT (6) (3) (20)
                                                    try rw [show (3) + (20) + 1 + (6) = 30 by lib_nat] at h
                                                    try rw [show (3) + (20) + 1 = 24 by lib_nat] at h
                                                    try rw [show (3) + (6) = 9 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (7) (9) (7)
                                                    try rw [show (9) + (7) + 1 + (7) = 24 by lib_nat] at h
                                                    try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                                    try rw [show (9) + (7) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                | succ w =>
                                                  rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (w + 19)) (Zs K x (17))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (17)) (Zs K x (w + 19)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (3) (12)
                                                    try rw [show (3) + (12) + 1 + (w + 15) = w + 31 by lib_nat] at h
                                                    try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                                    try rw [show (3) + (w + 15) = w + 18 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ i =>
                      cases i with
                      | zero =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (6)) (Zs K x (18))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (6)))))) := by
                            have h := A2.mk K O x hT (1) (4) (12)
                            try rw [show (4) + (12) + 1 + (1) = 18 by lib_nat] at h
                            try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                            try rw [show (4) + (1) = 5 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (18))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (7)))))) := by
                              have h := A2.mk K O x hT (2) (4) (12)
                              try rw [show (4) + (12) + 1 + (2) = 19 by lib_nat] at h
                              try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                              try rw [show (4) + (2) = 6 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (18))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (3) (4) (12)
                                try rw [show (4) + (12) + 1 + (3) = 20 by lib_nat] at h
                                try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                try rw [show (4) + (3) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (18))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (4) (4) (12)
                                  try rw [show (4) + (12) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                  try rw [show (4) + (4) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (18))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (5) (4) (12)
                                    try rw [show (4) + (12) + 1 + (5) = 22 by lib_nat] at h
                                    try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                    try rw [show (4) + (5) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (18))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (6) (4) (12)
                                      try rw [show (4) + (12) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                      try rw [show (4) + (6) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (25))) (K.neg (K.mul (Zs K x (12)) (Zs K x (18))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (7) (4) (12)
                                        try rw [show (4) + (12) + 1 + (7) = 24 by lib_nat] at h
                                        try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                        try rw [show (4) + (7) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (26))) (K.neg (K.mul (Zs K x (13)) (Zs K x (18))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (6)))))) := by
                                          have h := A2.mk K O x hT (1) (4) (19)
                                          try rw [show (4) + (19) + 1 + (1) = 25 by lib_nat] at h
                                          try rw [show (4) + (19) + 1 = 24 by lib_nat] at h
                                          try rw [show (4) + (1) = 5 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (7) (5) (11)
                                          try rw [show (5) + (11) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (27))) (K.neg (K.mul (Zs K x (14)) (Zs K x (18))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (7)))))) := by
                                            have h := A2.mk K O x hT (2) (4) (19)
                                            try rw [show (4) + (19) + 1 + (2) = 26 by lib_nat] at h
                                            try rw [show (4) + (19) + 1 = 24 by lib_nat] at h
                                            try rw [show (4) + (2) = 6 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (7) (6) (10)
                                            try rw [show (6) + (10) + 1 + (7) = 24 by lib_nat] at h
                                            try rw [show (6) + (10) + 1 = 17 by lib_nat] at h
                                            try rw [show (6) + (7) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (28))) (K.neg (K.mul (Zs K x (15)) (Zs K x (18))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (28))) (K.neg (K.mul (Zs K x (25)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (3) (4) (19)
                                              try rw [show (4) + (19) + 1 + (3) = 27 by lib_nat] at h
                                              try rw [show (4) + (19) + 1 = 24 by lib_nat] at h
                                              try rw [show (4) + (3) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (7) (7) (9)
                                              try rw [show (7) + (9) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                              try rw [show (7) + (7) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (29))) (K.neg (K.mul (Zs K x (16)) (Zs K x (18))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (29))) (K.neg (K.mul (Zs K x (25)) (Zs K x (9)))))) := by
                                                have h := A2.mk K O x hT (4) (4) (19)
                                                try rw [show (4) + (19) + 1 + (4) = 28 by lib_nat] at h
                                                try rw [show (4) + (19) + 1 = 24 by lib_nat] at h
                                                try rw [show (4) + (4) = 8 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (7) (8) (8)
                                                try rw [show (8) + (8) + 1 + (7) = 24 by lib_nat] at h
                                                try rw [show (8) + (8) + 1 = 17 by lib_nat] at h
                                                try rw [show (8) + (7) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (30))) (K.neg (K.mul (Zs K x (17)) (Zs K x (18))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (30))) (K.neg (K.mul (Zs K x (25)) (Zs K x (10)))))) := by
                                                  have h := A2.mk K O x hT (5) (4) (19)
                                                  try rw [show (4) + (19) + 1 + (5) = 29 by lib_nat] at h
                                                  try rw [show (4) + (19) + 1 = 24 by lib_nat] at h
                                                  try rw [show (4) + (5) = 9 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (7) (9) (7)
                                                  try rw [show (9) + (7) + 1 + (7) = 24 by lib_nat] at h
                                                  try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                                  try rw [show (9) + (7) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (31))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (31))) (K.neg (K.mul (Zs K x (25)) (Zs K x (11)))))) := by
                                                    have h := A2.mk K O x hT (6) (4) (19)
                                                    try rw [show (4) + (19) + 1 + (6) = 30 by lib_nat] at h
                                                    try rw [show (4) + (19) + 1 = 24 by lib_nat] at h
                                                    try rw [show (4) + (6) = 10 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (7) (10) (6)
                                                    try rw [show (10) + (6) + 1 + (7) = 24 by lib_nat] at h
                                                    try rw [show (10) + (6) + 1 = 17 by lib_nat] at h
                                                    try rw [show (10) + (7) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (32))) (K.neg (K.mul (Zs K x (19)) (Zs K x (18))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (32))) (K.neg (K.mul (Zs K x (26)) (Zs K x (11)))))) := by
                                                      have h := A2.mk K O x hT (6) (4) (20)
                                                      try rw [show (4) + (20) + 1 + (6) = 31 by lib_nat] at h
                                                      try rw [show (4) + (20) + 1 = 25 by lib_nat] at h
                                                      try rw [show (4) + (6) = 10 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (7) (10) (7)
                                                      try rw [show (10) + (7) + 1 + (7) = 25 by lib_nat] at h
                                                      try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                                      try rw [show (10) + (7) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                  | succ w =>
                                                    rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 33))) (K.neg (K.mul (Zs K x (w + 20)) (Zs K x (18))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 33))) (K.neg (K.mul (Zs K x (18)) (Zs K x (w + 20)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (4) (12)
                                                      try rw [show (4) + (12) + 1 + (w + 15) = w + 32 by lib_nat] at h
                                                      try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                                      try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ i =>
                        cases i with
                        | zero =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (7)) (Zs K x (19))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (7)))))) := by
                              have h := A2.mk K O x hT (1) (5) (12)
                              try rw [show (5) + (12) + 1 + (1) = 19 by lib_nat] at h
                              try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                              try rw [show (5) + (1) = 6 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (19))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (2) (5) (12)
                                try rw [show (5) + (12) + 1 + (2) = 20 by lib_nat] at h
                                try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                try rw [show (5) + (2) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (19))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (3) (5) (12)
                                  try rw [show (5) + (12) + 1 + (3) = 21 by lib_nat] at h
                                  try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                  try rw [show (5) + (3) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (19))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (4) (5) (12)
                                    try rw [show (5) + (12) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                    try rw [show (5) + (4) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (19))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (5) (5) (12)
                                      try rw [show (5) + (12) + 1 + (5) = 23 by lib_nat] at h
                                      try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                      try rw [show (5) + (5) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (12)) (Zs K x (19))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (6) (5) (12)
                                        try rw [show (5) + (12) + 1 + (6) = 24 by lib_nat] at h
                                        try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                        try rw [show (5) + (6) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (26))) (K.neg (K.mul (Zs K x (13)) (Zs K x (19))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (7) (5) (12)
                                          try rw [show (5) + (12) + 1 + (7) = 25 by lib_nat] at h
                                          try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (27))) (K.neg (K.mul (Zs K x (14)) (Zs K x (19))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (7)))))) := by
                                            have h := A2.mk K O x hT (1) (5) (19)
                                            try rw [show (5) + (19) + 1 + (1) = 26 by lib_nat] at h
                                            try rw [show (5) + (19) + 1 = 25 by lib_nat] at h
                                            try rw [show (5) + (1) = 6 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (7) (6) (11)
                                            try rw [show (6) + (11) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (6) + (11) + 1 = 18 by lib_nat] at h
                                            try rw [show (6) + (7) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (28))) (K.neg (K.mul (Zs K x (15)) (Zs K x (19))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (2) (5) (19)
                                              try rw [show (5) + (19) + 1 + (2) = 27 by lib_nat] at h
                                              try rw [show (5) + (19) + 1 = 25 by lib_nat] at h
                                              try rw [show (5) + (2) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (7) (7) (10)
                                              try rw [show (7) + (10) + 1 + (7) = 25 by lib_nat] at h
                                              try rw [show (7) + (10) + 1 = 18 by lib_nat] at h
                                              try rw [show (7) + (7) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (29))) (K.neg (K.mul (Zs K x (16)) (Zs K x (19))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (29))) (K.neg (K.mul (Zs K x (26)) (Zs K x (9)))))) := by
                                                have h := A2.mk K O x hT (3) (5) (19)
                                                try rw [show (5) + (19) + 1 + (3) = 28 by lib_nat] at h
                                                try rw [show (5) + (19) + 1 = 25 by lib_nat] at h
                                                try rw [show (5) + (3) = 8 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (7) (8) (9)
                                                try rw [show (8) + (9) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                                try rw [show (8) + (7) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (30))) (K.neg (K.mul (Zs K x (17)) (Zs K x (19))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (30))) (K.neg (K.mul (Zs K x (26)) (Zs K x (10)))))) := by
                                                  have h := A2.mk K O x hT (4) (5) (19)
                                                  try rw [show (5) + (19) + 1 + (4) = 29 by lib_nat] at h
                                                  try rw [show (5) + (19) + 1 = 25 by lib_nat] at h
                                                  try rw [show (5) + (4) = 9 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (7) (9) (8)
                                                  try rw [show (9) + (8) + 1 + (7) = 25 by lib_nat] at h
                                                  try rw [show (9) + (8) + 1 = 18 by lib_nat] at h
                                                  try rw [show (9) + (7) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (31))) (K.neg (K.mul (Zs K x (18)) (Zs K x (19))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (31))) (K.neg (K.mul (Zs K x (26)) (Zs K x (11)))))) := by
                                                    have h := A2.mk K O x hT (5) (5) (19)
                                                    try rw [show (5) + (19) + 1 + (5) = 30 by lib_nat] at h
                                                    try rw [show (5) + (19) + 1 = 25 by lib_nat] at h
                                                    try rw [show (5) + (5) = 10 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (7) (10) (7)
                                                    try rw [show (10) + (7) + 1 + (7) = 25 by lib_nat] at h
                                                    try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                                    try rw [show (10) + (7) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (32))) (K.neg (K.mul (Zs K x (19)) (Zs K x (19))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (32))) (K.neg (K.mul (Zs K x (26)) (Zs K x (12)))))) := by
                                                      have h := A2.mk K O x hT (6) (5) (19)
                                                      try rw [show (5) + (19) + 1 + (6) = 31 by lib_nat] at h
                                                      try rw [show (5) + (19) + 1 = 25 by lib_nat] at h
                                                      try rw [show (5) + (6) = 11 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (19)))))) := by
                                                      have h := A2.mk K O x hT (7) (11) (6)
                                                      try rw [show (11) + (6) + 1 + (7) = 25 by lib_nat] at h
                                                      try rw [show (11) + (6) + 1 = 18 by lib_nat] at h
                                                      try rw [show (11) + (7) = 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (33))) (K.neg (K.mul (Zs K x (20)) (Zs K x (19))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (33))) (K.neg (K.mul (Zs K x (27)) (Zs K x (12)))))) := by
                                                        have h := A2.mk K O x hT (6) (5) (20)
                                                        try rw [show (5) + (20) + 1 + (6) = 32 by lib_nat] at h
                                                        try rw [show (5) + (20) + 1 = 26 by lib_nat] at h
                                                        try rw [show (5) + (6) = 11 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (19)))))) := by
                                                        have h := A2.mk K O x hT (7) (11) (7)
                                                        try rw [show (11) + (7) + 1 + (7) = 26 by lib_nat] at h
                                                        try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                                        try rw [show (11) + (7) = 18 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                    | succ w =>
                                                      rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 34))) (K.neg (K.mul (Zs K x (w + 21)) (Zs K x (19))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 34))) (K.neg (K.mul (Zs K x (19)) (Zs K x (w + 21)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (5) (12)
                                                        try rw [show (5) + (12) + 1 + (w + 15) = w + 33 by lib_nat] at h
                                                        try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                                        try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ i =>
                          cases i with
                          | zero =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (8)) (Zs K x (20))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (1) (6) (12)
                                try rw [show (6) + (12) + 1 + (1) = 20 by lib_nat] at h
                                try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                try rw [show (6) + (1) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (9)) (Zs K x (20))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (2) (6) (12)
                                  try rw [show (6) + (12) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                  try rw [show (6) + (2) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (10)) (Zs K x (20))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (20)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (3) (6) (12)
                                    try rw [show (6) + (12) + 1 + (3) = 22 by lib_nat] at h
                                    try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                    try rw [show (6) + (3) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (24))) (K.neg (K.mul (Zs K x (11)) (Zs K x (20))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (4) (6) (12)
                                      try rw [show (6) + (12) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                      try rw [show (6) + (4) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (25))) (K.neg (K.mul (Zs K x (12)) (Zs K x (20))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (25))) (K.neg (K.mul (Zs K x (20)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (5) (6) (12)
                                        try rw [show (6) + (12) + 1 + (5) = 24 by lib_nat] at h
                                        try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                        try rw [show (6) + (5) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (26))) (K.neg (K.mul (Zs K x (13)) (Zs K x (20))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (26))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (6) (6) (12)
                                          try rw [show (6) + (12) + 1 + (6) = 25 by lib_nat] at h
                                          try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                          try rw [show (6) + (6) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (27))) (K.neg (K.mul (Zs K x (14)) (Zs K x (20))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (7) (6) (12)
                                            try rw [show (6) + (12) + 1 + (7) = 26 by lib_nat] at h
                                            try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                            try rw [show (6) + (7) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (28))) (K.neg (K.mul (Zs K x (15)) (Zs K x (20))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (1) (6) (19)
                                              try rw [show (6) + (19) + 1 + (1) = 27 by lib_nat] at h
                                              try rw [show (6) + (19) + 1 = 26 by lib_nat] at h
                                              try rw [show (6) + (1) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (7) (7) (11)
                                              try rw [show (7) + (11) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (7) + (11) + 1 = 19 by lib_nat] at h
                                              try rw [show (7) + (7) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (29))) (K.neg (K.mul (Zs K x (16)) (Zs K x (20))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (29))) (K.neg (K.mul (Zs K x (27)) (Zs K x (9)))))) := by
                                                have h := A2.mk K O x hT (2) (6) (19)
                                                try rw [show (6) + (19) + 1 + (2) = 28 by lib_nat] at h
                                                try rw [show (6) + (19) + 1 = 26 by lib_nat] at h
                                                try rw [show (6) + (2) = 8 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (7) (8) (10)
                                                try rw [show (8) + (10) + 1 + (7) = 26 by lib_nat] at h
                                                try rw [show (8) + (10) + 1 = 19 by lib_nat] at h
                                                try rw [show (8) + (7) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (30))) (K.neg (K.mul (Zs K x (17)) (Zs K x (20))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (30))) (K.neg (K.mul (Zs K x (27)) (Zs K x (10)))))) := by
                                                  have h := A2.mk K O x hT (3) (6) (19)
                                                  try rw [show (6) + (19) + 1 + (3) = 29 by lib_nat] at h
                                                  try rw [show (6) + (19) + 1 = 26 by lib_nat] at h
                                                  try rw [show (6) + (3) = 9 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (7) (9) (9)
                                                  try rw [show (9) + (9) + 1 + (7) = 26 by lib_nat] at h
                                                  try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                                  try rw [show (9) + (7) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (31))) (K.neg (K.mul (Zs K x (18)) (Zs K x (20))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (31))) (K.neg (K.mul (Zs K x (27)) (Zs K x (11)))))) := by
                                                    have h := A2.mk K O x hT (4) (6) (19)
                                                    try rw [show (6) + (19) + 1 + (4) = 30 by lib_nat] at h
                                                    try rw [show (6) + (19) + 1 = 26 by lib_nat] at h
                                                    try rw [show (6) + (4) = 10 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (7) (10) (8)
                                                    try rw [show (10) + (8) + 1 + (7) = 26 by lib_nat] at h
                                                    try rw [show (10) + (8) + 1 = 19 by lib_nat] at h
                                                    try rw [show (10) + (7) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (32))) (K.neg (K.mul (Zs K x (19)) (Zs K x (20))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (32))) (K.neg (K.mul (Zs K x (27)) (Zs K x (12)))))) := by
                                                      have h := A2.mk K O x hT (5) (6) (19)
                                                      try rw [show (6) + (19) + 1 + (5) = 31 by lib_nat] at h
                                                      try rw [show (6) + (19) + 1 = 26 by lib_nat] at h
                                                      try rw [show (6) + (5) = 11 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (19)))))) := by
                                                      have h := A2.mk K O x hT (7) (11) (7)
                                                      try rw [show (11) + (7) + 1 + (7) = 26 by lib_nat] at h
                                                      try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                                      try rw [show (11) + (7) = 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (33))) (K.neg (K.mul (Zs K x (20)) (Zs K x (20))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (33))) (K.neg (K.mul (Zs K x (27)) (Zs K x (13)))))) := by
                                                        have h := A2.mk K O x hT (6) (6) (19)
                                                        try rw [show (6) + (19) + 1 + (6) = 32 by lib_nat] at h
                                                        try rw [show (6) + (19) + 1 = 26 by lib_nat] at h
                                                        try rw [show (6) + (6) = 12 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (20)))))) := by
                                                        have h := A2.mk K O x hT (7) (12) (6)
                                                        try rw [show (12) + (6) + 1 + (7) = 26 by lib_nat] at h
                                                        try rw [show (12) + (6) + 1 = 19 by lib_nat] at h
                                                        try rw [show (12) + (7) = 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (34))) (K.neg (K.mul (Zs K x (21)) (Zs K x (20))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (34))) (K.neg (K.mul (Zs K x (28)) (Zs K x (13)))))) := by
                                                          have h := A2.mk K O x hT (6) (6) (20)
                                                          try rw [show (6) + (20) + 1 + (6) = 33 by lib_nat] at h
                                                          try rw [show (6) + (20) + 1 = 27 by lib_nat] at h
                                                          try rw [show (6) + (6) = 12 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (20)))))) := by
                                                          have h := A2.mk K O x hT (7) (12) (7)
                                                          try rw [show (12) + (7) + 1 + (7) = 27 by lib_nat] at h
                                                          try rw [show (12) + (7) + 1 = 20 by lib_nat] at h
                                                          try rw [show (12) + (7) = 19 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                                      | succ w =>
                                                        rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 35))) (K.neg (K.mul (Zs K x (w + 22)) (Zs K x (20))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 35))) (K.neg (K.mul (Zs K x (20)) (Zs K x (w + 22)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (6) (12)
                                                          try rw [show (6) + (12) + 1 + (w + 15) = w + 34 by lib_nat] at h
                                                          try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                                          try rw [show (6) + (w + 15) = w + 21 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ a =>
                            cases w with
                            | zero =>
                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0 + 1 = a + 14 by lib_nat]
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 9)) (Zs K x (a + 21))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 9)))))) := by
                                have h := A2.mk K O x hT (1) (a + 7) (12)
                                try rw [show (a + 7) + (12) + 1 + (1) = a + 21 by lib_nat] at h
                                try rw [show (a + 7) + (12) + 1 = a + 20 by lib_nat] at h
                                try rw [show (a + 7) + (1) = a + 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 21))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 10)))))) := by
                                  have h := A2.mk K O x hT (2) (a + 7) (12)
                                  try rw [show (a + 7) + (12) + 1 + (2) = a + 22 by lib_nat] at h
                                  try rw [show (a + 7) + (12) + 1 = a + 20 by lib_nat] at h
                                  try rw [show (a + 7) + (2) = a + 9 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 11)) (Zs K x (a + 21))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 11)))))) := by
                                    have h := A2.mk K O x hT (3) (a + 7) (12)
                                    try rw [show (a + 7) + (12) + 1 + (3) = a + 23 by lib_nat] at h
                                    try rw [show (a + 7) + (12) + 1 = a + 20 by lib_nat] at h
                                    try rw [show (a + 7) + (3) = a + 10 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1) + 1 = a + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 21))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 12)))))) := by
                                      have h := A2.mk K O x hT (4) (a + 7) (12)
                                      try rw [show (a + 7) + (12) + 1 + (4) = a + 24 by lib_nat] at h
                                      try rw [show (a + 7) + (12) + 1 = a + 20 by lib_nat] at h
                                      try rw [show (a + 7) + (4) = a + 11 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1) + 1 = a + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 13)) (Zs K x (a + 21))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 13)) (Zs K x (a + 21)))))) := by
                                        have h := A2.mk K O x hT (13) (a + 7) (4)
                                        try rw [show (a + 7) + (4) + 1 + (13) = a + 25 by lib_nat] at h
                                        try rw [show (a + 7) + (4) + 1 = a + 12 by lib_nat] at h
                                        try rw [show (a + 7) + (13) = a + 20 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1) + 1 = a + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 21))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 21)))))) := by
                                          have h := A2.mk K O x hT (13) (a + 7) (5)
                                          try rw [show (a + 7) + (5) + 1 + (13) = a + 26 by lib_nat] at h
                                          try rw [show (a + 7) + (5) + 1 = a + 13 by lib_nat] at h
                                          try rw [show (a + 7) + (13) = a + 20 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 15)) (Zs K x (a + 21))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 15)) (Zs K x (a + 21)))))) := by
                                            have h := A2.mk K O x hT (13) (a + 7) (6)
                                            try rw [show (a + 7) + (6) + 1 + (13) = a + 27 by lib_nat] at h
                                            try rw [show (a + 7) + (6) + 1 = a + 14 by lib_nat] at h
                                            try rw [show (a + 7) + (13) = a + 20 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 21))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 21)))))) := by
                                              have h := A2.mk K O x hT (13) (a + 7) (7)
                                              try rw [show (a + 7) + (7) + 1 + (13) = a + 28 by lib_nat] at h
                                              try rw [show (a + 7) + (7) + 1 = a + 15 by lib_nat] at h
                                              try rw [show (a + 7) + (13) = a + 20 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 17)) (Zs K x (a + 21))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 17)) (Zs K x (a + 21)))))) := by
                                                have h := A2.mk K O x hT (13) (a + 7) (8)
                                                try rw [show (a + 7) + (8) + 1 + (13) = a + 29 by lib_nat] at h
                                                try rw [show (a + 7) + (8) + 1 = a + 16 by lib_nat] at h
                                                try rw [show (a + 7) + (13) = a + 20 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 21))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 21)))))) := by
                                                  have h := A2.mk K O x hT (13) (a + 7) (9)
                                                  try rw [show (a + 7) + (9) + 1 + (13) = a + 30 by lib_nat] at h
                                                  try rw [show (a + 7) + (9) + 1 = a + 17 by lib_nat] at h
                                                  try rw [show (a + 7) + (13) = a + 20 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 19)) (Zs K x (a + 21))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 19)) (Zs K x (a + 21)))))) := by
                                                    have h := A2.mk K O x hT (13) (a + 7) (10)
                                                    try rw [show (a + 7) + (10) + 1 + (13) = a + 31 by lib_nat] at h
                                                    try rw [show (a + 7) + (10) + 1 = a + 18 by lib_nat] at h
                                                    try rw [show (a + 7) + (13) = a + 20 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 33))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 21))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 33))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 21)))))) := by
                                                      have h := A2.mk K O x hT (13) (a + 7) (11)
                                                      try rw [show (a + 7) + (11) + 1 + (13) = a + 32 by lib_nat] at h
                                                      try rw [show (a + 7) + (11) + 1 = a + 19 by lib_nat] at h
                                                      try rw [show (a + 7) + (13) = a + 20 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 34))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 21))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 34))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 21)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 7) (12)
                                                        try rw [show (a + 7) + (12) + 1 + (13) = a + 33 by lib_nat] at h
                                                        try rw [show (a + 7) + (12) + 1 = a + 20 by lib_nat] at h
                                                        try rw [show (a + 7) + (13) = a + 20 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 35))) (K.neg (K.mul (Zs K x (a + 22)) (Zs K x (a + 21))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + 35))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 22)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 7) (12)
                                                          try rw [show (a + 7) + (12) + 1 + (14) = a + 34 by lib_nat] at h
                                                          try rw [show (a + 7) + (12) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 7) + (14) = a + 21 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                      | succ w =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + w + 28 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + w + 36))) (K.neg (K.mul (Zs K x (a + w + 23)) (Zs K x (a + 21))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 8)) (Zs K x (a + w + 36))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + w + 23)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 7) (12)
                                                          try rw [show (a + 7) + (12) + 1 + (w + 15) = a + w + 35 by lib_nat] at h
                                                          try rw [show (a + 7) + (12) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 7) + (w + 15) = a + w + 22 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)

end signs

end GenA7
