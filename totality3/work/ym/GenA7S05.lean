/-
  ym/GenA7S05 — T45, G54: part of the generated proof of (A) (GenA7 split by cert/A/gen/split_gen.py).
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
theorem sg5 (i w : Nat) : O.le K.zero (K.neg (Lagrange.minor K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x))))))) (pv6 K x) i (i + w + 1))) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (6)) (Zs K x (8)))) (K.neg (K.mul K.zero (Zs K x (7))))))
      exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))) (K.neg (K.mul K.zero (Zs K x (7))))))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))) (K.neg (K.mul K.zero (Zs K x (7))))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))) (K.neg (K.mul K.zero (Zs K x (7))))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))) (K.neg (K.mul K.zero (Zs K x (7))))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))) (K.neg (K.mul K.zero (Zs K x (7))))))
                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))) (K.neg (K.mul (Zs K x (1)) (Zs K x (7))))))
                  have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (0)) (hx (6))
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))) (K.neg (K.mul (Zs K x (2)) (Zs K x (7))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (1)) (hx (6))
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))) (K.neg (K.mul (Zs K x (3)) (Zs K x (7))))))
                      have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))) (K.neg (K.mul (Zs K x (4)) (Zs K x (7))))))
                        have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (3)) (hx (6))
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (Zs K x (7))))))
                          have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (4)) (hx (6))
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (Zs K x (7))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (5)) (hx (6))
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (Zs K x (7))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (6)) (hx (6))
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (Zs K x (7))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                rw [show 0 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 10)) (Zs K x (w + 12))) (Zs K x (w + 14))) (Zs K x (w + 16))) (Zs K x (w + 18))) (Zs K x (w + 20))) (Zs K x (w + 22)))) (K.neg (K.mul (Zs K x (w + 9)) (Zs K x (7))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (w + 9))) := O.mul_nonneg _ _ (hx (6)) (hx (w + 8))
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))) (K.neg (K.mul K.zero (K.add (Zs K x (6)) (Zs K x (8)))))))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))) (K.neg (K.mul K.zero (K.add (Zs K x (6)) (Zs K x (8)))))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))) (K.neg (K.mul K.zero (K.add (Zs K x (6)) (Zs K x (8)))))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))) (K.neg (K.mul K.zero (K.add (Zs K x (6)) (Zs K x (8)))))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))) (K.neg (K.mul K.zero (K.add (Zs K x (6)) (Zs K x (8)))))))
                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))) (K.neg (K.mul (Zs K x (1)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (7))))) := A1.Dn K O x hD (0) (6) (0) (1) (2) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (1)) (hx (6))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))) (K.neg (K.mul (Zs K x (2)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (7))))) := A1.Dn K O x hD (1) (5) (1) (2) (3) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t1 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (0)) (hx (6))
                    have t2 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))) (K.neg (K.mul (Zs K x (3)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (7))))) := A1.Dn K O x hD (2) (4) (2) (3) (4) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (1)) (hx (6))
                      have t2 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (3)) (hx (6))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))) (K.neg (K.mul (Zs K x (4)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))))) := A1.Dn K O x hD (3) (3) (3) (4) (5) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
                        have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (4)) (hx (6))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                          have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (4)) (hx (5))
                          have t1 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (5)) (hx (5))
                            have t1 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (5)) (hx (6))
                              have t1 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
                                have t1 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (7)) (hx (7))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (5)) (hx (8))
                                  have t1 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                                | succ w =>
                                  rw [show 0 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 11)) (Zs K x (w + 13))) (Zs K x (w + 15))) (Zs K x (w + 17))) (Zs K x (w + 19))) (Zs K x (w + 21))) (Zs K x (w + 23)))) (K.neg (K.mul (Zs K x (w + 10)) (K.add (Zs K x (6)) (Zs K x (8)))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (w + 10))) := O.mul_nonneg _ _ (hx (5)) (hx (w + 9))
                                  have t1 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (w + 10))) := O.mul_nonneg _ _ (hx (7)) (hx (w + 9))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))) (K.neg (K.mul K.zero (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))) (K.neg (K.mul K.zero (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))) (K.neg (K.mul K.zero (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))) (K.neg (K.mul K.zero (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))) (K.neg (K.mul (Zs K x (1)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (6))))) := A1.Dn K O x hD (0) (5) (0) (1) (2) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (8))))) := A1.Dn K O x hD (0) (7) (0) (1) (2) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (7))))) := A1.Dn K O x hD (1) (5) (1) (2) (3) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t3 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))) (K.neg (K.mul (Zs K x (2)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (7))))) := A1.Dn K O x hD (0) (6) (0) (1) (2) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (6))))) := A1.Dn K O x hD (1) (4) (1) (2) (3) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (8))))) := A1.Dn K O x hD (1) (6) (1) (2) (3) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (7))))) := A1.Dn K O x hD (2) (4) (2) (3) (4) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t4 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (1)) (hx (6))
                    have t5 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (3)) (hx (6))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))) (K.neg (K.mul (Zs K x (3)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))))) := A1.Dn K O x hD (2) (3) (2) (3) (4) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (1)) (hx (5))
                      have t2 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (2)) (hx (8))
                      have t3 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (3)) (hx (5))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))) (K.neg (K.mul (Zs K x (4)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (6))))) := A1.Dn K O x hD (3) (2) (3) (4) (5) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (2)) (hx (5))
                        have t2 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (3)) (hx (8))
                        have t3 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (4)) (hx (5))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (6))))) := A1.Dn K O x hD (4) (1) (4) (5) (6) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t1 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (3)) (hx (5))
                          have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (4)) (hx (8))
                          have t3 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (5)) (hx (5))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                            have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (4)) (hx (5))
                            have t1 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (5)) (hx (6))
                            have t2 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (5)) (hx (8))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (4)) (hx (6))
                              have t1 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (6)) (hx (6))
                              have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (6)) (hx (8))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
                                have t1 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                                have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (4)) (hx (8))
                                  have t1 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (6)) (hx (8))
                                  have t2 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (8)) (hx (8))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (4)) (hx (9))
                                    have t1 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (6)) (hx (9))
                                    have t2 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (8)) (hx (9))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
                                  | succ w =>
                                    rw [show 0 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 12)) (Zs K x (w + 14))) (Zs K x (w + 16))) (Zs K x (w + 18))) (Zs K x (w + 20))) (Zs K x (w + 22))) (Zs K x (w + 24)))) (K.neg (K.mul (Zs K x (w + 11)) (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9)))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (w + 11))) := O.mul_nonneg _ _ (hx (4)) (hx (w + 10))
                                    have t1 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (w + 11))) := O.mul_nonneg _ _ (hx (6)) (hx (w + 10))
                                    have t2 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (w + 11))) := O.mul_nonneg _ _ (hx (8)) (hx (w + 10))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))) (K.neg (K.mul K.zero (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))) (K.neg (K.mul K.zero (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))) (K.neg (K.mul K.zero (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))) (K.neg (K.mul (Zs K x (1)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (5))))) := A1.Dn K O x hD (0) (4) (0) (1) (2) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (9))))) := A1.Dn K O x hD (0) (8) (0) (1) (2) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t2 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (1)) (hx (4))
                  have t3 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (1)) (hx (8))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))) (K.neg (K.mul (Zs K x (2)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (7))))) := A1.Dn K O x hD (1) (5) (1) (2) (3) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t1 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (0)) (hx (6))
                    have t2 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (1)) (hx (3))
                    have t3 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (1)) (hx (9))
                    have t4 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))) (K.neg (K.mul (Zs K x (3)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (7))))) := A1.Dn K O x hD (2) (4) (2) (3) (4) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (1)) (hx (6))
                      have t2 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (2)) (hx (3))
                      have t3 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (2)) (hx (9))
                      have t4 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (3)) (hx (6))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))) (K.neg (K.mul (Zs K x (4)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))))) := A1.Dn K O x hD (3) (3) (3) (4) (5) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
                        have t2 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (3)) (hx (3))
                        have t3 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (3)) (hx (9))
                        have t4 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (4)) (hx (6))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (8))))) := A1.Dn K O x hD (3) (4) (3) (4) (5) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (7))))) := A1.Dn K O x hD (4) (2) (4) (5) (6) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (9))))) := A1.Dn K O x hD (4) (4) (4) (5) (6) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (8))))) := A1.Dn K O x hD (5) (2) (5) (6) (7) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t4 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (2)) (hx (7))
                          have t5 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (3)) (hx (4))
                          have t6 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
                          have t7 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))))) := A1.Dn K O x hD (4) (3) (4) (5) (6) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (7))))) := A1.Dn K O x hD (5) (1) (5) (6) (7) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))))) := A1.Dn K O x hD (5) (3) (5) (6) (7) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (8))))) := A1.Dn K O x hD (6) (1) (6) (7) (8) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t4 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (3)) (hx (5))
                            have t5 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (3)) (hx (7))
                            have t6 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
                            have t7 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (7)) (hx (7))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (3)) (hx (6))
                              have t1 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (5)) (hx (6))
                              have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                              have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (6)) (hx (9))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (3)) (hx (7))
                                have t1 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
                                have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (7)) (hx (7))
                                have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (7)) (hx (9))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (3)) (hx (8))
                                  have t1 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (5)) (hx (8))
                                  have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                                  have t3 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (8)) (hx (9))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (3)) (hx (9))
                                    have t1 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (5)) (hx (9))
                                    have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (7)) (hx (9))
                                    have t3 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (9)) (hx (9))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24)))) (K.neg (K.mul (Zs K x (11)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                                      have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (3)) (hx (10))
                                      have t1 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (5)) (hx (10))
                                      have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (7)) (hx (10))
                                      have t3 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (9)) (hx (10))
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
                                    | succ w =>
                                      rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 13)) (Zs K x (w + 15))) (Zs K x (w + 17))) (Zs K x (w + 19))) (Zs K x (w + 21))) (Zs K x (w + 23))) (Zs K x (w + 25)))) (K.neg (K.mul (Zs K x (w + 12)) (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10)))))))
                                      have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (w + 12))) := O.mul_nonneg _ _ (hx (3)) (hx (w + 11))
                                      have t1 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (w + 12))) := O.mul_nonneg _ _ (hx (5)) (hx (w + 11))
                                      have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (w + 12))) := O.mul_nonneg _ _ (hx (7)) (hx (w + 11))
                                      have t3 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (w + 12))) := O.mul_nonneg _ _ (hx (9)) (hx (w + 11))
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
        | succ i =>
          cases i with
          | zero =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))) (K.neg (K.mul K.zero (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
              exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))) (K.neg (K.mul K.zero (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))) (K.neg (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (4))))) := A1.Dn K O x hD (0) (3) (0) (1) (2) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (8))))) := A1.Dn K O x hD (0) (7) (0) (1) (2) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (10))))) := A1.Dn K O x hD (0) (9) (0) (1) (2) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (9))))) := A1.Dn K O x hD (1) (7) (1) (2) (3) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t4 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (1)) (hx (3))
                  have t5 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (2)) (hx (8))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))) (K.neg (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (1)) (hx (2))
                    have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (1)) (hx (4))
                    have t2 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (1)) (hx (6))
                    have t3 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (1)) (hx (8))
                    have t4 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (1)) (hx (10))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))) (K.neg (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (8))))) := A1.Dn K O x hD (2) (5) (2) (3) (4) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (1)) (hx (7))
                      have t2 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (2)) (hx (2))
                      have t3 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (2)) (hx (4))
                      have t4 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (2)) (hx (10))
                      have t5 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (3)) (hx (7))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))) (K.neg (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (8))))) := A1.Dn K O x hD (3) (4) (3) (4) (5) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (2)) (hx (3))
                        have t2 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (2)) (hx (7))
                        have t3 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (3)) (hx (4))
                        have t4 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (3)) (hx (10))
                        have t5 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))))) := A1.Dn K O x hD (4) (3) (4) (5) (6) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (2)) (hx (4))
                          have t2 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (3)) (hx (7))
                          have t3 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (4)) (hx (4))
                          have t4 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (4)) (hx (10))
                          have t5 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (8))))) := A1.Dn K O x hD (5) (2) (5) (6) (7) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (2)) (hx (5))
                            have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (4)) (hx (5))
                            have t3 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
                            have t4 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (5)) (hx (10))
                            have t5 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (8))))) := A1.Dn K O x hD (6) (1) (6) (7) (8) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
                              have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (4)) (hx (6))
                              have t3 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
                              have t4 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (6)) (hx (10))
                              have t5 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (7)) (hx (7))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (2)) (hx (7))
                                have t1 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
                                have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                                have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                                have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (7)) (hx (10))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (2)) (hx (8))
                                  have t1 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (4)) (hx (8))
                                  have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (6)) (hx (8))
                                  have t3 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (8)) (hx (8))
                                  have t4 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (8)) (hx (10))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (2)) (hx (9))
                                    have t1 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (4)) (hx (9))
                                    have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (6)) (hx (9))
                                    have t3 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (8)) (hx (9))
                                    have t4 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (9)) (hx (10))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24)))) (K.neg (K.mul (Zs K x (11)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                                      have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (2)) (hx (10))
                                      have t1 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (4)) (hx (10))
                                      have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (6)) (hx (10))
                                      have t3 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (8)) (hx (10))
                                      have t4 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (10)) (hx (10))
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25)))) (K.neg (K.mul (Zs K x (12)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                                        have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (2)) (hx (11))
                                        have t1 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (4)) (hx (11))
                                        have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (6)) (hx (11))
                                        have t3 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (8)) (hx (11))
                                        have t4 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (10)) (hx (11))
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                      | succ w =>
                                        rw [show 0 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 14)) (Zs K x (w + 16))) (Zs K x (w + 18))) (Zs K x (w + 20))) (Zs K x (w + 22))) (Zs K x (w + 24))) (Zs K x (w + 26)))) (K.neg (K.mul (Zs K x (w + 13)) (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11)))))))
                                        have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (w + 13))) := O.mul_nonneg _ _ (hx (2)) (hx (w + 12))
                                        have t1 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (w + 13))) := O.mul_nonneg _ _ (hx (4)) (hx (w + 12))
                                        have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (w + 13))) := O.mul_nonneg _ _ (hx (6)) (hx (w + 12))
                                        have t3 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (w + 13))) := O.mul_nonneg _ _ (hx (8)) (hx (w + 12))
                                        have t4 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (w + 13))) := O.mul_nonneg _ _ (hx (10)) (hx (w + 12))
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
          | succ i =>
            cases i with
            | zero =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))) (K.neg (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))) (K.neg (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (3))))) := A1.Dn K O x hD (0) (2) (0) (1) (2) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (7))))) := A1.Dn K O x hD (0) (6) (0) (1) (2) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (11))))) := A1.Dn K O x hD (0) (10) (0) (1) (2) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t3 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (1)) (hx (2))
                  have t4 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (1)) (hx (6))
                  have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (1)) (hx (10))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))) (K.neg (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                    have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (1)) (hx (1))
                    have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (1)) (hx (3))
                    have t2 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (1)) (hx (5))
                    have t3 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (1)) (hx (7))
                    have t4 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (1)) (hx (9))
                    have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (1)) (hx (11))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))) (K.neg (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (9))))) := A1.Dn K O x hD (2) (6) (2) (3) (4) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (1)) (hx (2))
                      have t2 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (1)) (hx (8))
                      have t3 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (2)) (hx (3))
                      have t4 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (2)) (hx (5))
                      have t5 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (2)) (hx (11))
                      have t6 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (3)) (hx (8))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))) (K.neg (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (9))))) := A1.Dn K O x hD (3) (5) (3) (4) (5) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (1)) (hx (3))
                        have t2 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (2)) (hx (8))
                        have t3 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (3)) (hx (3))
                        have t4 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (3)) (hx (5))
                        have t5 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (3)) (hx (11))
                        have t6 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (4)) (hx (8))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (9))))) := A1.Dn K O x hD (4) (4) (4) (5) (6) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (1)) (hx (4))
                          have t2 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (3)) (hx (4))
                          have t3 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (3)) (hx (8))
                          have t4 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (4)) (hx (5))
                          have t5 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (4)) (hx (11))
                          have t6 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (5)) (hx (8))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))))) := A1.Dn K O x hD (5) (3) (5) (6) (7) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (1)) (hx (5))
                            have t2 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (3)) (hx (5))
                            have t3 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (4)) (hx (8))
                            have t4 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (5)) (hx (5))
                            have t5 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (5)) (hx (11))
                            have t6 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (6)) (hx (8))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (11))))) := A1.Dn K O x hD (6) (4) (6) (7) (8) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (1)) (hx (6))
                              have t2 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (3)) (hx (6))
                              have t3 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (5)) (hx (6))
                              have t4 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (5)) (hx (10))
                              have t5 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                              have t6 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (7)) (hx (10))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (1)) (hx (7))
                                have t1 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (3)) (hx (7))
                                have t2 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
                                have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (7)) (hx (7))
                                have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (7)) (hx (9))
                                have t5 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (7)) (hx (11))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (1)) (hx (8))
                                  have t1 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (3)) (hx (8))
                                  have t2 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (5)) (hx (8))
                                  have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                                  have t4 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (8)) (hx (9))
                                  have t5 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (8)) (hx (11))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (1)) (hx (9))
                                    have t1 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (3)) (hx (9))
                                    have t2 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (5)) (hx (9))
                                    have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (7)) (hx (9))
                                    have t4 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (9)) (hx (9))
                                    have t5 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (9)) (hx (11))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24)))) (K.neg (K.mul (Zs K x (11)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                                      have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (1)) (hx (10))
                                      have t1 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (3)) (hx (10))
                                      have t2 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (5)) (hx (10))
                                      have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (7)) (hx (10))
                                      have t4 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (9)) (hx (10))
                                      have t5 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (10)) (hx (11))
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25)))) (K.neg (K.mul (Zs K x (12)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                                        have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (1)) (hx (11))
                                        have t1 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (3)) (hx (11))
                                        have t2 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (5)) (hx (11))
                                        have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (7)) (hx (11))
                                        have t4 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (9)) (hx (11))
                                        have t5 : O.le K.zero (K.mul (Zs K x (12)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (11)) (hx (11))
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26)))) (K.neg (K.mul (Zs K x (13)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                                          have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (1)) (hx (12))
                                          have t1 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (3)) (hx (12))
                                          have t2 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (5)) (hx (12))
                                          have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (7)) (hx (12))
                                          have t4 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (9)) (hx (12))
                                          have t5 : O.le K.zero (K.mul (Zs K x (12)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (11)) (hx (12))
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                                        | succ w =>
                                          rw [show 0 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 15)) (Zs K x (w + 17))) (Zs K x (w + 19))) (Zs K x (w + 21))) (Zs K x (w + 23))) (Zs K x (w + 25))) (Zs K x (w + 27)))) (K.neg (K.mul (Zs K x (w + 14)) (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12)))))))
                                          have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (w + 14))) := O.mul_nonneg _ _ (hx (1)) (hx (w + 13))
                                          have t1 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (w + 14))) := O.mul_nonneg _ _ (hx (3)) (hx (w + 13))
                                          have t2 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (w + 14))) := O.mul_nonneg _ _ (hx (5)) (hx (w + 13))
                                          have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (w + 14))) := O.mul_nonneg _ _ (hx (7)) (hx (w + 13))
                                          have t4 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (w + 14))) := O.mul_nonneg _ _ (hx (9)) (hx (w + 13))
                                          have t5 : O.le K.zero (K.mul (Zs K x (12)) (Zs K x (w + 14))) := O.mul_nonneg _ _ (hx (11)) (hx (w + 13))
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
            | succ i =>
              cases i with
              | zero =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))) (K.neg (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (2))))) := A1.Dn K O x hD (0) (1) (0) (1) (2) (1) (2) (3) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (6))))) := A1.Dn K O x hD (0) (5) (0) (1) (2) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (10))))) := A1.Dn K O x hD (0) (9) (0) (1) (2) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (12))))) := A1.Dn K O x hD (0) (11) (0) (1) (2) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (11))))) := A1.Dn K O x hD (1) (9) (1) (2) (3) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (1)) (hx (1))
                  have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (1)) (hx (5))
                  have t7 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (2)) (hx (10))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))) (K.neg (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (3))))) := A1.Dn K O x hD (0) (2) (0) (1) (2) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (7))))) := A1.Dn K O x hD (0) (6) (0) (1) (2) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (4))))) := A1.Dn K O x hD (1) (2) (1) (2) (3) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (6))))) := A1.Dn K O x hD (1) (4) (1) (2) (3) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (8))))) := A1.Dn K O x hD (1) (6) (1) (2) (3) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t5 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (5))))) := A1.Dn K O x hD (2) (2) (2) (3) (4) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (1)) (hx (2))
                    have t7 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (1)) (hx (10))
                    have t8 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (1)) (hx (12))
                    have t9 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (2)) (hx (7))
                    have t10 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (3)) (hx (4))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))) (K.neg (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                      have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (0)) (hx (2))
                      have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (2)) (hx (2))
                      have t2 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (2)) (hx (4))
                      have t3 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
                      have t4 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (2)) (hx (8))
                      have t5 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (2)) (hx (10))
                      have t6 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (2)) (hx (12))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))) (K.neg (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (10))))) := A1.Dn K O x hD (3) (6) (3) (4) (5) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t1 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (0)) (hx (3))
                        have t2 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (4))) := O.mul_nonneg _ _ (hx (2)) (hx (3))
                        have t3 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (2)) (hx (9))
                        have t4 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (3)) (hx (4))
                        have t5 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (3)) (hx (6))
                        have t6 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (3)) (hx (12))
                        have t7 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (4)) (hx (9))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (9))))) := A1.Dn K O x hD (3) (5) (3) (4) (5) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))))) := A1.Dn K O x hD (4) (3) (4) (5) (6) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (10))))) := A1.Dn K O x hD (4) (5) (4) (5) (6) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))))) := A1.Dn K O x hD (5) (3) (5) (6) (7) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t4 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (0)) (hx (4))
                          have t5 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (2)) (hx (4))
                          have t6 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (2)) (hx (8))
                          have t7 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (4)) (hx (4))
                          have t8 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (4)) (hx (8))
                          have t9 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (4)) (hx (12))
                          have t10 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (6)) (hx (8))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (10))))) := A1.Dn K O x hD (5) (4) (5) (6) (7) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t1 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (0)) (hx (5))
                            have t2 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (2)) (hx (5))
                            have t3 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (4)) (hx (5))
                            have t4 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (4)) (hx (9))
                            have t5 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (5)) (hx (6))
                            have t6 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (5)) (hx (12))
                            have t7 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (6)) (hx (9))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))))) := A1.Dn K O x hD (6) (3) (6) (7) (8) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t1 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (0)) (hx (6))
                              have t2 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
                              have t3 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (4)) (hx (6))
                              have t4 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (5)) (hx (9))
                              have t5 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (6)) (hx (6))
                              have t6 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (6)) (hx (12))
                              have t7 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (7)) (hx (9))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (0)) (hx (7))
                                have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (2)) (hx (7))
                                have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
                                have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                                have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                                have t5 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (7)) (hx (10))
                                have t6 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (7)) (hx (12))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                                  have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (0)) (hx (8))
                                  have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (2)) (hx (8))
                                  have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (4)) (hx (8))
                                  have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (6)) (hx (8))
                                  have t4 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (8)) (hx (8))
                                  have t5 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (8)) (hx (10))
                                  have t6 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (8)) (hx (12))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                                    have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (0)) (hx (9))
                                    have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (2)) (hx (9))
                                    have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (4)) (hx (9))
                                    have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (6)) (hx (9))
                                    have t4 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (8)) (hx (9))
                                    have t5 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (9)) (hx (10))
                                    have t6 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (9)) (hx (12))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24)))) (K.neg (K.mul (Zs K x (11)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                                      have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (0)) (hx (10))
                                      have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (2)) (hx (10))
                                      have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (4)) (hx (10))
                                      have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (6)) (hx (10))
                                      have t4 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (8)) (hx (10))
                                      have t5 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (10)) (hx (10))
                                      have t6 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (10)) (hx (12))
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25)))) (K.neg (K.mul (Zs K x (12)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                                        have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (0)) (hx (11))
                                        have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (2)) (hx (11))
                                        have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (4)) (hx (11))
                                        have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (6)) (hx (11))
                                        have t4 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (8)) (hx (11))
                                        have t5 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (10)) (hx (11))
                                        have t6 : O.le K.zero (K.mul (Zs K x (12)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (11)) (hx (12))
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26)))) (K.neg (K.mul (Zs K x (13)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                                          have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (0)) (hx (12))
                                          have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (2)) (hx (12))
                                          have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (4)) (hx (12))
                                          have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (6)) (hx (12))
                                          have t4 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (8)) (hx (12))
                                          have t5 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (10)) (hx (12))
                                          have t6 : O.le K.zero (K.mul (Zs K x (13)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (12)) (hx (12))
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27)))) (K.neg (K.mul (Zs K x (14)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                                            have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (0)) (hx (13))
                                            have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (2)) (hx (13))
                                            have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (4)) (hx (13))
                                            have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (6)) (hx (13))
                                            have t4 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (8)) (hx (13))
                                            have t5 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (10)) (hx (13))
                                            have t6 : O.le K.zero (K.mul (Zs K x (13)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (12)) (hx (13))
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                          | succ w =>
                                            rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 16)) (Zs K x (w + 18))) (Zs K x (w + 20))) (Zs K x (w + 22))) (Zs K x (w + 24))) (Zs K x (w + 26))) (Zs K x (w + 28)))) (K.neg (K.mul (Zs K x (w + 15)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13)))))))
                                            have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (0)) (hx (w + 14))
                                            have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (2)) (hx (w + 14))
                                            have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (4)) (hx (w + 14))
                                            have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (6)) (hx (w + 14))
                                            have t4 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (8)) (hx (w + 14))
                                            have t5 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (10)) (hx (w + 14))
                                            have t6 : O.le K.zero (K.mul (Zs K x (13)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (12)) (hx (w + 14))
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
              | succ i =>
                cases i with
                | zero =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))) (K.neg (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (5))) (K.neg (K.mul (Zs K x (3)) (Zs K x (3)))))) := by
                      have h := A2.mk K O x hT (2) (0) (1)
                      try rw [show (0) + (1) + 1 + (2) = 4 by lib_nat] at h
                      try rw [show (0) + (1) + 1 = 2 by lib_nat] at h
                      try rw [show (0) + (2) = 2 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (9))) (K.neg (K.mul (Zs K x (3)) (Zs K x (7)))))) := by
                      have h := A2.mk K O x hT (6) (0) (1)
                      try rw [show (0) + (1) + 1 + (6) = 8 by lib_nat] at h
                      try rw [show (0) + (1) + 1 = 2 by lib_nat] at h
                      try rw [show (0) + (6) = 6 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (11))) (K.neg (K.mul (Zs K x (10)) (Zs K x (2)))))) := by
                      have h := A2.mk K O x hT (1) (0) (8)
                      try rw [show (0) + (8) + 1 + (1) = 10 by lib_nat] at h
                      try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                      try rw [show (0) + (1) = 1 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (13)) (Zs K x (3)))))) := by
                      have h := A2.mk K O x hT (2) (0) (11)
                      try rw [show (0) + (11) + 1 + (2) = 14 by lib_nat] at h
                      try rw [show (0) + (11) + 1 = 12 by lib_nat] at h
                      try rw [show (0) + (2) = 2 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (3))))) := A1.Dn K O x hD (1) (1) (1) (2) (3) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t5 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (7))))) := A1.Dn K O x hD (1) (5) (1) (2) (3) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (13))))) := A1.Dn K O x hD (1) (11) (1) (2) (3) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))) (K.neg (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (8))) (K.neg (K.mul (Zs K x (3)) (Zs K x (6)))))) := by
                        have h := A2.mk K O x hT (5) (0) (1)
                        try rw [show (0) + (1) + 1 + (5) = 7 by lib_nat] at h
                        try rw [show (0) + (1) + 1 = 2 by lib_nat] at h
                        try rw [show (0) + (5) = 5 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (10))) (K.neg (K.mul (Zs K x (3)) (Zs K x (8)))))) := by
                        have h := A2.mk K O x hT (7) (0) (1)
                        try rw [show (0) + (1) + 1 + (7) = 9 by lib_nat] at h
                        try rw [show (0) + (1) + 1 = 2 by lib_nat] at h
                        try rw [show (0) + (7) = 7 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (12))) (K.neg (K.mul (Zs K x (10)) (Zs K x (3)))))) := by
                        have h := A2.mk K O x hT (2) (0) (8)
                        try rw [show (0) + (8) + 1 + (2) = 11 by lib_nat] at h
                        try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                        try rw [show (0) + (2) = 2 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (14))) (K.neg (K.mul (Zs K x (12)) (Zs K x (3)))))) := by
                        have h := A2.mk K O x hT (2) (0) (10)
                        try rw [show (0) + (10) + 1 + (2) = 13 by lib_nat] at h
                        try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                        try rw [show (0) + (2) = 2 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (3)))))) := by
                        have h := A2.mk K O x hT (2) (0) (12)
                        try rw [show (0) + (12) + 1 + (2) = 15 by lib_nat] at h
                        try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                        try rw [show (0) + (2) = 2 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))) (K.neg (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (9))) (K.neg (K.mul (Zs K x (4)) (Zs K x (6)))))) := by
                          have h := A2.mk K O x hT (5) (0) (2)
                          try rw [show (0) + (2) + 1 + (5) = 8 by lib_nat] at h
                          try rw [show (0) + (2) + 1 = 3 by lib_nat] at h
                          try rw [show (0) + (5) = 5 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (11))) (K.neg (K.mul (Zs K x (4)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (7) (0) (2)
                          try rw [show (0) + (2) + 1 + (7) = 10 by lib_nat] at h
                          try rw [show (0) + (2) + 1 = 3 by lib_nat] at h
                          try rw [show (0) + (7) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (4)))))) := by
                          have h := A2.mk K O x hT (3) (0) (8)
                          try rw [show (0) + (8) + 1 + (3) = 12 by lib_nat] at h
                          try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                          try rw [show (0) + (3) = 3 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (4)))))) := by
                          have h := A2.mk K O x hT (3) (0) (10)
                          try rw [show (0) + (10) + 1 + (3) = 14 by lib_nat] at h
                          try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                          try rw [show (0) + (3) = 3 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (4)))))) := by
                          have h := A2.mk K O x hT (3) (0) (12)
                          try rw [show (0) + (12) + 1 + (3) = 16 by lib_nat] at h
                          try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                          try rw [show (0) + (3) = 3 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (10))) (K.neg (K.mul (Zs K x (5)) (Zs K x (6)))))) := by
                            have h := A2.mk K O x hT (5) (0) (3)
                            try rw [show (0) + (3) + 1 + (5) = 9 by lib_nat] at h
                            try rw [show (0) + (3) + 1 = 4 by lib_nat] at h
                            try rw [show (0) + (5) = 5 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (12))) (K.neg (K.mul (Zs K x (5)) (Zs K x (8)))))) := by
                            have h := A2.mk K O x hT (7) (0) (3)
                            try rw [show (0) + (3) + 1 + (7) = 11 by lib_nat] at h
                            try rw [show (0) + (3) + 1 = 4 by lib_nat] at h
                            try rw [show (0) + (7) = 7 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (5)))))) := by
                            have h := A2.mk K O x hT (4) (0) (8)
                            try rw [show (0) + (8) + 1 + (4) = 13 by lib_nat] at h
                            try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                            try rw [show (0) + (4) = 4 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (5)))))) := by
                            have h := A2.mk K O x hT (4) (0) (10)
                            try rw [show (0) + (10) + 1 + (4) = 15 by lib_nat] at h
                            try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                            try rw [show (0) + (4) = 4 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (5)))))) := by
                            have h := A2.mk K O x hT (4) (0) (12)
                            try rw [show (0) + (12) + 1 + (4) = 17 by lib_nat] at h
                            try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                            try rw [show (0) + (4) = 4 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (11))) (K.neg (K.mul (Zs K x (6)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (5) (0) (4)
                              try rw [show (0) + (4) + 1 + (5) = 10 by lib_nat] at h
                              try rw [show (0) + (4) + 1 = 5 by lib_nat] at h
                              try rw [show (0) + (5) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (13))) (K.neg (K.mul (Zs K x (6)) (Zs K x (8)))))) := by
                              have h := A2.mk K O x hT (7) (0) (4)
                              try rw [show (0) + (4) + 1 + (7) = 12 by lib_nat] at h
                              try rw [show (0) + (4) + 1 = 5 by lib_nat] at h
                              try rw [show (0) + (7) = 7 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (5) (0) (8)
                              try rw [show (0) + (8) + 1 + (5) = 14 by lib_nat] at h
                              try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                              try rw [show (0) + (5) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (5) (0) (10)
                              try rw [show (0) + (10) + 1 + (5) = 16 by lib_nat] at h
                              try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                              try rw [show (0) + (5) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (5) (0) (12)
                              try rw [show (0) + (12) + 1 + (5) = 18 by lib_nat] at h
                              try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                              try rw [show (0) + (5) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (12))) (K.neg (K.mul (Zs K x (6)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (6) (0) (4)
                                try rw [show (0) + (4) + 1 + (6) = 11 by lib_nat] at h
                                try rw [show (0) + (4) + 1 = 5 by lib_nat] at h
                                try rw [show (0) + (6) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (14))) (K.neg (K.mul (Zs K x (7)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (7) (0) (5)
                                try rw [show (0) + (5) + 1 + (7) = 13 by lib_nat] at h
                                try rw [show (0) + (5) + 1 = 6 by lib_nat] at h
                                try rw [show (0) + (7) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (6) (0) (8)
                                try rw [show (0) + (8) + 1 + (6) = 15 by lib_nat] at h
                                try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                                try rw [show (0) + (6) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (6) (0) (10)
                                try rw [show (0) + (10) + 1 + (6) = 17 by lib_nat] at h
                                try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                                try rw [show (0) + (6) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (6) (0) (12)
                                try rw [show (0) + (12) + 1 + (6) = 19 by lib_nat] at h
                                try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                try rw [show (0) + (6) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (13))) (K.neg (K.mul (Zs K x (6)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (7) (0) (4)
                                  try rw [show (0) + (4) + 1 + (7) = 12 by lib_nat] at h
                                  try rw [show (0) + (4) + 1 = 5 by lib_nat] at h
                                  try rw [show (0) + (7) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (8)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (7) (0) (6)
                                  try rw [show (0) + (6) + 1 + (7) = 14 by lib_nat] at h
                                  try rw [show (0) + (6) + 1 = 7 by lib_nat] at h
                                  try rw [show (0) + (7) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (7) (0) (8)
                                  try rw [show (0) + (8) + 1 + (7) = 16 by lib_nat] at h
                                  try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                                  try rw [show (0) + (7) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (7) (0) (10)
                                  try rw [show (0) + (10) + 1 + (7) = 18 by lib_nat] at h
                                  try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                                  try rw [show (0) + (7) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (7) (0) (12)
                                  try rw [show (0) + (12) + 1 + (7) = 20 by lib_nat] at h
                                  try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                  try rw [show (0) + (7) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (6)))))) := by
                                    have h := A2.mk K O x hT (5) (0) (7)
                                    try rw [show (0) + (7) + 1 + (5) = 13 by lib_nat] at h
                                    try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                                    try rw [show (0) + (5) = 5 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (8)))))) := by
                                    have h := A2.mk K O x hT (7) (0) (7)
                                    try rw [show (0) + (7) + 1 + (7) = 15 by lib_nat] at h
                                    try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                                    try rw [show (0) + (7) = 7 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (8)))))) := by
                                    have h := A2.mk K O x hT (7) (0) (9)
                                    try rw [show (0) + (9) + 1 + (7) = 17 by lib_nat] at h
                                    try rw [show (0) + (9) + 1 = 10 by lib_nat] at h
                                    try rw [show (0) + (7) = 7 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8)))))) := by
                                    have h := A2.mk K O x hT (7) (0) (11)
                                    try rw [show (0) + (11) + 1 + (7) = 19 by lib_nat] at h
                                    try rw [show (0) + (11) + 1 = 12 by lib_nat] at h
                                    try rw [show (0) + (7) = 7 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                    have h := A2.mk K O x hT (7) (0) (13)
                                    try rw [show (0) + (13) + 1 + (7) = 21 by lib_nat] at h
                                    try rw [show (0) + (13) + 1 = 14 by lib_nat] at h
                                    try rw [show (0) + (7) = 7 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                                    have h := A2.mk K O x hT (4) (7) (2)
                                    try rw [show (7) + (2) + 1 + (4) = 14 by lib_nat] at h
                                    try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                                    try rw [show (7) + (4) = 11 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t8 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (11))))) := A1.Dn K O x hD (8) (2) (8) (9) (10) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  have t9 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (13))))) := A1.Dn K O x hD (8) (4) (8) (9) (10) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (12))))) := A1.Dn K O x hD (9) (2) (9) (10) (11) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (6)))))) := by
                                      have h := A2.mk K O x hT (5) (0) (8)
                                      try rw [show (0) + (8) + 1 + (5) = 14 by lib_nat] at h
                                      try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                                      try rw [show (0) + (5) = 5 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (8)))))) := by
                                      have h := A2.mk K O x hT (7) (0) (8)
                                      try rw [show (0) + (8) + 1 + (7) = 16 by lib_nat] at h
                                      try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                                      try rw [show (0) + (7) = 7 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (8)))))) := by
                                      have h := A2.mk K O x hT (7) (0) (10)
                                      try rw [show (0) + (10) + 1 + (7) = 18 by lib_nat] at h
                                      try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                                      try rw [show (0) + (7) = 7 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                                      have h := A2.mk K O x hT (7) (0) (12)
                                      try rw [show (0) + (12) + 1 + (7) = 20 by lib_nat] at h
                                      try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                      try rw [show (0) + (7) = 7 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                                      have h := A2.mk K O x hT (7) (0) (14)
                                      try rw [show (0) + (14) + 1 + (7) = 22 by lib_nat] at h
                                      try rw [show (0) + (14) + 1 = 15 by lib_nat] at h
                                      try rw [show (0) + (7) = 7 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (3) (7) (2)
                                      try rw [show (7) + (2) + 1 + (3) = 13 by lib_nat] at h
                                      try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                                      try rw [show (7) + (3) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                                      have h := A2.mk K O x hT (5) (7) (2)
                                      try rw [show (7) + (2) + 1 + (5) = 15 by lib_nat] at h
                                      try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                                      try rw [show (7) + (5) = 12 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t9 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))))) := A1.Dn K O x hD (8) (3) (8) (9) (10) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (11))))) := A1.Dn K O x hD (9) (1) (9) (10) (11) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    have t11 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))))) := A1.Dn K O x hD (9) (3) (9) (10) (11) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) t11) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24)))) (K.neg (K.mul (Zs K x (11)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (6)))))) := by
                                        have h := A2.mk K O x hT (5) (0) (9)
                                        try rw [show (0) + (9) + 1 + (5) = 15 by lib_nat] at h
                                        try rw [show (0) + (9) + 1 = 10 by lib_nat] at h
                                        try rw [show (0) + (5) = 5 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (7) (0) (9)
                                        try rw [show (0) + (9) + 1 + (7) = 17 by lib_nat] at h
                                        try rw [show (0) + (9) + 1 = 10 by lib_nat] at h
                                        try rw [show (0) + (7) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (7) (0) (11)
                                        try rw [show (0) + (11) + 1 + (7) = 19 by lib_nat] at h
                                        try rw [show (0) + (11) + 1 = 12 by lib_nat] at h
                                        try rw [show (0) + (7) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (7) (0) (13)
                                        try rw [show (0) + (13) + 1 + (7) = 21 by lib_nat] at h
                                        try rw [show (0) + (13) + 1 = 14 by lib_nat] at h
                                        try rw [show (0) + (7) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (7) (0) (15)
                                        try rw [show (0) + (15) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (0) + (15) + 1 = 16 by lib_nat] at h
                                        try rw [show (0) + (7) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (3) (7) (1)
                                        try rw [show (7) + (1) + 1 + (3) = 12 by lib_nat] at h
                                        try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                                        try rw [show (7) + (3) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (13)))))) := by
                                        have h := A2.mk K O x hT (5) (7) (1)
                                        try rw [show (7) + (1) + 1 + (5) = 14 by lib_nat] at h
                                        try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                                        try rw [show (7) + (5) = 12 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                                        have h := A2.mk K O x hT (5) (7) (3)
                                        try rw [show (7) + (3) + 1 + (5) = 16 by lib_nat] at h
                                        try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                                        try rw [show (7) + (5) = 12 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (13))))) := A1.Dn K O x hD (10) (2) (10) (11) (12) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25)))) (K.neg (K.mul (Zs K x (12)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (6)))))) := by
                                          have h := A2.mk K O x hT (5) (0) (10)
                                          try rw [show (0) + (10) + 1 + (5) = 16 by lib_nat] at h
                                          try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                                          try rw [show (0) + (5) = 5 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (8)))))) := by
                                          have h := A2.mk K O x hT (7) (0) (10)
                                          try rw [show (0) + (10) + 1 + (7) = 18 by lib_nat] at h
                                          try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                                          try rw [show (0) + (7) = 7 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                                          have h := A2.mk K O x hT (7) (0) (12)
                                          try rw [show (0) + (12) + 1 + (7) = 20 by lib_nat] at h
                                          try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                          try rw [show (0) + (7) = 7 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                                          have h := A2.mk K O x hT (7) (0) (14)
                                          try rw [show (0) + (14) + 1 + (7) = 22 by lib_nat] at h
                                          try rw [show (0) + (14) + 1 = 15 by lib_nat] at h
                                          try rw [show (0) + (7) = 7 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (8)))))) := by
                                          have h := A2.mk K O x hT (7) (0) (16)
                                          try rw [show (0) + (16) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (0) + (16) + 1 = 17 by lib_nat] at h
                                          try rw [show (0) + (7) = 7 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (4) (7) (1)
                                          try rw [show (7) + (1) + 1 + (4) = 13 by lib_nat] at h
                                          try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                                          try rw [show (7) + (4) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (5) (7) (2)
                                          try rw [show (7) + (2) + 1 + (5) = 15 by lib_nat] at h
                                          try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                                          try rw [show (7) + (5) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (5) (7) (4)
                                          try rw [show (7) + (4) + 1 + (5) = 17 by lib_nat] at h
                                          try rw [show (7) + (4) + 1 = 12 by lib_nat] at h
                                          try rw [show (7) + (5) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (13))))) := A1.Dn K O x hD (11) (1) (11) (12) (13) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26)))) (K.neg (K.mul (Zs K x (13)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (6)))))) := by
                                            have h := A2.mk K O x hT (5) (0) (11)
                                            try rw [show (0) + (11) + 1 + (5) = 17 by lib_nat] at h
                                            try rw [show (0) + (11) + 1 = 12 by lib_nat] at h
                                            try rw [show (0) + (5) = 5 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8)))))) := by
                                            have h := A2.mk K O x hT (7) (0) (11)
                                            try rw [show (0) + (11) + 1 + (7) = 19 by lib_nat] at h
                                            try rw [show (0) + (11) + 1 = 12 by lib_nat] at h
                                            try rw [show (0) + (7) = 7 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                            have h := A2.mk K O x hT (7) (0) (13)
                                            try rw [show (0) + (13) + 1 + (7) = 21 by lib_nat] at h
                                            try rw [show (0) + (13) + 1 = 14 by lib_nat] at h
                                            try rw [show (0) + (7) = 7 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                                            have h := A2.mk K O x hT (7) (0) (15)
                                            try rw [show (0) + (15) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (0) + (15) + 1 = 16 by lib_nat] at h
                                            try rw [show (0) + (7) = 7 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (8)))))) := by
                                            have h := A2.mk K O x hT (7) (0) (17)
                                            try rw [show (0) + (17) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (0) + (17) + 1 = 18 by lib_nat] at h
                                            try rw [show (0) + (7) = 7 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (5) (7) (1)
                                            try rw [show (7) + (1) + 1 + (5) = 14 by lib_nat] at h
                                            try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                                            try rw [show (7) + (5) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (5) (7) (3)
                                            try rw [show (7) + (3) + 1 + (5) = 16 by lib_nat] at h
                                            try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                                            try rw [show (7) + (5) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (6) (7) (4)
                                            try rw [show (7) + (4) + 1 + (6) = 18 by lib_nat] at h
                                            try rw [show (7) + (4) + 1 = 12 by lib_nat] at h
                                            try rw [show (7) + (6) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27)))) (K.neg (K.mul (Zs K x (14)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (6)))))) := by
                                              have h := A2.mk K O x hT (5) (0) (12)
                                              try rw [show (0) + (12) + 1 + (5) = 18 by lib_nat] at h
                                              try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                              try rw [show (0) + (5) = 5 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (7) (0) (12)
                                              try rw [show (0) + (12) + 1 + (7) = 20 by lib_nat] at h
                                              try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                              try rw [show (0) + (7) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (7) (0) (14)
                                              try rw [show (0) + (14) + 1 + (7) = 22 by lib_nat] at h
                                              try rw [show (0) + (14) + 1 = 15 by lib_nat] at h
                                              try rw [show (0) + (7) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (7) (0) (16)
                                              try rw [show (0) + (16) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (0) + (16) + 1 = 17 by lib_nat] at h
                                              try rw [show (0) + (7) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (7) (0) (18)
                                              try rw [show (0) + (18) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (0) + (18) + 1 = 19 by lib_nat] at h
                                              try rw [show (0) + (7) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (6) (7) (1)
                                              try rw [show (7) + (1) + 1 + (6) = 15 by lib_nat] at h
                                              try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                                              try rw [show (7) + (6) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (6) (7) (3)
                                              try rw [show (7) + (3) + 1 + (6) = 17 by lib_nat] at h
                                              try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                                              try rw [show (7) + (6) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (6) (7) (5)
                                              try rw [show (7) + (5) + 1 + (6) = 19 by lib_nat] at h
                                              try rw [show (7) + (5) + 1 = 13 by lib_nat] at h
                                              try rw [show (7) + (6) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28)))) (K.neg (K.mul (Zs K x (15)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (6)))))) := by
                                                have h := A2.mk K O x hT (5) (0) (13)
                                                try rw [show (0) + (13) + 1 + (5) = 19 by lib_nat] at h
                                                try rw [show (0) + (13) + 1 = 14 by lib_nat] at h
                                                try rw [show (0) + (5) = 5 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (7) (0) (13)
                                                try rw [show (0) + (13) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (0) + (13) + 1 = 14 by lib_nat] at h
                                                try rw [show (0) + (7) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (7) (0) (15)
                                                try rw [show (0) + (15) + 1 + (7) = 23 by lib_nat] at h
                                                try rw [show (0) + (15) + 1 = 16 by lib_nat] at h
                                                try rw [show (0) + (7) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (7) (0) (17)
                                                try rw [show (0) + (17) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (0) + (17) + 1 = 18 by lib_nat] at h
                                                try rw [show (0) + (7) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (7) (0) (19)
                                                try rw [show (0) + (19) + 1 + (7) = 27 by lib_nat] at h
                                                try rw [show (0) + (19) + 1 = 20 by lib_nat] at h
                                                try rw [show (0) + (7) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (7) (7) (1)
                                                try rw [show (7) + (1) + 1 + (7) = 16 by lib_nat] at h
                                                try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                                                try rw [show (7) + (7) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (7) (7) (3)
                                                try rw [show (7) + (3) + 1 + (7) = 18 by lib_nat] at h
                                                try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                                                try rw [show (7) + (7) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (7) (7) (5)
                                                try rw [show (7) + (5) + 1 + (7) = 20 by lib_nat] at h
                                                try rw [show (7) + (5) + 1 = 13 by lib_nat] at h
                                                try rw [show (7) + (7) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                            | succ w =>
                                              rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 17)) (Zs K x (w + 19))) (Zs K x (w + 21))) (Zs K x (w + 23))) (Zs K x (w + 25))) (Zs K x (w + 27))) (Zs K x (w + 29)))) (K.neg (K.mul (Zs K x (w + 16)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14)))))))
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
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 21))) (K.neg (K.mul (Zs K x (6)) (Zs K x (w + 16)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (0) (4)
                                                try rw [show (0) + (4) + 1 + (w + 15) = w + 20 by lib_nat] at h
                                                try rw [show (0) + (4) + 1 = 5 by lib_nat] at h
                                                try rw [show (0) + (w + 15) = w + 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 23))) (K.neg (K.mul (Zs K x (8)) (Zs K x (w + 16)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (0) (6)
                                                try rw [show (0) + (6) + 1 + (w + 15) = w + 22 by lib_nat] at h
                                                try rw [show (0) + (6) + 1 = 7 by lib_nat] at h
                                                try rw [show (0) + (w + 15) = w + 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 25))) (K.neg (K.mul (Zs K x (10)) (Zs K x (w + 16)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (0) (8)
                                                try rw [show (0) + (8) + 1 + (w + 15) = w + 24 by lib_nat] at h
                                                try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                                                try rw [show (0) + (w + 15) = w + 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (12)) (Zs K x (w + 16)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (0) (10)
                                                try rw [show (0) + (10) + 1 + (w + 15) = w + 26 by lib_nat] at h
                                                try rw [show (0) + (10) + 1 = 11 by lib_nat] at h
                                                try rw [show (0) + (w + 15) = w + 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (14)) (Zs K x (w + 16)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (0) (12)
                                                try rw [show (0) + (12) + 1 + (w + 15) = w + 28 by lib_nat] at h
                                                try rw [show (0) + (12) + 1 = 13 by lib_nat] at h
                                                try rw [show (0) + (w + 15) = w + 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                | succ i =>
                  cases i with
                  | zero =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))) (K.neg (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (6))) (K.neg (K.mul (Zs K x (4)) (Zs K x (4)))))) := by
                        have h := A2.mk K O x hT (2) (1) (1)
                        try rw [show (1) + (1) + 1 + (2) = 5 by lib_nat] at h
                        try rw [show (1) + (1) + 1 = 3 by lib_nat] at h
                        try rw [show (1) + (2) = 3 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (10))) (K.neg (K.mul (Zs K x (4)) (Zs K x (8)))))) := by
                        have h := A2.mk K O x hT (6) (1) (1)
                        try rw [show (1) + (1) + 1 + (6) = 9 by lib_nat] at h
                        try rw [show (1) + (1) + 1 = 3 by lib_nat] at h
                        try rw [show (1) + (6) = 7 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (3)))))) := by
                        have h := A2.mk K O x hT (1) (1) (8)
                        try rw [show (1) + (8) + 1 + (1) = 11 by lib_nat] at h
                        try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                        try rw [show (1) + (1) = 2 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (4)))))) := by
                        have h := A2.mk K O x hT (2) (1) (11)
                        try rw [show (1) + (11) + 1 + (2) = 15 by lib_nat] at h
                        try rw [show (1) + (11) + 1 = 13 by lib_nat] at h
                        try rw [show (1) + (2) = 3 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (4))))) := A1.Dn K O x hD (2) (1) (2) (3) (4) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t5 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (8))))) := A1.Dn K O x hD (2) (5) (2) (3) (4) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (14))))) := A1.Dn K O x hD (2) (11) (2) (3) (4) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))) (K.neg (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (9))) (K.neg (K.mul (Zs K x (4)) (Zs K x (7)))))) := by
                          have h := A2.mk K O x hT (5) (1) (1)
                          try rw [show (1) + (1) + 1 + (5) = 8 by lib_nat] at h
                          try rw [show (1) + (1) + 1 = 3 by lib_nat] at h
                          try rw [show (1) + (5) = 6 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (11))) (K.neg (K.mul (Zs K x (4)) (Zs K x (9)))))) := by
                          have h := A2.mk K O x hT (7) (1) (1)
                          try rw [show (1) + (1) + 1 + (7) = 10 by lib_nat] at h
                          try rw [show (1) + (1) + 1 = 3 by lib_nat] at h
                          try rw [show (1) + (7) = 8 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (13))) (K.neg (K.mul (Zs K x (11)) (Zs K x (4)))))) := by
                          have h := A2.mk K O x hT (2) (1) (8)
                          try rw [show (1) + (8) + 1 + (2) = 12 by lib_nat] at h
                          try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                          try rw [show (1) + (2) = 3 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (15))) (K.neg (K.mul (Zs K x (13)) (Zs K x (4)))))) := by
                          have h := A2.mk K O x hT (2) (1) (10)
                          try rw [show (1) + (10) + 1 + (2) = 14 by lib_nat] at h
                          try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                          try rw [show (1) + (2) = 3 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (4)))))) := by
                          have h := A2.mk K O x hT (2) (1) (12)
                          try rw [show (1) + (12) + 1 + (2) = 16 by lib_nat] at h
                          try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                          try rw [show (1) + (2) = 3 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (10))) (K.neg (K.mul (Zs K x (5)) (Zs K x (7)))))) := by
                            have h := A2.mk K O x hT (5) (1) (2)
                            try rw [show (1) + (2) + 1 + (5) = 9 by lib_nat] at h
                            try rw [show (1) + (2) + 1 = 4 by lib_nat] at h
                            try rw [show (1) + (5) = 6 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (12))) (K.neg (K.mul (Zs K x (5)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (7) (1) (2)
                            try rw [show (1) + (2) + 1 + (7) = 11 by lib_nat] at h
                            try rw [show (1) + (2) + 1 = 4 by lib_nat] at h
                            try rw [show (1) + (7) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (5)))))) := by
                            have h := A2.mk K O x hT (3) (1) (8)
                            try rw [show (1) + (8) + 1 + (3) = 13 by lib_nat] at h
                            try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                            try rw [show (1) + (3) = 4 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (5)))))) := by
                            have h := A2.mk K O x hT (3) (1) (10)
                            try rw [show (1) + (10) + 1 + (3) = 15 by lib_nat] at h
                            try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                            try rw [show (1) + (3) = 4 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (5)))))) := by
                            have h := A2.mk K O x hT (3) (1) (12)
                            try rw [show (1) + (12) + 1 + (3) = 17 by lib_nat] at h
                            try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                            try rw [show (1) + (3) = 4 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (11))) (K.neg (K.mul (Zs K x (6)) (Zs K x (7)))))) := by
                              have h := A2.mk K O x hT (5) (1) (3)
                              try rw [show (1) + (3) + 1 + (5) = 10 by lib_nat] at h
                              try rw [show (1) + (3) + 1 = 5 by lib_nat] at h
                              try rw [show (1) + (5) = 6 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (13))) (K.neg (K.mul (Zs K x (6)) (Zs K x (9)))))) := by
                              have h := A2.mk K O x hT (7) (1) (3)
                              try rw [show (1) + (3) + 1 + (7) = 12 by lib_nat] at h
                              try rw [show (1) + (3) + 1 = 5 by lib_nat] at h
                              try rw [show (1) + (7) = 8 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (4) (1) (8)
                              try rw [show (1) + (8) + 1 + (4) = 14 by lib_nat] at h
                              try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                              try rw [show (1) + (4) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (4) (1) (10)
                              try rw [show (1) + (10) + 1 + (4) = 16 by lib_nat] at h
                              try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                              try rw [show (1) + (4) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (4) (1) (12)
                              try rw [show (1) + (12) + 1 + (4) = 18 by lib_nat] at h
                              try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                              try rw [show (1) + (4) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (12))) (K.neg (K.mul (Zs K x (7)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (5) (1) (4)
                                try rw [show (1) + (4) + 1 + (5) = 11 by lib_nat] at h
                                try rw [show (1) + (4) + 1 = 6 by lib_nat] at h
                                try rw [show (1) + (5) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (14))) (K.neg (K.mul (Zs K x (7)) (Zs K x (9)))))) := by
                                have h := A2.mk K O x hT (7) (1) (4)
                                try rw [show (1) + (4) + 1 + (7) = 13 by lib_nat] at h
                                try rw [show (1) + (4) + 1 = 6 by lib_nat] at h
                                try rw [show (1) + (7) = 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (5) (1) (8)
                                try rw [show (1) + (8) + 1 + (5) = 15 by lib_nat] at h
                                try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                                try rw [show (1) + (5) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (5) (1) (10)
                                try rw [show (1) + (10) + 1 + (5) = 17 by lib_nat] at h
                                try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                                try rw [show (1) + (5) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (5) (1) (12)
                                try rw [show (1) + (12) + 1 + (5) = 19 by lib_nat] at h
                                try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                try rw [show (1) + (5) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (13))) (K.neg (K.mul (Zs K x (7)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (6) (1) (4)
                                  try rw [show (1) + (4) + 1 + (6) = 12 by lib_nat] at h
                                  try rw [show (1) + (4) + 1 = 6 by lib_nat] at h
                                  try rw [show (1) + (6) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (15))) (K.neg (K.mul (Zs K x (8)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (7) (1) (5)
                                  try rw [show (1) + (5) + 1 + (7) = 14 by lib_nat] at h
                                  try rw [show (1) + (5) + 1 = 7 by lib_nat] at h
                                  try rw [show (1) + (7) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (6) (1) (8)
                                  try rw [show (1) + (8) + 1 + (6) = 16 by lib_nat] at h
                                  try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                                  try rw [show (1) + (6) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (6) (1) (10)
                                  try rw [show (1) + (10) + 1 + (6) = 18 by lib_nat] at h
                                  try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                                  try rw [show (1) + (6) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (6) (1) (12)
                                  try rw [show (1) + (12) + 1 + (6) = 20 by lib_nat] at h
                                  try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                  try rw [show (1) + (6) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (14))) (K.neg (K.mul (Zs K x (7)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (7) (1) (4)
                                    try rw [show (1) + (4) + 1 + (7) = 13 by lib_nat] at h
                                    try rw [show (1) + (4) + 1 = 6 by lib_nat] at h
                                    try rw [show (1) + (7) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (7) (1) (6)
                                    try rw [show (1) + (6) + 1 + (7) = 15 by lib_nat] at h
                                    try rw [show (1) + (6) + 1 = 8 by lib_nat] at h
                                    try rw [show (1) + (7) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (7) (1) (8)
                                    try rw [show (1) + (8) + 1 + (7) = 17 by lib_nat] at h
                                    try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                                    try rw [show (1) + (7) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (7) (1) (10)
                                    try rw [show (1) + (10) + 1 + (7) = 19 by lib_nat] at h
                                    try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                                    try rw [show (1) + (7) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (7) (1) (12)
                                    try rw [show (1) + (12) + 1 + (7) = 21 by lib_nat] at h
                                    try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                    try rw [show (1) + (7) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (7)))))) := by
                                      have h := A2.mk K O x hT (5) (1) (7)
                                      try rw [show (1) + (7) + 1 + (5) = 14 by lib_nat] at h
                                      try rw [show (1) + (7) + 1 = 9 by lib_nat] at h
                                      try rw [show (1) + (5) = 6 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (9)))))) := by
                                      have h := A2.mk K O x hT (7) (1) (7)
                                      try rw [show (1) + (7) + 1 + (7) = 16 by lib_nat] at h
                                      try rw [show (1) + (7) + 1 = 9 by lib_nat] at h
                                      try rw [show (1) + (7) = 8 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (9)))))) := by
                                      have h := A2.mk K O x hT (7) (1) (9)
                                      try rw [show (1) + (9) + 1 + (7) = 18 by lib_nat] at h
                                      try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                                      try rw [show (1) + (7) = 8 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9)))))) := by
                                      have h := A2.mk K O x hT (7) (1) (11)
                                      try rw [show (1) + (11) + 1 + (7) = 20 by lib_nat] at h
                                      try rw [show (1) + (11) + 1 = 13 by lib_nat] at h
                                      try rw [show (1) + (7) = 8 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                                      have h := A2.mk K O x hT (7) (1) (13)
                                      try rw [show (1) + (13) + 1 + (7) = 22 by lib_nat] at h
                                      try rw [show (1) + (13) + 1 = 15 by lib_nat] at h
                                      try rw [show (1) + (7) = 8 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                                      have h := A2.mk K O x hT (4) (8) (2)
                                      try rw [show (8) + (2) + 1 + (4) = 15 by lib_nat] at h
                                      try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                                      try rw [show (8) + (4) = 12 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t8 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (12))))) := A1.Dn K O x hD (9) (2) (9) (10) (11) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    have t9 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (14))))) := A1.Dn K O x hD (9) (4) (9) (10) (11) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (13))))) := A1.Dn K O x hD (10) (2) (10) (11) (12) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24)))) (K.neg (K.mul (Zs K x (11)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (7)))))) := by
                                        have h := A2.mk K O x hT (5) (1) (8)
                                        try rw [show (1) + (8) + 1 + (5) = 15 by lib_nat] at h
                                        try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                                        try rw [show (1) + (5) = 6 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (9)))))) := by
                                        have h := A2.mk K O x hT (7) (1) (8)
                                        try rw [show (1) + (8) + 1 + (7) = 17 by lib_nat] at h
                                        try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                                        try rw [show (1) + (7) = 8 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9)))))) := by
                                        have h := A2.mk K O x hT (7) (1) (10)
                                        try rw [show (1) + (10) + 1 + (7) = 19 by lib_nat] at h
                                        try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                                        try rw [show (1) + (7) = 8 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                                        have h := A2.mk K O x hT (7) (1) (12)
                                        try rw [show (1) + (12) + 1 + (7) = 21 by lib_nat] at h
                                        try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                        try rw [show (1) + (7) = 8 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                                        have h := A2.mk K O x hT (7) (1) (14)
                                        try rw [show (1) + (14) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (1) + (14) + 1 = 16 by lib_nat] at h
                                        try rw [show (1) + (7) = 8 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (14)))))) := by
                                        have h := A2.mk K O x hT (5) (8) (0)
                                        try rw [show (8) + (0) + 1 + (5) = 14 by lib_nat] at h
                                        try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                                        try rw [show (8) + (5) = 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (13))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (2) (8) (1)
                                        try rw [show (8) + (1) + 1 + (2) = 12 by lib_nat] at h
                                        try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                                        try rw [show (8) + (2) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14)))))) := by
                                        have h := A2.mk K O x hT (5) (8) (2)
                                        try rw [show (8) + (2) + 1 + (5) = 16 by lib_nat] at h
                                        try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                                        try rw [show (8) + (5) = 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))))) := A1.Dn K O x hD (10) (3) (10) (11) (12) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25)))) (K.neg (K.mul (Zs K x (12)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (7)))))) := by
                                          have h := A2.mk K O x hT (5) (1) (9)
                                          try rw [show (1) + (9) + 1 + (5) = 16 by lib_nat] at h
                                          try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                                          try rw [show (1) + (5) = 6 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (9)))))) := by
                                          have h := A2.mk K O x hT (7) (1) (9)
                                          try rw [show (1) + (9) + 1 + (7) = 18 by lib_nat] at h
                                          try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                                          try rw [show (1) + (7) = 8 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                                          have h := A2.mk K O x hT (7) (1) (13)
                                          try rw [show (1) + (13) + 1 + (7) = 22 by lib_nat] at h
                                          try rw [show (1) + (13) + 1 = 15 by lib_nat] at h
                                          try rw [show (1) + (7) = 8 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (4)))))) := by
                                          have h := A2.mk K O x hT (2) (1) (16)
                                          try rw [show (1) + (16) + 1 + (2) = 20 by lib_nat] at h
                                          try rw [show (1) + (16) + 1 = 18 by lib_nat] at h
                                          try rw [show (1) + (2) = 3 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (25))) (K.neg (K.mul (Zs K x (21)) (Zs K x (6)))))) := by
                                          have h := A2.mk K O x hT (4) (1) (18)
                                          try rw [show (1) + (18) + 1 + (4) = 24 by lib_nat] at h
                                          try rw [show (1) + (18) + 1 = 20 by lib_nat] at h
                                          try rw [show (1) + (4) = 5 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (11)))))) := by
                                          have h := A2.mk K O x hT (7) (3) (7)
                                          try rw [show (3) + (7) + 1 + (7) = 18 by lib_nat] at h
                                          try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                                          try rw [show (3) + (7) = 10 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (7) (5) (7)
                                          try rw [show (5) + (7) + 1 + (7) = 20 by lib_nat] at h
                                          try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (14)))))) := by
                                          have h := A2.mk K O x hT (5) (8) (1)
                                          try rw [show (8) + (1) + 1 + (5) = 15 by lib_nat] at h
                                          try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                                          try rw [show (8) + (5) = 13 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (14))))) := A1.Dn K O x hD (11) (2) (11) (12) (13) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26)))) (K.neg (K.mul (Zs K x (13)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (7)))))) := by
                                            have h := A2.mk K O x hT (5) (1) (10)
                                            try rw [show (1) + (10) + 1 + (5) = 17 by lib_nat] at h
                                            try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                                            try rw [show (1) + (5) = 6 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9)))))) := by
                                            have h := A2.mk K O x hT (7) (1) (10)
                                            try rw [show (1) + (10) + 1 + (7) = 19 by lib_nat] at h
                                            try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                                            try rw [show (1) + (7) = 8 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                                            have h := A2.mk K O x hT (7) (1) (14)
                                            try rw [show (1) + (14) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (1) + (14) + 1 = 16 by lib_nat] at h
                                            try rw [show (1) + (7) = 8 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (4)))))) := by
                                            have h := A2.mk K O x hT (2) (1) (17)
                                            try rw [show (1) + (17) + 1 + (2) = 21 by lib_nat] at h
                                            try rw [show (1) + (17) + 1 = 19 by lib_nat] at h
                                            try rw [show (1) + (2) = 3 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (26))) (K.neg (K.mul (Zs K x (21)) (Zs K x (7)))))) := by
                                            have h := A2.mk K O x hT (5) (1) (18)
                                            try rw [show (1) + (18) + 1 + (5) = 25 by lib_nat] at h
                                            try rw [show (1) + (18) + 1 = 20 by lib_nat] at h
                                            try rw [show (1) + (5) = 6 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (11)))))) := by
                                            have h := A2.mk K O x hT (7) (3) (8)
                                            try rw [show (3) + (8) + 1 + (7) = 19 by lib_nat] at h
                                            try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                            try rw [show (3) + (7) = 10 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (7) (6) (6)
                                            try rw [show (6) + (6) + 1 + (7) = 20 by lib_nat] at h
                                            try rw [show (6) + (6) + 1 = 13 by lib_nat] at h
                                            try rw [show (6) + (7) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (5) (8) (2)
                                            try rw [show (8) + (2) + 1 + (5) = 16 by lib_nat] at h
                                            try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                                            try rw [show (8) + (5) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (14))))) := A1.Dn K O x hD (12) (1) (12) (13) (14) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27)))) (K.neg (K.mul (Zs K x (14)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7)))))) := by
                                              have h := A2.mk K O x hT (5) (1) (11)
                                              try rw [show (1) + (11) + 1 + (5) = 18 by lib_nat] at h
                                              try rw [show (1) + (11) + 1 = 13 by lib_nat] at h
                                              try rw [show (1) + (5) = 6 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9)))))) := by
                                              have h := A2.mk K O x hT (7) (1) (11)
                                              try rw [show (1) + (11) + 1 + (7) = 20 by lib_nat] at h
                                              try rw [show (1) + (11) + 1 = 13 by lib_nat] at h
                                              try rw [show (1) + (7) = 8 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (9)))))) := by
                                              have h := A2.mk K O x hT (7) (1) (15)
                                              try rw [show (1) + (15) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (1) + (15) + 1 = 17 by lib_nat] at h
                                              try rw [show (1) + (7) = 8 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (4)))))) := by
                                              have h := A2.mk K O x hT (2) (1) (18)
                                              try rw [show (1) + (18) + 1 + (2) = 22 by lib_nat] at h
                                              try rw [show (1) + (18) + 1 = 20 by lib_nat] at h
                                              try rw [show (1) + (2) = 3 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (27))) (K.neg (K.mul (Zs K x (22)) (Zs K x (7)))))) := by
                                              have h := A2.mk K O x hT (5) (1) (19)
                                              try rw [show (1) + (19) + 1 + (5) = 26 by lib_nat] at h
                                              try rw [show (1) + (19) + 1 = 21 by lib_nat] at h
                                              try rw [show (1) + (5) = 6 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                                              have h := A2.mk K O x hT (7) (3) (9)
                                              try rw [show (3) + (9) + 1 + (7) = 20 by lib_nat] at h
                                              try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                              try rw [show (3) + (7) = 10 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (7) (6) (7)
                                              try rw [show (6) + (7) + 1 + (7) = 21 by lib_nat] at h
                                              try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                              try rw [show (6) + (7) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (5) (8) (3)
                                              try rw [show (8) + (3) + 1 + (5) = 17 by lib_nat] at h
                                              try rw [show (8) + (3) + 1 = 12 by lib_nat] at h
                                              try rw [show (8) + (5) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28)))) (K.neg (K.mul (Zs K x (15)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (7)))))) := by
                                                have h := A2.mk K O x hT (5) (1) (12)
                                                try rw [show (1) + (12) + 1 + (5) = 19 by lib_nat] at h
                                                try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                                try rw [show (1) + (5) = 6 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                                                have h := A2.mk K O x hT (7) (1) (12)
                                                try rw [show (1) + (12) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                                try rw [show (1) + (7) = 8 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (9)))))) := by
                                                have h := A2.mk K O x hT (7) (1) (16)
                                                try rw [show (1) + (16) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (1) + (16) + 1 = 18 by lib_nat] at h
                                                try rw [show (1) + (7) = 8 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (4)))))) := by
                                                have h := A2.mk K O x hT (2) (1) (19)
                                                try rw [show (1) + (19) + 1 + (2) = 23 by lib_nat] at h
                                                try rw [show (1) + (19) + 1 = 21 by lib_nat] at h
                                                try rw [show (1) + (2) = 3 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (28))) (K.neg (K.mul (Zs K x (22)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (6) (1) (19)
                                                try rw [show (1) + (19) + 1 + (6) = 27 by lib_nat] at h
                                                try rw [show (1) + (19) + 1 = 21 by lib_nat] at h
                                                try rw [show (1) + (6) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                                have h := A2.mk K O x hT (7) (3) (10)
                                                try rw [show (3) + (10) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (7) (7) (6)
                                                try rw [show (7) + (6) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (7) + (6) + 1 = 14 by lib_nat] at h
                                                try rw [show (7) + (7) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (6) (8) (3)
                                                try rw [show (8) + (3) + 1 + (6) = 18 by lib_nat] at h
                                                try rw [show (8) + (3) + 1 = 12 by lib_nat] at h
                                                try rw [show (8) + (6) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29)))) (K.neg (K.mul (Zs K x (16)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (7)))))) := by
                                                  have h := A2.mk K O x hT (5) (1) (13)
                                                  try rw [show (1) + (13) + 1 + (5) = 20 by lib_nat] at h
                                                  try rw [show (1) + (13) + 1 = 15 by lib_nat] at h
                                                  try rw [show (1) + (5) = 6 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                                                  have h := A2.mk K O x hT (7) (1) (13)
                                                  try rw [show (1) + (13) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (1) + (13) + 1 = 15 by lib_nat] at h
                                                  try rw [show (1) + (7) = 8 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (9)))))) := by
                                                  have h := A2.mk K O x hT (7) (1) (17)
                                                  try rw [show (1) + (17) + 1 + (7) = 26 by lib_nat] at h
                                                  try rw [show (1) + (17) + 1 = 19 by lib_nat] at h
                                                  try rw [show (1) + (7) = 8 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (4)))))) := by
                                                  have h := A2.mk K O x hT (2) (1) (20)
                                                  try rw [show (1) + (20) + 1 + (2) = 24 by lib_nat] at h
                                                  try rw [show (1) + (20) + 1 = 22 by lib_nat] at h
                                                  try rw [show (1) + (2) = 3 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (29))) (K.neg (K.mul (Zs K x (23)) (Zs K x (8)))))) := by
                                                  have h := A2.mk K O x hT (6) (1) (20)
                                                  try rw [show (1) + (20) + 1 + (6) = 28 by lib_nat] at h
                                                  try rw [show (1) + (20) + 1 = 22 by lib_nat] at h
                                                  try rw [show (1) + (6) = 7 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                                                  have h := A2.mk K O x hT (7) (3) (11)
                                                  try rw [show (3) + (11) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (3) + (11) + 1 = 15 by lib_nat] at h
                                                  try rw [show (3) + (7) = 10 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15)))))) := by
                                                  have h := A2.mk K O x hT (7) (7) (7)
                                                  try rw [show (7) + (7) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                                  try rw [show (7) + (7) = 14 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (7) (8) (3)
                                                  try rw [show (8) + (3) + 1 + (7) = 19 by lib_nat] at h
                                                  try rw [show (8) + (3) + 1 = 12 by lib_nat] at h
                                                  try rw [show (8) + (7) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                              | succ w =>
                                                rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 18)) (Zs K x (w + 20))) (Zs K x (w + 22))) (Zs K x (w + 24))) (Zs K x (w + 26))) (Zs K x (w + 28))) (Zs K x (w + 30)))) (K.neg (K.mul (Zs K x (w + 17)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15)))))))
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
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 22))) (K.neg (K.mul (Zs K x (7)) (Zs K x (w + 17)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (1) (4)
                                                  try rw [show (1) + (4) + 1 + (w + 15) = w + 21 by lib_nat] at h
                                                  try rw [show (1) + (4) + 1 = 6 by lib_nat] at h
                                                  try rw [show (1) + (w + 15) = w + 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 24))) (K.neg (K.mul (Zs K x (9)) (Zs K x (w + 17)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (1) (6)
                                                  try rw [show (1) + (6) + 1 + (w + 15) = w + 23 by lib_nat] at h
                                                  try rw [show (1) + (6) + 1 = 8 by lib_nat] at h
                                                  try rw [show (1) + (w + 15) = w + 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (11)) (Zs K x (w + 17)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (1) (8)
                                                  try rw [show (1) + (8) + 1 + (w + 15) = w + 25 by lib_nat] at h
                                                  try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                                                  try rw [show (1) + (w + 15) = w + 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (13)) (Zs K x (w + 17)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (1) (10)
                                                  try rw [show (1) + (10) + 1 + (w + 15) = w + 27 by lib_nat] at h
                                                  try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                                                  try rw [show (1) + (w + 15) = w + 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (15)) (Zs K x (w + 17)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (1) (12)
                                                  try rw [show (1) + (12) + 1 + (w + 15) = w + 29 by lib_nat] at h
                                                  try rw [show (1) + (12) + 1 = 14 by lib_nat] at h
                                                  try rw [show (1) + (w + 15) = w + 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                  | succ i =>
                    cases i with
                    | zero =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))) (K.neg (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (7))) (K.neg (K.mul (Zs K x (5)) (Zs K x (5)))))) := by
                          have h := A2.mk K O x hT (2) (2) (1)
                          try rw [show (2) + (1) + 1 + (2) = 6 by lib_nat] at h
                          try rw [show (2) + (1) + 1 = 4 by lib_nat] at h
                          try rw [show (2) + (2) = 4 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (11))) (K.neg (K.mul (Zs K x (5)) (Zs K x (9)))))) := by
                          have h := A2.mk K O x hT (6) (2) (1)
                          try rw [show (2) + (1) + 1 + (6) = 10 by lib_nat] at h
                          try rw [show (2) + (1) + 1 = 4 by lib_nat] at h
                          try rw [show (2) + (6) = 8 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (4)))))) := by
                          have h := A2.mk K O x hT (1) (2) (8)
                          try rw [show (2) + (8) + 1 + (1) = 12 by lib_nat] at h
                          try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                          try rw [show (2) + (1) = 3 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (5)))))) := by
                          have h := A2.mk K O x hT (2) (2) (11)
                          try rw [show (2) + (11) + 1 + (2) = 16 by lib_nat] at h
                          try rw [show (2) + (11) + 1 = 14 by lib_nat] at h
                          try rw [show (2) + (2) = 4 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (5))))) := A1.Dn K O x hD (3) (1) (3) (4) (5) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t5 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (9))))) := A1.Dn K O x hD (3) (5) (3) (4) (5) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (15))))) := A1.Dn K O x hD (3) (11) (3) (4) (5) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (10))) (K.neg (K.mul (Zs K x (5)) (Zs K x (8)))))) := by
                            have h := A2.mk K O x hT (5) (2) (1)
                            try rw [show (2) + (1) + 1 + (5) = 9 by lib_nat] at h
                            try rw [show (2) + (1) + 1 = 4 by lib_nat] at h
                            try rw [show (2) + (5) = 7 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (12))) (K.neg (K.mul (Zs K x (5)) (Zs K x (10)))))) := by
                            have h := A2.mk K O x hT (7) (2) (1)
                            try rw [show (2) + (1) + 1 + (7) = 11 by lib_nat] at h
                            try rw [show (2) + (1) + 1 = 4 by lib_nat] at h
                            try rw [show (2) + (7) = 9 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (14))) (K.neg (K.mul (Zs K x (12)) (Zs K x (5)))))) := by
                            have h := A2.mk K O x hT (2) (2) (8)
                            try rw [show (2) + (8) + 1 + (2) = 13 by lib_nat] at h
                            try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                            try rw [show (2) + (2) = 4 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (5)))))) := by
                            have h := A2.mk K O x hT (2) (2) (10)
                            try rw [show (2) + (10) + 1 + (2) = 15 by lib_nat] at h
                            try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                            try rw [show (2) + (2) = 4 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (5)))))) := by
                            have h := A2.mk K O x hT (2) (2) (12)
                            try rw [show (2) + (12) + 1 + (2) = 17 by lib_nat] at h
                            try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                            try rw [show (2) + (2) = 4 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (11))) (K.neg (K.mul (Zs K x (6)) (Zs K x (8)))))) := by
                              have h := A2.mk K O x hT (5) (2) (2)
                              try rw [show (2) + (2) + 1 + (5) = 10 by lib_nat] at h
                              try rw [show (2) + (2) + 1 = 5 by lib_nat] at h
                              try rw [show (2) + (5) = 7 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (13))) (K.neg (K.mul (Zs K x (6)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (7) (2) (2)
                              try rw [show (2) + (2) + 1 + (7) = 12 by lib_nat] at h
                              try rw [show (2) + (2) + 1 = 5 by lib_nat] at h
                              try rw [show (2) + (7) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (3) (2) (8)
                              try rw [show (2) + (8) + 1 + (3) = 14 by lib_nat] at h
                              try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                              try rw [show (2) + (3) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (3) (2) (10)
                              try rw [show (2) + (10) + 1 + (3) = 16 by lib_nat] at h
                              try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                              try rw [show (2) + (3) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (3) (2) (12)
                              try rw [show (2) + (12) + 1 + (3) = 18 by lib_nat] at h
                              try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                              try rw [show (2) + (3) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (12))) (K.neg (K.mul (Zs K x (7)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (5) (2) (3)
                                try rw [show (2) + (3) + 1 + (5) = 11 by lib_nat] at h
                                try rw [show (2) + (3) + 1 = 6 by lib_nat] at h
                                try rw [show (2) + (5) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (14))) (K.neg (K.mul (Zs K x (7)) (Zs K x (10)))))) := by
                                have h := A2.mk K O x hT (7) (2) (3)
                                try rw [show (2) + (3) + 1 + (7) = 13 by lib_nat] at h
                                try rw [show (2) + (3) + 1 = 6 by lib_nat] at h
                                try rw [show (2) + (7) = 9 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (4) (2) (8)
                                try rw [show (2) + (8) + 1 + (4) = 15 by lib_nat] at h
                                try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                                try rw [show (2) + (4) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (4) (2) (10)
                                try rw [show (2) + (10) + 1 + (4) = 17 by lib_nat] at h
                                try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                try rw [show (2) + (4) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (4) (2) (12)
                                try rw [show (2) + (12) + 1 + (4) = 19 by lib_nat] at h
                                try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                try rw [show (2) + (4) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (13))) (K.neg (K.mul (Zs K x (8)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (5) (2) (4)
                                  try rw [show (2) + (4) + 1 + (5) = 12 by lib_nat] at h
                                  try rw [show (2) + (4) + 1 = 7 by lib_nat] at h
                                  try rw [show (2) + (5) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (15))) (K.neg (K.mul (Zs K x (8)) (Zs K x (10)))))) := by
                                  have h := A2.mk K O x hT (7) (2) (4)
                                  try rw [show (2) + (4) + 1 + (7) = 14 by lib_nat] at h
                                  try rw [show (2) + (4) + 1 = 7 by lib_nat] at h
                                  try rw [show (2) + (7) = 9 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (5) (2) (8)
                                  try rw [show (2) + (8) + 1 + (5) = 16 by lib_nat] at h
                                  try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                                  try rw [show (2) + (5) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (5) (2) (10)
                                  try rw [show (2) + (10) + 1 + (5) = 18 by lib_nat] at h
                                  try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                  try rw [show (2) + (5) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (5) (2) (12)
                                  try rw [show (2) + (12) + 1 + (5) = 20 by lib_nat] at h
                                  try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                  try rw [show (2) + (5) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (14))) (K.neg (K.mul (Zs K x (8)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (6) (2) (4)
                                    try rw [show (2) + (4) + 1 + (6) = 13 by lib_nat] at h
                                    try rw [show (2) + (4) + 1 = 7 by lib_nat] at h
                                    try rw [show (2) + (6) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (7) (2) (5)
                                    try rw [show (2) + (5) + 1 + (7) = 15 by lib_nat] at h
                                    try rw [show (2) + (5) + 1 = 8 by lib_nat] at h
                                    try rw [show (2) + (7) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (6) (2) (8)
                                    try rw [show (2) + (8) + 1 + (6) = 17 by lib_nat] at h
                                    try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                                    try rw [show (2) + (6) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (6) (2) (10)
                                    try rw [show (2) + (10) + 1 + (6) = 19 by lib_nat] at h
                                    try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                    try rw [show (2) + (6) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (6) (2) (12)
                                    try rw [show (2) + (12) + 1 + (6) = 21 by lib_nat] at h
                                    try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                    try rw [show (2) + (6) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (15))) (K.neg (K.mul (Zs K x (8)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (7) (2) (4)
                                      try rw [show (2) + (4) + 1 + (7) = 14 by lib_nat] at h
                                      try rw [show (2) + (4) + 1 = 7 by lib_nat] at h
                                      try rw [show (2) + (7) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (7) (2) (6)
                                      try rw [show (2) + (6) + 1 + (7) = 16 by lib_nat] at h
                                      try rw [show (2) + (6) + 1 = 9 by lib_nat] at h
                                      try rw [show (2) + (7) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (7) (2) (8)
                                      try rw [show (2) + (8) + 1 + (7) = 18 by lib_nat] at h
                                      try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                                      try rw [show (2) + (7) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (7) (2) (10)
                                      try rw [show (2) + (10) + 1 + (7) = 20 by lib_nat] at h
                                      try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                      try rw [show (2) + (7) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (7) (2) (12)
                                      try rw [show (2) + (12) + 1 + (7) = 22 by lib_nat] at h
                                      try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                      try rw [show (2) + (7) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24)))) (K.neg (K.mul (Zs K x (11)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (5) (2) (7)
                                        try rw [show (2) + (7) + 1 + (5) = 15 by lib_nat] at h
                                        try rw [show (2) + (7) + 1 = 10 by lib_nat] at h
                                        try rw [show (2) + (5) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (10)))))) := by
                                        have h := A2.mk K O x hT (7) (2) (7)
                                        try rw [show (2) + (7) + 1 + (7) = 17 by lib_nat] at h
                                        try rw [show (2) + (7) + 1 = 10 by lib_nat] at h
                                        try rw [show (2) + (7) = 9 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (10)))))) := by
                                        have h := A2.mk K O x hT (7) (2) (9)
                                        try rw [show (2) + (9) + 1 + (7) = 19 by lib_nat] at h
                                        try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                                        try rw [show (2) + (7) = 9 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                                        have h := A2.mk K O x hT (7) (2) (11)
                                        try rw [show (2) + (11) + 1 + (7) = 21 by lib_nat] at h
                                        try rw [show (2) + (11) + 1 = 14 by lib_nat] at h
                                        try rw [show (2) + (7) = 9 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                        have h := A2.mk K O x hT (7) (2) (13)
                                        try rw [show (2) + (13) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (2) + (13) + 1 = 16 by lib_nat] at h
                                        try rw [show (2) + (7) = 9 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                                        have h := A2.mk K O x hT (4) (9) (2)
                                        try rw [show (9) + (2) + 1 + (4) = 16 by lib_nat] at h
                                        try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                                        try rw [show (9) + (4) = 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t8 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (13))))) := A1.Dn K O x hD (10) (2) (10) (11) (12) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      have t9 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (15))))) := A1.Dn K O x hD (10) (4) (10) (11) (12) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (14))))) := A1.Dn K O x hD (11) (2) (11) (12) (13) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25)))) (K.neg (K.mul (Zs K x (12)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (8)))))) := by
                                          have h := A2.mk K O x hT (5) (2) (8)
                                          try rw [show (2) + (8) + 1 + (5) = 16 by lib_nat] at h
                                          try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                                          try rw [show (2) + (5) = 7 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (10)))))) := by
                                          have h := A2.mk K O x hT (7) (2) (8)
                                          try rw [show (2) + (8) + 1 + (7) = 18 by lib_nat] at h
                                          try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                                          try rw [show (2) + (7) = 9 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                                          have h := A2.mk K O x hT (7) (2) (10)
                                          try rw [show (2) + (10) + 1 + (7) = 20 by lib_nat] at h
                                          try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                          try rw [show (2) + (7) = 9 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                                          have h := A2.mk K O x hT (7) (2) (12)
                                          try rw [show (2) + (12) + 1 + (7) = 22 by lib_nat] at h
                                          try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                          try rw [show (2) + (7) = 9 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                                          have h := A2.mk K O x hT (7) (2) (14)
                                          try rw [show (2) + (14) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (2) + (14) + 1 = 17 by lib_nat] at h
                                          try rw [show (2) + (7) = 9 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (15)))))) := by
                                          have h := A2.mk K O x hT (5) (9) (0)
                                          try rw [show (9) + (0) + 1 + (5) = 15 by lib_nat] at h
                                          try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                                          try rw [show (9) + (5) = 14 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (14))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (2) (9) (1)
                                          try rw [show (9) + (1) + 1 + (2) = 13 by lib_nat] at h
                                          try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                                          try rw [show (9) + (2) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (15)))))) := by
                                          have h := A2.mk K O x hT (5) (9) (2)
                                          try rw [show (9) + (2) + 1 + (5) = 17 by lib_nat] at h
                                          try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                                          try rw [show (9) + (5) = 14 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))))) := A1.Dn K O x hD (11) (3) (11) (12) (13) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26)))) (K.neg (K.mul (Zs K x (13)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8)))))) := by
                                            have h := A2.mk K O x hT (5) (2) (9)
                                            try rw [show (2) + (9) + 1 + (5) = 17 by lib_nat] at h
                                            try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                                            try rw [show (2) + (5) = 7 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (10)))))) := by
                                            have h := A2.mk K O x hT (7) (2) (9)
                                            try rw [show (2) + (9) + 1 + (7) = 19 by lib_nat] at h
                                            try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                                            try rw [show (2) + (7) = 9 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                            have h := A2.mk K O x hT (7) (2) (13)
                                            try rw [show (2) + (13) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (2) + (13) + 1 = 16 by lib_nat] at h
                                            try rw [show (2) + (7) = 9 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10)))))) := by
                                            have h := A2.mk K O x hT (7) (2) (15)
                                            try rw [show (2) + (15) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (2) + (15) + 1 = 18 by lib_nat] at h
                                            try rw [show (2) + (7) = 9 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (5)))))) := by
                                            have h := A2.mk K O x hT (2) (2) (16)
                                            try rw [show (2) + (16) + 1 + (2) = 21 by lib_nat] at h
                                            try rw [show (2) + (16) + 1 = 19 by lib_nat] at h
                                            try rw [show (2) + (2) = 4 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (12)))))) := by
                                            have h := A2.mk K O x hT (7) (4) (7)
                                            try rw [show (4) + (7) + 1 + (7) = 19 by lib_nat] at h
                                            try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                                            try rw [show (4) + (7) = 11 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (15)))))) := by
                                            have h := A2.mk K O x hT (5) (9) (1)
                                            try rw [show (9) + (1) + 1 + (5) = 16 by lib_nat] at h
                                            try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                                            try rw [show (9) + (5) = 14 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                                            have h := A2.mk K O x hT (5) (9) (3)
                                            try rw [show (9) + (3) + 1 + (5) = 18 by lib_nat] at h
                                            try rw [show (9) + (3) + 1 = 13 by lib_nat] at h
                                            try rw [show (9) + (5) = 14 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (15))))) := A1.Dn K O x hD (12) (2) (12) (13) (14) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27)))) (K.neg (K.mul (Zs K x (14)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                                              have h := A2.mk K O x hT (5) (2) (10)
                                              try rw [show (2) + (10) + 1 + (5) = 18 by lib_nat] at h
                                              try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                              try rw [show (2) + (5) = 7 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                                              have h := A2.mk K O x hT (7) (2) (10)
                                              try rw [show (2) + (10) + 1 + (7) = 20 by lib_nat] at h
                                              try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                              try rw [show (2) + (7) = 9 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                                              have h := A2.mk K O x hT (7) (2) (14)
                                              try rw [show (2) + (14) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (2) + (14) + 1 = 17 by lib_nat] at h
                                              try rw [show (2) + (7) = 9 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (10)))))) := by
                                              have h := A2.mk K O x hT (7) (2) (16)
                                              try rw [show (2) + (16) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (2) + (16) + 1 = 19 by lib_nat] at h
                                              try rw [show (2) + (7) = 9 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (5)))))) := by
                                              have h := A2.mk K O x hT (2) (2) (17)
                                              try rw [show (2) + (17) + 1 + (2) = 22 by lib_nat] at h
                                              try rw [show (2) + (17) + 1 = 20 by lib_nat] at h
                                              try rw [show (2) + (2) = 4 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (12)))))) := by
                                              have h := A2.mk K O x hT (7) (4) (8)
                                              try rw [show (4) + (8) + 1 + (7) = 20 by lib_nat] at h
                                              try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                              try rw [show (4) + (7) = 11 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (5) (9) (2)
                                              try rw [show (9) + (2) + 1 + (5) = 17 by lib_nat] at h
                                              try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                                              try rw [show (9) + (5) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (5) (9) (4)
                                              try rw [show (9) + (4) + 1 + (5) = 19 by lib_nat] at h
                                              try rw [show (9) + (4) + 1 = 14 by lib_nat] at h
                                              try rw [show (9) + (5) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (15))))) := A1.Dn K O x hD (13) (1) (13) (14) (15) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28)))) (K.neg (K.mul (Zs K x (15)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (5) (2) (11)
                                                try rw [show (2) + (11) + 1 + (5) = 19 by lib_nat] at h
                                                try rw [show (2) + (11) + 1 = 14 by lib_nat] at h
                                                try rw [show (2) + (5) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                                                have h := A2.mk K O x hT (7) (2) (11)
                                                try rw [show (2) + (11) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (2) + (11) + 1 = 14 by lib_nat] at h
                                                try rw [show (2) + (7) = 9 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10)))))) := by
                                                have h := A2.mk K O x hT (7) (2) (15)
                                                try rw [show (2) + (15) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (2) + (15) + 1 = 18 by lib_nat] at h
                                                try rw [show (2) + (7) = 9 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (5)))))) := by
                                                have h := A2.mk K O x hT (2) (2) (18)
                                                try rw [show (2) + (18) + 1 + (2) = 23 by lib_nat] at h
                                                try rw [show (2) + (18) + 1 = 21 by lib_nat] at h
                                                try rw [show (2) + (2) = 4 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (28))) (K.neg (K.mul (Zs K x (23)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (5) (2) (19)
                                                try rw [show (2) + (19) + 1 + (5) = 27 by lib_nat] at h
                                                try rw [show (2) + (19) + 1 = 22 by lib_nat] at h
                                                try rw [show (2) + (5) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12)))))) := by
                                                have h := A2.mk K O x hT (7) (4) (9)
                                                try rw [show (4) + (9) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                                try rw [show (4) + (7) = 11 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (7) (7) (7)
                                                try rw [show (7) + (7) + 1 + (7) = 22 by lib_nat] at h
                                                try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                                try rw [show (7) + (7) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (5) (9) (3)
                                                try rw [show (9) + (3) + 1 + (5) = 18 by lib_nat] at h
                                                try rw [show (9) + (3) + 1 = 13 by lib_nat] at h
                                                try rw [show (9) + (5) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29)))) (K.neg (K.mul (Zs K x (16)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                                                  have h := A2.mk K O x hT (5) (2) (12)
                                                  try rw [show (2) + (12) + 1 + (5) = 20 by lib_nat] at h
                                                  try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                                  try rw [show (2) + (5) = 7 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                                                  have h := A2.mk K O x hT (7) (2) (12)
                                                  try rw [show (2) + (12) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                                  try rw [show (2) + (7) = 9 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (10)))))) := by
                                                  have h := A2.mk K O x hT (7) (2) (16)
                                                  try rw [show (2) + (16) + 1 + (7) = 26 by lib_nat] at h
                                                  try rw [show (2) + (16) + 1 = 19 by lib_nat] at h
                                                  try rw [show (2) + (7) = 9 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (5)))))) := by
                                                  have h := A2.mk K O x hT (2) (2) (19)
                                                  try rw [show (2) + (19) + 1 + (2) = 24 by lib_nat] at h
                                                  try rw [show (2) + (19) + 1 = 22 by lib_nat] at h
                                                  try rw [show (2) + (2) = 4 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (29))) (K.neg (K.mul (Zs K x (23)) (Zs K x (9)))))) := by
                                                  have h := A2.mk K O x hT (6) (2) (19)
                                                  try rw [show (2) + (19) + 1 + (6) = 28 by lib_nat] at h
                                                  try rw [show (2) + (19) + 1 = 22 by lib_nat] at h
                                                  try rw [show (2) + (6) = 8 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                                                  have h := A2.mk K O x hT (7) (4) (10)
                                                  try rw [show (4) + (10) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (7) (8) (6)
                                                  try rw [show (8) + (6) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (8) + (6) + 1 = 15 by lib_nat] at h
                                                  try rw [show (8) + (7) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (6) (9) (3)
                                                  try rw [show (9) + (3) + 1 + (6) = 19 by lib_nat] at h
                                                  try rw [show (9) + (3) + 1 = 13 by lib_nat] at h
                                                  try rw [show (9) + (6) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (30)))) (K.neg (K.mul (Zs K x (17)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                                                    have h := A2.mk K O x hT (5) (2) (13)
                                                    try rw [show (2) + (13) + 1 + (5) = 21 by lib_nat] at h
                                                    try rw [show (2) + (13) + 1 = 16 by lib_nat] at h
                                                    try rw [show (2) + (5) = 7 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                                    have h := A2.mk K O x hT (7) (2) (13)
                                                    try rw [show (2) + (13) + 1 + (7) = 23 by lib_nat] at h
                                                    try rw [show (2) + (13) + 1 = 16 by lib_nat] at h
                                                    try rw [show (2) + (7) = 9 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (10)))))) := by
                                                    have h := A2.mk K O x hT (7) (2) (17)
                                                    try rw [show (2) + (17) + 1 + (7) = 27 by lib_nat] at h
                                                    try rw [show (2) + (17) + 1 = 20 by lib_nat] at h
                                                    try rw [show (2) + (7) = 9 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (5)))))) := by
                                                    have h := A2.mk K O x hT (2) (2) (20)
                                                    try rw [show (2) + (20) + 1 + (2) = 25 by lib_nat] at h
                                                    try rw [show (2) + (20) + 1 = 23 by lib_nat] at h
                                                    try rw [show (2) + (2) = 4 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (30))) (K.neg (K.mul (Zs K x (24)) (Zs K x (9)))))) := by
                                                    have h := A2.mk K O x hT (6) (2) (20)
                                                    try rw [show (2) + (20) + 1 + (6) = 29 by lib_nat] at h
                                                    try rw [show (2) + (20) + 1 = 23 by lib_nat] at h
                                                    try rw [show (2) + (6) = 8 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                                                    have h := A2.mk K O x hT (7) (4) (11)
                                                    try rw [show (4) + (11) + 1 + (7) = 23 by lib_nat] at h
                                                    try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                                    try rw [show (4) + (7) = 11 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (16)))))) := by
                                                    have h := A2.mk K O x hT (7) (8) (7)
                                                    try rw [show (8) + (7) + 1 + (7) = 23 by lib_nat] at h
                                                    try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                                    try rw [show (8) + (7) = 15 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (7) (9) (3)
                                                    try rw [show (9) + (3) + 1 + (7) = 20 by lib_nat] at h
                                                    try rw [show (9) + (3) + 1 = 13 by lib_nat] at h
                                                    try rw [show (9) + (7) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                                | succ w =>
                                                  rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 19)) (Zs K x (w + 21))) (Zs K x (w + 23))) (Zs K x (w + 25))) (Zs K x (w + 27))) (Zs K x (w + 29))) (Zs K x (w + 31)))) (K.neg (K.mul (Zs K x (w + 18)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16)))))))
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
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 23))) (K.neg (K.mul (Zs K x (8)) (Zs K x (w + 18)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (2) (4)
                                                    try rw [show (2) + (4) + 1 + (w + 15) = w + 22 by lib_nat] at h
                                                    try rw [show (2) + (4) + 1 = 7 by lib_nat] at h
                                                    try rw [show (2) + (w + 15) = w + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 25))) (K.neg (K.mul (Zs K x (10)) (Zs K x (w + 18)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (2) (6)
                                                    try rw [show (2) + (6) + 1 + (w + 15) = w + 24 by lib_nat] at h
                                                    try rw [show (2) + (6) + 1 = 9 by lib_nat] at h
                                                    try rw [show (2) + (w + 15) = w + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (12)) (Zs K x (w + 18)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (2) (8)
                                                    try rw [show (2) + (8) + 1 + (w + 15) = w + 26 by lib_nat] at h
                                                    try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                                                    try rw [show (2) + (w + 15) = w + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (14)) (Zs K x (w + 18)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (2) (10)
                                                    try rw [show (2) + (10) + 1 + (w + 15) = w + 28 by lib_nat] at h
                                                    try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                                    try rw [show (2) + (w + 15) = w + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (16)) (Zs K x (w + 18)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (2) (12)
                                                    try rw [show (2) + (12) + 1 + (w + 15) = w + 30 by lib_nat] at h
                                                    try rw [show (2) + (12) + 1 = 15 by lib_nat] at h
                                                    try rw [show (2) + (w + 15) = w + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                    | succ i =>
                      cases i with
                      | zero =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))) (K.neg (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (8))) (K.neg (K.mul (Zs K x (6)) (Zs K x (6)))))) := by
                            have h := A2.mk K O x hT (2) (3) (1)
                            try rw [show (3) + (1) + 1 + (2) = 7 by lib_nat] at h
                            try rw [show (3) + (1) + 1 = 5 by lib_nat] at h
                            try rw [show (3) + (2) = 5 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (12))) (K.neg (K.mul (Zs K x (6)) (Zs K x (10)))))) := by
                            have h := A2.mk K O x hT (6) (3) (1)
                            try rw [show (3) + (1) + 1 + (6) = 11 by lib_nat] at h
                            try rw [show (3) + (1) + 1 = 5 by lib_nat] at h
                            try rw [show (3) + (6) = 9 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (5)))))) := by
                            have h := A2.mk K O x hT (1) (3) (8)
                            try rw [show (3) + (8) + 1 + (1) = 13 by lib_nat] at h
                            try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                            try rw [show (3) + (1) = 4 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (6)))))) := by
                            have h := A2.mk K O x hT (2) (3) (11)
                            try rw [show (3) + (11) + 1 + (2) = 17 by lib_nat] at h
                            try rw [show (3) + (11) + 1 = 15 by lib_nat] at h
                            try rw [show (3) + (2) = 5 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (6))))) := A1.Dn K O x hD (4) (1) (4) (5) (6) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t5 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (10))))) := A1.Dn K O x hD (4) (5) (4) (5) (6) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (16))))) := A1.Dn K O x hD (4) (11) (4) (5) (6) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (11))) (K.neg (K.mul (Zs K x (6)) (Zs K x (9)))))) := by
                              have h := A2.mk K O x hT (5) (3) (1)
                              try rw [show (3) + (1) + 1 + (5) = 10 by lib_nat] at h
                              try rw [show (3) + (1) + 1 = 5 by lib_nat] at h
                              try rw [show (3) + (5) = 8 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (13))) (K.neg (K.mul (Zs K x (6)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (7) (3) (1)
                              try rw [show (3) + (1) + 1 + (7) = 12 by lib_nat] at h
                              try rw [show (3) + (1) + 1 = 5 by lib_nat] at h
                              try rw [show (3) + (7) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (15))) (K.neg (K.mul (Zs K x (13)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (2) (3) (8)
                              try rw [show (3) + (8) + 1 + (2) = 14 by lib_nat] at h
                              try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                              try rw [show (3) + (2) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (2) (3) (10)
                              try rw [show (3) + (10) + 1 + (2) = 16 by lib_nat] at h
                              try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                              try rw [show (3) + (2) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (2) (3) (12)
                              try rw [show (3) + (12) + 1 + (2) = 18 by lib_nat] at h
                              try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                              try rw [show (3) + (2) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (12))) (K.neg (K.mul (Zs K x (7)) (Zs K x (9)))))) := by
                                have h := A2.mk K O x hT (5) (3) (2)
                                try rw [show (3) + (2) + 1 + (5) = 11 by lib_nat] at h
                                try rw [show (3) + (2) + 1 = 6 by lib_nat] at h
                                try rw [show (3) + (5) = 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (14))) (K.neg (K.mul (Zs K x (7)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (7) (3) (2)
                                try rw [show (3) + (2) + 1 + (7) = 13 by lib_nat] at h
                                try rw [show (3) + (2) + 1 = 6 by lib_nat] at h
                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (3) (3) (8)
                                try rw [show (3) + (8) + 1 + (3) = 15 by lib_nat] at h
                                try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                try rw [show (3) + (3) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (3) (3) (10)
                                try rw [show (3) + (10) + 1 + (3) = 17 by lib_nat] at h
                                try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                try rw [show (3) + (3) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (3) (3) (12)
                                try rw [show (3) + (12) + 1 + (3) = 19 by lib_nat] at h
                                try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                try rw [show (3) + (3) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (13))) (K.neg (K.mul (Zs K x (8)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (5) (3) (3)
                                  try rw [show (3) + (3) + 1 + (5) = 12 by lib_nat] at h
                                  try rw [show (3) + (3) + 1 = 7 by lib_nat] at h
                                  try rw [show (3) + (5) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (15))) (K.neg (K.mul (Zs K x (8)) (Zs K x (11)))))) := by
                                  have h := A2.mk K O x hT (7) (3) (3)
                                  try rw [show (3) + (3) + 1 + (7) = 14 by lib_nat] at h
                                  try rw [show (3) + (3) + 1 = 7 by lib_nat] at h
                                  try rw [show (3) + (7) = 10 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (4) (3) (8)
                                  try rw [show (3) + (8) + 1 + (4) = 16 by lib_nat] at h
                                  try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                  try rw [show (3) + (4) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (4) (3) (10)
                                  try rw [show (3) + (10) + 1 + (4) = 18 by lib_nat] at h
                                  try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                  try rw [show (3) + (4) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (4) (3) (12)
                                  try rw [show (3) + (12) + 1 + (4) = 20 by lib_nat] at h
                                  try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                  try rw [show (3) + (4) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (5) (3) (4)
                                    try rw [show (3) + (4) + 1 + (5) = 13 by lib_nat] at h
                                    try rw [show (3) + (4) + 1 = 8 by lib_nat] at h
                                    try rw [show (3) + (5) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                                    have h := A2.mk K O x hT (7) (3) (4)
                                    try rw [show (3) + (4) + 1 + (7) = 15 by lib_nat] at h
                                    try rw [show (3) + (4) + 1 = 8 by lib_nat] at h
                                    try rw [show (3) + (7) = 10 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (5) (3) (8)
                                    try rw [show (3) + (8) + 1 + (5) = 17 by lib_nat] at h
                                    try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                    try rw [show (3) + (5) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (5) (3) (10)
                                    try rw [show (3) + (10) + 1 + (5) = 19 by lib_nat] at h
                                    try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                    try rw [show (3) + (5) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (5) (3) (12)
                                    try rw [show (3) + (12) + 1 + (5) = 21 by lib_nat] at h
                                    try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                    try rw [show (3) + (5) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (6) (3) (4)
                                      try rw [show (3) + (4) + 1 + (6) = 14 by lib_nat] at h
                                      try rw [show (3) + (4) + 1 = 8 by lib_nat] at h
                                      try rw [show (3) + (6) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (7) (3) (5)
                                      try rw [show (3) + (5) + 1 + (7) = 16 by lib_nat] at h
                                      try rw [show (3) + (5) + 1 = 9 by lib_nat] at h
                                      try rw [show (3) + (7) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (6) (3) (8)
                                      try rw [show (3) + (8) + 1 + (6) = 18 by lib_nat] at h
                                      try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                      try rw [show (3) + (6) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (6) (3) (10)
                                      try rw [show (3) + (10) + 1 + (6) = 20 by lib_nat] at h
                                      try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                      try rw [show (3) + (6) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (6) (3) (12)
                                      try rw [show (3) + (12) + 1 + (6) = 22 by lib_nat] at h
                                      try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                      try rw [show (3) + (6) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24)))) (K.neg (K.mul (Zs K x (11)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (7) (3) (4)
                                        try rw [show (3) + (4) + 1 + (7) = 15 by lib_nat] at h
                                        try rw [show (3) + (4) + 1 = 8 by lib_nat] at h
                                        try rw [show (3) + (7) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (7) (3) (6)
                                        try rw [show (3) + (6) + 1 + (7) = 17 by lib_nat] at h
                                        try rw [show (3) + (6) + 1 = 10 by lib_nat] at h
                                        try rw [show (3) + (7) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (7) (3) (8)
                                        try rw [show (3) + (8) + 1 + (7) = 19 by lib_nat] at h
                                        try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                        try rw [show (3) + (7) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (7) (3) (10)
                                        try rw [show (3) + (10) + 1 + (7) = 21 by lib_nat] at h
                                        try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                        try rw [show (3) + (7) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (7) (3) (12)
                                        try rw [show (3) + (12) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                        try rw [show (3) + (7) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25)))) (K.neg (K.mul (Zs K x (12)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (9)))))) := by
                                          have h := A2.mk K O x hT (5) (3) (7)
                                          try rw [show (3) + (7) + 1 + (5) = 16 by lib_nat] at h
                                          try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                                          try rw [show (3) + (5) = 8 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (11)))))) := by
                                          have h := A2.mk K O x hT (7) (3) (7)
                                          try rw [show (3) + (7) + 1 + (7) = 18 by lib_nat] at h
                                          try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                                          try rw [show (3) + (7) = 10 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                                          have h := A2.mk K O x hT (7) (3) (9)
                                          try rw [show (3) + (9) + 1 + (7) = 20 by lib_nat] at h
                                          try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                          try rw [show (3) + (7) = 10 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                                          have h := A2.mk K O x hT (7) (3) (11)
                                          try rw [show (3) + (11) + 1 + (7) = 22 by lib_nat] at h
                                          try rw [show (3) + (11) + 1 = 15 by lib_nat] at h
                                          try rw [show (3) + (7) = 10 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                          have h := A2.mk K O x hT (7) (3) (13)
                                          try rw [show (3) + (13) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (3) + (13) + 1 = 17 by lib_nat] at h
                                          try rw [show (3) + (7) = 10 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                                          have h := A2.mk K O x hT (4) (10) (2)
                                          try rw [show (10) + (2) + 1 + (4) = 17 by lib_nat] at h
                                          try rw [show (10) + (2) + 1 = 13 by lib_nat] at h
                                          try rw [show (10) + (4) = 14 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t8 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (14))))) := A1.Dn K O x hD (11) (2) (11) (12) (13) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        have t9 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (16))))) := A1.Dn K O x hD (11) (4) (11) (12) (13) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (15))))) := A1.Dn K O x hD (12) (2) (12) (13) (14) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26)))) (K.neg (K.mul (Zs K x (13)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9)))))) := by
                                            have h := A2.mk K O x hT (5) (3) (8)
                                            try rw [show (3) + (8) + 1 + (5) = 17 by lib_nat] at h
                                            try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                            try rw [show (3) + (5) = 8 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (11)))))) := by
                                            have h := A2.mk K O x hT (7) (3) (8)
                                            try rw [show (3) + (8) + 1 + (7) = 19 by lib_nat] at h
                                            try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                            try rw [show (3) + (7) = 10 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                            have h := A2.mk K O x hT (7) (3) (10)
                                            try rw [show (3) + (10) + 1 + (7) = 21 by lib_nat] at h
                                            try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                            try rw [show (3) + (7) = 10 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                            have h := A2.mk K O x hT (7) (3) (12)
                                            try rw [show (3) + (12) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                            try rw [show (3) + (7) = 10 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                            have h := A2.mk K O x hT (7) (3) (14)
                                            try rw [show (3) + (14) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (3) + (14) + 1 = 18 by lib_nat] at h
                                            try rw [show (3) + (7) = 10 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (16)))))) := by
                                            have h := A2.mk K O x hT (5) (10) (0)
                                            try rw [show (10) + (0) + 1 + (5) = 16 by lib_nat] at h
                                            try rw [show (10) + (0) + 1 = 11 by lib_nat] at h
                                            try rw [show (10) + (5) = 15 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (15))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (2) (10) (1)
                                            try rw [show (10) + (1) + 1 + (2) = 14 by lib_nat] at h
                                            try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                                            try rw [show (10) + (2) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (16)))))) := by
                                            have h := A2.mk K O x hT (5) (10) (2)
                                            try rw [show (10) + (2) + 1 + (5) = 18 by lib_nat] at h
                                            try rw [show (10) + (2) + 1 = 13 by lib_nat] at h
                                            try rw [show (10) + (5) = 15 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))))) := A1.Dn K O x hD (12) (3) (12) (13) (14) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27)))) (K.neg (K.mul (Zs K x (14)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9)))))) := by
                                              have h := A2.mk K O x hT (5) (3) (9)
                                              try rw [show (3) + (9) + 1 + (5) = 18 by lib_nat] at h
                                              try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                              try rw [show (3) + (5) = 8 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                                              have h := A2.mk K O x hT (7) (3) (9)
                                              try rw [show (3) + (9) + 1 + (7) = 20 by lib_nat] at h
                                              try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                              try rw [show (3) + (7) = 10 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                              have h := A2.mk K O x hT (7) (3) (13)
                                              try rw [show (3) + (13) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (3) + (13) + 1 = 17 by lib_nat] at h
                                              try rw [show (3) + (7) = 10 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (11)))))) := by
                                              have h := A2.mk K O x hT (7) (3) (15)
                                              try rw [show (3) + (15) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (3) + (15) + 1 = 19 by lib_nat] at h
                                              try rw [show (3) + (7) = 10 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (6)))))) := by
                                              have h := A2.mk K O x hT (2) (3) (16)
                                              try rw [show (3) + (16) + 1 + (2) = 22 by lib_nat] at h
                                              try rw [show (3) + (16) + 1 = 20 by lib_nat] at h
                                              try rw [show (3) + (2) = 5 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (13)))))) := by
                                              have h := A2.mk K O x hT (7) (5) (7)
                                              try rw [show (5) + (7) + 1 + (7) = 20 by lib_nat] at h
                                              try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                              try rw [show (5) + (7) = 12 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (16)))))) := by
                                              have h := A2.mk K O x hT (5) (10) (1)
                                              try rw [show (10) + (1) + 1 + (5) = 17 by lib_nat] at h
                                              try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                                              try rw [show (10) + (5) = 15 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16)))))) := by
                                              have h := A2.mk K O x hT (5) (10) (3)
                                              try rw [show (10) + (3) + 1 + (5) = 19 by lib_nat] at h
                                              try rw [show (10) + (3) + 1 = 14 by lib_nat] at h
                                              try rw [show (10) + (5) = 15 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (16))))) := A1.Dn K O x hD (13) (2) (13) (14) (15) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28)))) (K.neg (K.mul (Zs K x (15)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                                                have h := A2.mk K O x hT (5) (3) (10)
                                                try rw [show (3) + (10) + 1 + (5) = 19 by lib_nat] at h
                                                try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                                try rw [show (3) + (5) = 8 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                                have h := A2.mk K O x hT (7) (3) (10)
                                                try rw [show (3) + (10) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                                have h := A2.mk K O x hT (7) (3) (14)
                                                try rw [show (3) + (14) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (3) + (14) + 1 = 18 by lib_nat] at h
                                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (11)))))) := by
                                                have h := A2.mk K O x hT (7) (3) (16)
                                                try rw [show (3) + (16) + 1 + (7) = 27 by lib_nat] at h
                                                try rw [show (3) + (16) + 1 = 20 by lib_nat] at h
                                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (6)))))) := by
                                                have h := A2.mk K O x hT (2) (3) (17)
                                                try rw [show (3) + (17) + 1 + (2) = 23 by lib_nat] at h
                                                try rw [show (3) + (17) + 1 = 21 by lib_nat] at h
                                                try rw [show (3) + (2) = 5 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (13)))))) := by
                                                have h := A2.mk K O x hT (7) (5) (8)
                                                try rw [show (5) + (8) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                                try rw [show (5) + (7) = 12 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (5) (10) (2)
                                                try rw [show (10) + (2) + 1 + (5) = 18 by lib_nat] at h
                                                try rw [show (10) + (2) + 1 = 13 by lib_nat] at h
                                                try rw [show (10) + (5) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (5) (10) (4)
                                                try rw [show (10) + (4) + 1 + (5) = 20 by lib_nat] at h
                                                try rw [show (10) + (4) + 1 = 15 by lib_nat] at h
                                                try rw [show (10) + (5) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (16))))) := A1.Dn K O x hD (14) (1) (14) (15) (16) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29)))) (K.neg (K.mul (Zs K x (16)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                                                  have h := A2.mk K O x hT (5) (3) (11)
                                                  try rw [show (3) + (11) + 1 + (5) = 20 by lib_nat] at h
                                                  try rw [show (3) + (11) + 1 = 15 by lib_nat] at h
                                                  try rw [show (3) + (5) = 8 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                                                  have h := A2.mk K O x hT (7) (3) (11)
                                                  try rw [show (3) + (11) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (3) + (11) + 1 = 15 by lib_nat] at h
                                                  try rw [show (3) + (7) = 10 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (11)))))) := by
                                                  have h := A2.mk K O x hT (7) (3) (15)
                                                  try rw [show (3) + (15) + 1 + (7) = 26 by lib_nat] at h
                                                  try rw [show (3) + (15) + 1 = 19 by lib_nat] at h
                                                  try rw [show (3) + (7) = 10 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (6)))))) := by
                                                  have h := A2.mk K O x hT (2) (3) (18)
                                                  try rw [show (3) + (18) + 1 + (2) = 24 by lib_nat] at h
                                                  try rw [show (3) + (18) + 1 = 22 by lib_nat] at h
                                                  try rw [show (3) + (2) = 5 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (29))) (K.neg (K.mul (Zs K x (24)) (Zs K x (9)))))) := by
                                                  have h := A2.mk K O x hT (5) (3) (19)
                                                  try rw [show (3) + (19) + 1 + (5) = 28 by lib_nat] at h
                                                  try rw [show (3) + (19) + 1 = 23 by lib_nat] at h
                                                  try rw [show (3) + (5) = 8 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (13)))))) := by
                                                  have h := A2.mk K O x hT (7) (5) (9)
                                                  try rw [show (5) + (9) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                                  try rw [show (5) + (7) = 12 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (7) (8) (7)
                                                  try rw [show (8) + (7) + 1 + (7) = 23 by lib_nat] at h
                                                  try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                                  try rw [show (8) + (7) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (5) (10) (3)
                                                  try rw [show (10) + (3) + 1 + (5) = 19 by lib_nat] at h
                                                  try rw [show (10) + (3) + 1 = 14 by lib_nat] at h
                                                  try rw [show (10) + (5) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (30)))) (K.neg (K.mul (Zs K x (17)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                                                    have h := A2.mk K O x hT (5) (3) (12)
                                                    try rw [show (3) + (12) + 1 + (5) = 21 by lib_nat] at h
                                                    try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                                    try rw [show (3) + (5) = 8 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                                    have h := A2.mk K O x hT (7) (3) (12)
                                                    try rw [show (3) + (12) + 1 + (7) = 23 by lib_nat] at h
                                                    try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                                    try rw [show (3) + (7) = 10 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (11)))))) := by
                                                    have h := A2.mk K O x hT (7) (3) (16)
                                                    try rw [show (3) + (16) + 1 + (7) = 27 by lib_nat] at h
                                                    try rw [show (3) + (16) + 1 = 20 by lib_nat] at h
                                                    try rw [show (3) + (7) = 10 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (6)))))) := by
                                                    have h := A2.mk K O x hT (2) (3) (19)
                                                    try rw [show (3) + (19) + 1 + (2) = 25 by lib_nat] at h
                                                    try rw [show (3) + (19) + 1 = 23 by lib_nat] at h
                                                    try rw [show (3) + (2) = 5 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (30))) (K.neg (K.mul (Zs K x (24)) (Zs K x (10)))))) := by
                                                    have h := A2.mk K O x hT (6) (3) (19)
                                                    try rw [show (3) + (19) + 1 + (6) = 29 by lib_nat] at h
                                                    try rw [show (3) + (19) + 1 = 23 by lib_nat] at h
                                                    try rw [show (3) + (6) = 9 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                                    have h := A2.mk K O x hT (7) (5) (10)
                                                    try rw [show (5) + (10) + 1 + (7) = 23 by lib_nat] at h
                                                    try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (7) (9) (6)
                                                    try rw [show (9) + (6) + 1 + (7) = 23 by lib_nat] at h
                                                    try rw [show (9) + (6) + 1 = 16 by lib_nat] at h
                                                    try rw [show (9) + (7) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (6) (10) (3)
                                                    try rw [show (10) + (3) + 1 + (6) = 20 by lib_nat] at h
                                                    try rw [show (10) + (3) + 1 = 14 by lib_nat] at h
                                                    try rw [show (10) + (6) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29))) (Zs K x (31)))) (K.neg (K.mul (Zs K x (18)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (9)))))) := by
                                                      have h := A2.mk K O x hT (5) (3) (13)
                                                      try rw [show (3) + (13) + 1 + (5) = 22 by lib_nat] at h
                                                      try rw [show (3) + (13) + 1 = 17 by lib_nat] at h
                                                      try rw [show (3) + (5) = 8 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                                      have h := A2.mk K O x hT (7) (3) (13)
                                                      try rw [show (3) + (13) + 1 + (7) = 24 by lib_nat] at h
                                                      try rw [show (3) + (13) + 1 = 17 by lib_nat] at h
                                                      try rw [show (3) + (7) = 10 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (11)))))) := by
                                                      have h := A2.mk K O x hT (7) (3) (17)
                                                      try rw [show (3) + (17) + 1 + (7) = 28 by lib_nat] at h
                                                      try rw [show (3) + (17) + 1 = 21 by lib_nat] at h
                                                      try rw [show (3) + (7) = 10 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (6)))))) := by
                                                      have h := A2.mk K O x hT (2) (3) (20)
                                                      try rw [show (3) + (20) + 1 + (2) = 26 by lib_nat] at h
                                                      try rw [show (3) + (20) + 1 = 24 by lib_nat] at h
                                                      try rw [show (3) + (2) = 5 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (31))) (K.neg (K.mul (Zs K x (25)) (Zs K x (10)))))) := by
                                                      have h := A2.mk K O x hT (6) (3) (20)
                                                      try rw [show (3) + (20) + 1 + (6) = 30 by lib_nat] at h
                                                      try rw [show (3) + (20) + 1 = 24 by lib_nat] at h
                                                      try rw [show (3) + (6) = 9 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13)))))) := by
                                                      have h := A2.mk K O x hT (7) (5) (11)
                                                      try rw [show (5) + (11) + 1 + (7) = 24 by lib_nat] at h
                                                      try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                                      try rw [show (5) + (7) = 12 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (17)))))) := by
                                                      have h := A2.mk K O x hT (7) (9) (7)
                                                      try rw [show (9) + (7) + 1 + (7) = 24 by lib_nat] at h
                                                      try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                                      try rw [show (9) + (7) = 16 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (7) (10) (3)
                                                      try rw [show (10) + (3) + 1 + (7) = 21 by lib_nat] at h
                                                      try rw [show (10) + (3) + 1 = 14 by lib_nat] at h
                                                      try rw [show (10) + (7) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                                  | succ w =>
                                                    rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 20)) (Zs K x (w + 22))) (Zs K x (w + 24))) (Zs K x (w + 26))) (Zs K x (w + 28))) (Zs K x (w + 30))) (Zs K x (w + 32)))) (K.neg (K.mul (Zs K x (w + 19)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17)))))))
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
                                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 24))) (K.neg (K.mul (Zs K x (9)) (Zs K x (w + 19)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (3) (4)
                                                      try rw [show (3) + (4) + 1 + (w + 15) = w + 23 by lib_nat] at h
                                                      try rw [show (3) + (4) + 1 = 8 by lib_nat] at h
                                                      try rw [show (3) + (w + 15) = w + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (11)) (Zs K x (w + 19)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (3) (6)
                                                      try rw [show (3) + (6) + 1 + (w + 15) = w + 25 by lib_nat] at h
                                                      try rw [show (3) + (6) + 1 = 10 by lib_nat] at h
                                                      try rw [show (3) + (w + 15) = w + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (13)) (Zs K x (w + 19)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (3) (8)
                                                      try rw [show (3) + (8) + 1 + (w + 15) = w + 27 by lib_nat] at h
                                                      try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                                      try rw [show (3) + (w + 15) = w + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (15)) (Zs K x (w + 19)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (3) (10)
                                                      try rw [show (3) + (10) + 1 + (w + 15) = w + 29 by lib_nat] at h
                                                      try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                                      try rw [show (3) + (w + 15) = w + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (17)) (Zs K x (w + 19)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (3) (12)
                                                      try rw [show (3) + (12) + 1 + (w + 15) = w + 31 by lib_nat] at h
                                                      try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                                      try rw [show (3) + (w + 15) = w + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                      | succ i =>
                        cases i with
                        | zero =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))) (K.neg (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (9))) (K.neg (K.mul (Zs K x (7)) (Zs K x (7)))))) := by
                              have h := A2.mk K O x hT (2) (4) (1)
                              try rw [show (4) + (1) + 1 + (2) = 8 by lib_nat] at h
                              try rw [show (4) + (1) + 1 = 6 by lib_nat] at h
                              try rw [show (4) + (2) = 6 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (13))) (K.neg (K.mul (Zs K x (7)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (6) (4) (1)
                              try rw [show (4) + (1) + 1 + (6) = 12 by lib_nat] at h
                              try rw [show (4) + (1) + 1 = 6 by lib_nat] at h
                              try rw [show (4) + (6) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (6)))))) := by
                              have h := A2.mk K O x hT (1) (4) (8)
                              try rw [show (4) + (8) + 1 + (1) = 14 by lib_nat] at h
                              try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                              try rw [show (4) + (1) = 5 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (7)))))) := by
                              have h := A2.mk K O x hT (2) (4) (11)
                              try rw [show (4) + (11) + 1 + (2) = 18 by lib_nat] at h
                              try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                              try rw [show (4) + (2) = 6 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (7))))) := A1.Dn K O x hD (5) (1) (5) (6) (7) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t5 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (11))))) := A1.Dn K O x hD (5) (5) (5) (6) (7) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (17))))) := A1.Dn K O x hD (5) (11) (5) (6) (7) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (12))) (K.neg (K.mul (Zs K x (7)) (Zs K x (10)))))) := by
                                have h := A2.mk K O x hT (5) (4) (1)
                                try rw [show (4) + (1) + 1 + (5) = 11 by lib_nat] at h
                                try rw [show (4) + (1) + 1 = 6 by lib_nat] at h
                                try rw [show (4) + (5) = 9 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (14))) (K.neg (K.mul (Zs K x (7)) (Zs K x (12)))))) := by
                                have h := A2.mk K O x hT (7) (4) (1)
                                try rw [show (4) + (1) + 1 + (7) = 13 by lib_nat] at h
                                try rw [show (4) + (1) + 1 = 6 by lib_nat] at h
                                try rw [show (4) + (7) = 11 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (2) (4) (8)
                                try rw [show (4) + (8) + 1 + (2) = 15 by lib_nat] at h
                                try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                try rw [show (4) + (2) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (2) (4) (10)
                                try rw [show (4) + (10) + 1 + (2) = 17 by lib_nat] at h
                                try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                try rw [show (4) + (2) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (2) (4) (12)
                                try rw [show (4) + (12) + 1 + (2) = 19 by lib_nat] at h
                                try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                try rw [show (4) + (2) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (13))) (K.neg (K.mul (Zs K x (8)) (Zs K x (10)))))) := by
                                  have h := A2.mk K O x hT (5) (4) (2)
                                  try rw [show (4) + (2) + 1 + (5) = 12 by lib_nat] at h
                                  try rw [show (4) + (2) + 1 = 7 by lib_nat] at h
                                  try rw [show (4) + (5) = 9 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (15))) (K.neg (K.mul (Zs K x (8)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (2)
                                  try rw [show (4) + (2) + 1 + (7) = 14 by lib_nat] at h
                                  try rw [show (4) + (2) + 1 = 7 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (3) (4) (8)
                                  try rw [show (4) + (8) + 1 + (3) = 16 by lib_nat] at h
                                  try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                  try rw [show (4) + (3) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (3) (4) (10)
                                  try rw [show (4) + (10) + 1 + (3) = 18 by lib_nat] at h
                                  try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                  try rw [show (4) + (3) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (3) (4) (12)
                                  try rw [show (4) + (12) + 1 + (3) = 20 by lib_nat] at h
                                  try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                  try rw [show (4) + (3) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (5) (4) (3)
                                    try rw [show (4) + (3) + 1 + (5) = 13 by lib_nat] at h
                                    try rw [show (4) + (3) + 1 = 8 by lib_nat] at h
                                    try rw [show (4) + (5) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (12)))))) := by
                                    have h := A2.mk K O x hT (7) (4) (3)
                                    try rw [show (4) + (3) + 1 + (7) = 15 by lib_nat] at h
                                    try rw [show (4) + (3) + 1 = 8 by lib_nat] at h
                                    try rw [show (4) + (7) = 11 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (4) (4) (8)
                                    try rw [show (4) + (8) + 1 + (4) = 17 by lib_nat] at h
                                    try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                    try rw [show (4) + (4) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (4) (4) (10)
                                    try rw [show (4) + (10) + 1 + (4) = 19 by lib_nat] at h
                                    try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                    try rw [show (4) + (4) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (4) (4) (12)
                                    try rw [show (4) + (12) + 1 + (4) = 21 by lib_nat] at h
                                    try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                    try rw [show (4) + (4) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (5) (4) (4)
                                      try rw [show (4) + (4) + 1 + (5) = 14 by lib_nat] at h
                                      try rw [show (4) + (4) + 1 = 9 by lib_nat] at h
                                      try rw [show (4) + (5) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                                      have h := A2.mk K O x hT (7) (4) (4)
                                      try rw [show (4) + (4) + 1 + (7) = 16 by lib_nat] at h
                                      try rw [show (4) + (4) + 1 = 9 by lib_nat] at h
                                      try rw [show (4) + (7) = 11 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (5) (4) (8)
                                      try rw [show (4) + (8) + 1 + (5) = 18 by lib_nat] at h
                                      try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                      try rw [show (4) + (5) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (5) (4) (10)
                                      try rw [show (4) + (10) + 1 + (5) = 20 by lib_nat] at h
                                      try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                      try rw [show (4) + (5) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (5) (4) (12)
                                      try rw [show (4) + (12) + 1 + (5) = 22 by lib_nat] at h
                                      try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                      try rw [show (4) + (5) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24)))) (K.neg (K.mul (Zs K x (11)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (6) (4) (4)
                                        try rw [show (4) + (4) + 1 + (6) = 15 by lib_nat] at h
                                        try rw [show (4) + (4) + 1 = 9 by lib_nat] at h
                                        try rw [show (4) + (6) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (7) (4) (5)
                                        try rw [show (4) + (5) + 1 + (7) = 17 by lib_nat] at h
                                        try rw [show (4) + (5) + 1 = 10 by lib_nat] at h
                                        try rw [show (4) + (7) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (6) (4) (8)
                                        try rw [show (4) + (8) + 1 + (6) = 19 by lib_nat] at h
                                        try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                        try rw [show (4) + (6) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (6) (4) (10)
                                        try rw [show (4) + (10) + 1 + (6) = 21 by lib_nat] at h
                                        try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                        try rw [show (4) + (6) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (6) (4) (12)
                                        try rw [show (4) + (12) + 1 + (6) = 23 by lib_nat] at h
                                        try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                        try rw [show (4) + (6) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25)))) (K.neg (K.mul (Zs K x (12)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (7) (4) (4)
                                          try rw [show (4) + (4) + 1 + (7) = 16 by lib_nat] at h
                                          try rw [show (4) + (4) + 1 = 9 by lib_nat] at h
                                          try rw [show (4) + (7) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (7) (4) (6)
                                          try rw [show (4) + (6) + 1 + (7) = 18 by lib_nat] at h
                                          try rw [show (4) + (6) + 1 = 11 by lib_nat] at h
                                          try rw [show (4) + (7) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (7) (4) (8)
                                          try rw [show (4) + (8) + 1 + (7) = 20 by lib_nat] at h
                                          try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                          try rw [show (4) + (7) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (7) (4) (10)
                                          try rw [show (4) + (10) + 1 + (7) = 22 by lib_nat] at h
                                          try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                          try rw [show (4) + (7) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (7) (4) (12)
                                          try rw [show (4) + (12) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                          try rw [show (4) + (7) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26)))) (K.neg (K.mul (Zs K x (13)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (10)))))) := by
                                            have h := A2.mk K O x hT (5) (4) (7)
                                            try rw [show (4) + (7) + 1 + (5) = 17 by lib_nat] at h
                                            try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                                            try rw [show (4) + (5) = 9 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (12)))))) := by
                                            have h := A2.mk K O x hT (7) (4) (7)
                                            try rw [show (4) + (7) + 1 + (7) = 19 by lib_nat] at h
                                            try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                                            try rw [show (4) + (7) = 11 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12)))))) := by
                                            have h := A2.mk K O x hT (7) (4) (9)
                                            try rw [show (4) + (9) + 1 + (7) = 21 by lib_nat] at h
                                            try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                            try rw [show (4) + (7) = 11 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                                            have h := A2.mk K O x hT (7) (4) (11)
                                            try rw [show (4) + (11) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                            try rw [show (4) + (7) = 11 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                            have h := A2.mk K O x hT (7) (4) (13)
                                            try rw [show (4) + (13) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (4) + (13) + 1 = 18 by lib_nat] at h
                                            try rw [show (4) + (7) = 11 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16)))))) := by
                                            have h := A2.mk K O x hT (4) (11) (2)
                                            try rw [show (11) + (2) + 1 + (4) = 18 by lib_nat] at h
                                            try rw [show (11) + (2) + 1 = 14 by lib_nat] at h
                                            try rw [show (11) + (4) = 15 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t8 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (15))))) := A1.Dn K O x hD (12) (2) (12) (13) (14) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          have t9 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (17))))) := A1.Dn K O x hD (12) (4) (12) (13) (14) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (16))))) := A1.Dn K O x hD (13) (2) (13) (14) (15) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27)))) (K.neg (K.mul (Zs K x (14)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                                              have h := A2.mk K O x hT (5) (4) (8)
                                              try rw [show (4) + (8) + 1 + (5) = 18 by lib_nat] at h
                                              try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                              try rw [show (4) + (5) = 9 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (12)))))) := by
                                              have h := A2.mk K O x hT (7) (4) (8)
                                              try rw [show (4) + (8) + 1 + (7) = 20 by lib_nat] at h
                                              try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                              try rw [show (4) + (7) = 11 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                                              have h := A2.mk K O x hT (7) (4) (10)
                                              try rw [show (4) + (10) + 1 + (7) = 22 by lib_nat] at h
                                              try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                              try rw [show (4) + (7) = 11 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                                              have h := A2.mk K O x hT (7) (4) (12)
                                              try rw [show (4) + (12) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                              try rw [show (4) + (7) = 11 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (12)))))) := by
                                              have h := A2.mk K O x hT (7) (4) (14)
                                              try rw [show (4) + (14) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (4) + (14) + 1 = 19 by lib_nat] at h
                                              try rw [show (4) + (7) = 11 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (17)))))) := by
                                              have h := A2.mk K O x hT (5) (11) (0)
                                              try rw [show (11) + (0) + 1 + (5) = 17 by lib_nat] at h
                                              try rw [show (11) + (0) + 1 = 12 by lib_nat] at h
                                              try rw [show (11) + (5) = 16 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (2) (11) (1)
                                              try rw [show (11) + (1) + 1 + (2) = 15 by lib_nat] at h
                                              try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                                              try rw [show (11) + (2) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (17)))))) := by
                                              have h := A2.mk K O x hT (5) (11) (2)
                                              try rw [show (11) + (2) + 1 + (5) = 19 by lib_nat] at h
                                              try rw [show (11) + (2) + 1 = 14 by lib_nat] at h
                                              try rw [show (11) + (5) = 16 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))))) := A1.Dn K O x hD (13) (3) (13) (14) (15) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28)))) (K.neg (K.mul (Zs K x (15)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                                                have h := A2.mk K O x hT (5) (4) (9)
                                                try rw [show (4) + (9) + 1 + (5) = 19 by lib_nat] at h
                                                try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                                try rw [show (4) + (5) = 9 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12)))))) := by
                                                have h := A2.mk K O x hT (7) (4) (9)
                                                try rw [show (4) + (9) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                                try rw [show (4) + (7) = 11 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                                have h := A2.mk K O x hT (7) (4) (13)
                                                try rw [show (4) + (13) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (4) + (13) + 1 = 18 by lib_nat] at h
                                                try rw [show (4) + (7) = 11 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (12)))))) := by
                                                have h := A2.mk K O x hT (7) (4) (15)
                                                try rw [show (4) + (15) + 1 + (7) = 27 by lib_nat] at h
                                                try rw [show (4) + (15) + 1 = 20 by lib_nat] at h
                                                try rw [show (4) + (7) = 11 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (7)))))) := by
                                                have h := A2.mk K O x hT (2) (4) (16)
                                                try rw [show (4) + (16) + 1 + (2) = 23 by lib_nat] at h
                                                try rw [show (4) + (16) + 1 = 21 by lib_nat] at h
                                                try rw [show (4) + (2) = 6 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (14)))))) := by
                                                have h := A2.mk K O x hT (7) (6) (7)
                                                try rw [show (6) + (7) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                                try rw [show (6) + (7) = 13 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (17)))))) := by
                                                have h := A2.mk K O x hT (5) (11) (1)
                                                try rw [show (11) + (1) + 1 + (5) = 18 by lib_nat] at h
                                                try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                                                try rw [show (11) + (5) = 16 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17)))))) := by
                                                have h := A2.mk K O x hT (5) (11) (3)
                                                try rw [show (11) + (3) + 1 + (5) = 20 by lib_nat] at h
                                                try rw [show (11) + (3) + 1 = 15 by lib_nat] at h
                                                try rw [show (11) + (5) = 16 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (17))))) := A1.Dn K O x hD (14) (2) (14) (15) (16) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29)))) (K.neg (K.mul (Zs K x (16)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                                                  have h := A2.mk K O x hT (5) (4) (10)
                                                  try rw [show (4) + (10) + 1 + (5) = 20 by lib_nat] at h
                                                  try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                                  try rw [show (4) + (5) = 9 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                                                  have h := A2.mk K O x hT (7) (4) (10)
                                                  try rw [show (4) + (10) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (12)))))) := by
                                                  have h := A2.mk K O x hT (7) (4) (14)
                                                  try rw [show (4) + (14) + 1 + (7) = 26 by lib_nat] at h
                                                  try rw [show (4) + (14) + 1 = 19 by lib_nat] at h
                                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (12)))))) := by
                                                  have h := A2.mk K O x hT (7) (4) (16)
                                                  try rw [show (4) + (16) + 1 + (7) = 28 by lib_nat] at h
                                                  try rw [show (4) + (16) + 1 = 21 by lib_nat] at h
                                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (7)))))) := by
                                                  have h := A2.mk K O x hT (2) (4) (17)
                                                  try rw [show (4) + (17) + 1 + (2) = 24 by lib_nat] at h
                                                  try rw [show (4) + (17) + 1 = 22 by lib_nat] at h
                                                  try rw [show (4) + (2) = 6 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (14)))))) := by
                                                  have h := A2.mk K O x hT (7) (6) (8)
                                                  try rw [show (6) + (8) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                                                  try rw [show (6) + (7) = 13 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (5) (11) (2)
                                                  try rw [show (11) + (2) + 1 + (5) = 19 by lib_nat] at h
                                                  try rw [show (11) + (2) + 1 = 14 by lib_nat] at h
                                                  try rw [show (11) + (5) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (5) (11) (4)
                                                  try rw [show (11) + (4) + 1 + (5) = 21 by lib_nat] at h
                                                  try rw [show (11) + (4) + 1 = 16 by lib_nat] at h
                                                  try rw [show (11) + (5) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (17))))) := A1.Dn K O x hD (15) (1) (15) (16) (17) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (30)))) (K.neg (K.mul (Zs K x (17)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                                    have h := A2.mk K O x hT (5) (4) (11)
                                                    try rw [show (4) + (11) + 1 + (5) = 21 by lib_nat] at h
                                                    try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                                    try rw [show (4) + (5) = 9 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                                                    have h := A2.mk K O x hT (7) (4) (11)
                                                    try rw [show (4) + (11) + 1 + (7) = 23 by lib_nat] at h
                                                    try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                                    try rw [show (4) + (7) = 11 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (12)))))) := by
                                                    have h := A2.mk K O x hT (7) (4) (15)
                                                    try rw [show (4) + (15) + 1 + (7) = 27 by lib_nat] at h
                                                    try rw [show (4) + (15) + 1 = 20 by lib_nat] at h
                                                    try rw [show (4) + (7) = 11 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (7)))))) := by
                                                    have h := A2.mk K O x hT (2) (4) (18)
                                                    try rw [show (4) + (18) + 1 + (2) = 25 by lib_nat] at h
                                                    try rw [show (4) + (18) + 1 = 23 by lib_nat] at h
                                                    try rw [show (4) + (2) = 6 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (30))) (K.neg (K.mul (Zs K x (25)) (Zs K x (10)))))) := by
                                                    have h := A2.mk K O x hT (5) (4) (19)
                                                    try rw [show (4) + (19) + 1 + (5) = 29 by lib_nat] at h
                                                    try rw [show (4) + (19) + 1 = 24 by lib_nat] at h
                                                    try rw [show (4) + (5) = 9 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (14)))))) := by
                                                    have h := A2.mk K O x hT (7) (6) (9)
                                                    try rw [show (6) + (9) + 1 + (7) = 23 by lib_nat] at h
                                                    try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                                    try rw [show (6) + (7) = 13 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (7) (9) (7)
                                                    try rw [show (9) + (7) + 1 + (7) = 24 by lib_nat] at h
                                                    try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                                    try rw [show (9) + (7) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (5) (11) (3)
                                                    try rw [show (11) + (3) + 1 + (5) = 20 by lib_nat] at h
                                                    try rw [show (11) + (3) + 1 = 15 by lib_nat] at h
                                                    try rw [show (11) + (5) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29))) (Zs K x (31)))) (K.neg (K.mul (Zs K x (18)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                                                      have h := A2.mk K O x hT (5) (4) (12)
                                                      try rw [show (4) + (12) + 1 + (5) = 22 by lib_nat] at h
                                                      try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                                      try rw [show (4) + (5) = 9 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                                                      have h := A2.mk K O x hT (7) (4) (12)
                                                      try rw [show (4) + (12) + 1 + (7) = 24 by lib_nat] at h
                                                      try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                                      try rw [show (4) + (7) = 11 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (12)))))) := by
                                                      have h := A2.mk K O x hT (7) (4) (16)
                                                      try rw [show (4) + (16) + 1 + (7) = 28 by lib_nat] at h
                                                      try rw [show (4) + (16) + 1 = 21 by lib_nat] at h
                                                      try rw [show (4) + (7) = 11 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (7)))))) := by
                                                      have h := A2.mk K O x hT (2) (4) (19)
                                                      try rw [show (4) + (19) + 1 + (2) = 26 by lib_nat] at h
                                                      try rw [show (4) + (19) + 1 = 24 by lib_nat] at h
                                                      try rw [show (4) + (2) = 6 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (31))) (K.neg (K.mul (Zs K x (25)) (Zs K x (11)))))) := by
                                                      have h := A2.mk K O x hT (6) (4) (19)
                                                      try rw [show (4) + (19) + 1 + (6) = 30 by lib_nat] at h
                                                      try rw [show (4) + (19) + 1 = 24 by lib_nat] at h
                                                      try rw [show (4) + (6) = 10 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (14)))))) := by
                                                      have h := A2.mk K O x hT (7) (6) (10)
                                                      try rw [show (6) + (10) + 1 + (7) = 24 by lib_nat] at h
                                                      try rw [show (6) + (10) + 1 = 17 by lib_nat] at h
                                                      try rw [show (6) + (7) = 13 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (7) (10) (6)
                                                      try rw [show (10) + (6) + 1 + (7) = 24 by lib_nat] at h
                                                      try rw [show (10) + (6) + 1 = 17 by lib_nat] at h
                                                      try rw [show (10) + (7) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (6) (11) (3)
                                                      try rw [show (11) + (3) + 1 + (6) = 21 by lib_nat] at h
                                                      try rw [show (11) + (3) + 1 = 15 by lib_nat] at h
                                                      try rw [show (11) + (6) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (30))) (Zs K x (32)))) (K.neg (K.mul (Zs K x (19)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10)))))) := by
                                                        have h := A2.mk K O x hT (5) (4) (13)
                                                        try rw [show (4) + (13) + 1 + (5) = 23 by lib_nat] at h
                                                        try rw [show (4) + (13) + 1 = 18 by lib_nat] at h
                                                        try rw [show (4) + (5) = 9 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                                        have h := A2.mk K O x hT (7) (4) (13)
                                                        try rw [show (4) + (13) + 1 + (7) = 25 by lib_nat] at h
                                                        try rw [show (4) + (13) + 1 = 18 by lib_nat] at h
                                                        try rw [show (4) + (7) = 11 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (12)))))) := by
                                                        have h := A2.mk K O x hT (7) (4) (17)
                                                        try rw [show (4) + (17) + 1 + (7) = 29 by lib_nat] at h
                                                        try rw [show (4) + (17) + 1 = 22 by lib_nat] at h
                                                        try rw [show (4) + (7) = 11 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (7)))))) := by
                                                        have h := A2.mk K O x hT (2) (4) (20)
                                                        try rw [show (4) + (20) + 1 + (2) = 27 by lib_nat] at h
                                                        try rw [show (4) + (20) + 1 = 25 by lib_nat] at h
                                                        try rw [show (4) + (2) = 6 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (32))) (K.neg (K.mul (Zs K x (26)) (Zs K x (11)))))) := by
                                                        have h := A2.mk K O x hT (6) (4) (20)
                                                        try rw [show (4) + (20) + 1 + (6) = 31 by lib_nat] at h
                                                        try rw [show (4) + (20) + 1 = 25 by lib_nat] at h
                                                        try rw [show (4) + (6) = 10 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (14)))))) := by
                                                        have h := A2.mk K O x hT (7) (6) (11)
                                                        try rw [show (6) + (11) + 1 + (7) = 25 by lib_nat] at h
                                                        try rw [show (6) + (11) + 1 = 18 by lib_nat] at h
                                                        try rw [show (6) + (7) = 13 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (18)))))) := by
                                                        have h := A2.mk K O x hT (7) (10) (7)
                                                        try rw [show (10) + (7) + 1 + (7) = 25 by lib_nat] at h
                                                        try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                                        try rw [show (10) + (7) = 17 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (19)))))) := by
                                                        have h := A2.mk K O x hT (7) (11) (3)
                                                        try rw [show (11) + (3) + 1 + (7) = 22 by lib_nat] at h
                                                        try rw [show (11) + (3) + 1 = 15 by lib_nat] at h
                                                        try rw [show (11) + (7) = 18 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                                    | succ w =>
                                                      rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 21)) (Zs K x (w + 23))) (Zs K x (w + 25))) (Zs K x (w + 27))) (Zs K x (w + 29))) (Zs K x (w + 31))) (Zs K x (w + 33)))) (K.neg (K.mul (Zs K x (w + 20)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18)))))))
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
                                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 25))) (K.neg (K.mul (Zs K x (10)) (Zs K x (w + 20)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (4) (4)
                                                        try rw [show (4) + (4) + 1 + (w + 15) = w + 24 by lib_nat] at h
                                                        try rw [show (4) + (4) + 1 = 9 by lib_nat] at h
                                                        try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (12)) (Zs K x (w + 20)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (4) (6)
                                                        try rw [show (4) + (6) + 1 + (w + 15) = w + 26 by lib_nat] at h
                                                        try rw [show (4) + (6) + 1 = 11 by lib_nat] at h
                                                        try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (14)) (Zs K x (w + 20)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (4) (8)
                                                        try rw [show (4) + (8) + 1 + (w + 15) = w + 28 by lib_nat] at h
                                                        try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                                        try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (16)) (Zs K x (w + 20)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (4) (10)
                                                        try rw [show (4) + (10) + 1 + (w + 15) = w + 30 by lib_nat] at h
                                                        try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                                        try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 33))) (K.neg (K.mul (Zs K x (18)) (Zs K x (w + 20)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (4) (12)
                                                        try rw [show (4) + (12) + 1 + (w + 15) = w + 32 by lib_nat] at h
                                                        try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                                        try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                        | succ i =>
                          cases i with
                          | zero =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20)))) (K.neg (K.mul (Zs K x (7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (10))) (K.neg (K.mul (Zs K x (8)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (2) (5) (1)
                                try rw [show (5) + (1) + 1 + (2) = 9 by lib_nat] at h
                                try rw [show (5) + (1) + 1 = 7 by lib_nat] at h
                                try rw [show (5) + (2) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (14))) (K.neg (K.mul (Zs K x (8)) (Zs K x (12)))))) := by
                                have h := A2.mk K O x hT (6) (5) (1)
                                try rw [show (5) + (1) + 1 + (6) = 13 by lib_nat] at h
                                try rw [show (5) + (1) + 1 = 7 by lib_nat] at h
                                try rw [show (5) + (6) = 11 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (7)))))) := by
                                have h := A2.mk K O x hT (1) (5) (8)
                                try rw [show (5) + (8) + 1 + (1) = 15 by lib_nat] at h
                                try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                try rw [show (5) + (1) = 6 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (2) (5) (11)
                                try rw [show (5) + (11) + 1 + (2) = 19 by lib_nat] at h
                                try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                try rw [show (5) + (2) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (8))))) := A1.Dn K O x hD (6) (1) (6) (7) (8) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t5 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (12))))) := A1.Dn K O x hD (6) (5) (6) (7) (8) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (18))))) := A1.Dn K O x hD (6) (11) (6) (7) (8) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21)))) (K.neg (K.mul (Zs K x (8)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (13))) (K.neg (K.mul (Zs K x (8)) (Zs K x (11)))))) := by
                                  have h := A2.mk K O x hT (5) (5) (1)
                                  try rw [show (5) + (1) + 1 + (5) = 12 by lib_nat] at h
                                  try rw [show (5) + (1) + 1 = 7 by lib_nat] at h
                                  try rw [show (5) + (5) = 10 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (15))) (K.neg (K.mul (Zs K x (8)) (Zs K x (13)))))) := by
                                  have h := A2.mk K O x hT (7) (5) (1)
                                  try rw [show (5) + (1) + 1 + (7) = 14 by lib_nat] at h
                                  try rw [show (5) + (1) + 1 = 7 by lib_nat] at h
                                  try rw [show (5) + (7) = 12 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (2) (5) (8)
                                  try rw [show (5) + (8) + 1 + (2) = 16 by lib_nat] at h
                                  try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                  try rw [show (5) + (2) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (2) (5) (10)
                                  try rw [show (5) + (10) + 1 + (2) = 18 by lib_nat] at h
                                  try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                  try rw [show (5) + (2) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (8)))))) := by
                                  have h := A2.mk K O x hT (2) (5) (12)
                                  try rw [show (5) + (12) + 1 + (2) = 20 by lib_nat] at h
                                  try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                  try rw [show (5) + (2) = 7 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22)))) (K.neg (K.mul (Zs K x (9)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                                    have h := A2.mk K O x hT (5) (5) (2)
                                    try rw [show (5) + (2) + 1 + (5) = 13 by lib_nat] at h
                                    try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                                    try rw [show (5) + (5) = 10 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (2)
                                    try rw [show (5) + (2) + 1 + (7) = 15 by lib_nat] at h
                                    try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (3) (5) (8)
                                    try rw [show (5) + (8) + 1 + (3) = 17 by lib_nat] at h
                                    try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                    try rw [show (5) + (3) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (3) (5) (10)
                                    try rw [show (5) + (10) + 1 + (3) = 19 by lib_nat] at h
                                    try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                    try rw [show (5) + (3) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (3) (5) (12)
                                    try rw [show (5) + (12) + 1 + (3) = 21 by lib_nat] at h
                                    try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                    try rw [show (5) + (3) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23)))) (K.neg (K.mul (Zs K x (10)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (5) (5) (3)
                                      try rw [show (5) + (3) + 1 + (5) = 14 by lib_nat] at h
                                      try rw [show (5) + (3) + 1 = 9 by lib_nat] at h
                                      try rw [show (5) + (5) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (13)))))) := by
                                      have h := A2.mk K O x hT (7) (5) (3)
                                      try rw [show (5) + (3) + 1 + (7) = 16 by lib_nat] at h
                                      try rw [show (5) + (3) + 1 = 9 by lib_nat] at h
                                      try rw [show (5) + (7) = 12 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (4) (5) (8)
                                      try rw [show (5) + (8) + 1 + (4) = 18 by lib_nat] at h
                                      try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                      try rw [show (5) + (4) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (4) (5) (10)
                                      try rw [show (5) + (10) + 1 + (4) = 20 by lib_nat] at h
                                      try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                      try rw [show (5) + (4) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (4) (5) (12)
                                      try rw [show (5) + (12) + 1 + (4) = 22 by lib_nat] at h
                                      try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                      try rw [show (5) + (4) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24)))) (K.neg (K.mul (Zs K x (11)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (5) (5) (4)
                                        try rw [show (5) + (4) + 1 + (5) = 15 by lib_nat] at h
                                        try rw [show (5) + (4) + 1 = 10 by lib_nat] at h
                                        try rw [show (5) + (5) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                                        have h := A2.mk K O x hT (7) (5) (4)
                                        try rw [show (5) + (4) + 1 + (7) = 17 by lib_nat] at h
                                        try rw [show (5) + (4) + 1 = 10 by lib_nat] at h
                                        try rw [show (5) + (7) = 12 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (5) (5) (8)
                                        try rw [show (5) + (8) + 1 + (5) = 19 by lib_nat] at h
                                        try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                        try rw [show (5) + (5) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (5) (5) (10)
                                        try rw [show (5) + (10) + 1 + (5) = 21 by lib_nat] at h
                                        try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                        try rw [show (5) + (5) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (5) (5) (12)
                                        try rw [show (5) + (12) + 1 + (5) = 23 by lib_nat] at h
                                        try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                        try rw [show (5) + (5) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25)))) (K.neg (K.mul (Zs K x (12)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (6) (5) (4)
                                          try rw [show (5) + (4) + 1 + (6) = 16 by lib_nat] at h
                                          try rw [show (5) + (4) + 1 = 10 by lib_nat] at h
                                          try rw [show (5) + (6) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (7) (5) (5)
                                          try rw [show (5) + (5) + 1 + (7) = 18 by lib_nat] at h
                                          try rw [show (5) + (5) + 1 = 11 by lib_nat] at h
                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (6) (5) (8)
                                          try rw [show (5) + (8) + 1 + (6) = 20 by lib_nat] at h
                                          try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                          try rw [show (5) + (6) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (6) (5) (10)
                                          try rw [show (5) + (10) + 1 + (6) = 22 by lib_nat] at h
                                          try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                          try rw [show (5) + (6) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (6) (5) (12)
                                          try rw [show (5) + (12) + 1 + (6) = 24 by lib_nat] at h
                                          try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                          try rw [show (5) + (6) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26)))) (K.neg (K.mul (Zs K x (13)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (7) (5) (4)
                                            try rw [show (5) + (4) + 1 + (7) = 17 by lib_nat] at h
                                            try rw [show (5) + (4) + 1 = 10 by lib_nat] at h
                                            try rw [show (5) + (7) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (7) (5) (6)
                                            try rw [show (5) + (6) + 1 + (7) = 19 by lib_nat] at h
                                            try rw [show (5) + (6) + 1 = 12 by lib_nat] at h
                                            try rw [show (5) + (7) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (7) (5) (8)
                                            try rw [show (5) + (8) + 1 + (7) = 21 by lib_nat] at h
                                            try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                            try rw [show (5) + (7) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (7) (5) (10)
                                            try rw [show (5) + (10) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                            try rw [show (5) + (7) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (7) (5) (12)
                                            try rw [show (5) + (12) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                            try rw [show (5) + (7) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27)))) (K.neg (K.mul (Zs K x (14)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                                              have h := A2.mk K O x hT (5) (5) (7)
                                              try rw [show (5) + (7) + 1 + (5) = 18 by lib_nat] at h
                                              try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                              try rw [show (5) + (5) = 10 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (13)))))) := by
                                              have h := A2.mk K O x hT (7) (5) (7)
                                              try rw [show (5) + (7) + 1 + (7) = 20 by lib_nat] at h
                                              try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                              try rw [show (5) + (7) = 12 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (13)))))) := by
                                              have h := A2.mk K O x hT (7) (5) (9)
                                              try rw [show (5) + (9) + 1 + (7) = 22 by lib_nat] at h
                                              try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                              try rw [show (5) + (7) = 12 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13)))))) := by
                                              have h := A2.mk K O x hT (7) (5) (11)
                                              try rw [show (5) + (11) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                              try rw [show (5) + (7) = 12 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                              have h := A2.mk K O x hT (7) (5) (13)
                                              try rw [show (5) + (13) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (5) + (13) + 1 = 19 by lib_nat] at h
                                              try rw [show (5) + (7) = 12 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17)))))) := by
                                              have h := A2.mk K O x hT (4) (12) (2)
                                              try rw [show (12) + (2) + 1 + (4) = 19 by lib_nat] at h
                                              try rw [show (12) + (2) + 1 = 15 by lib_nat] at h
                                              try rw [show (12) + (4) = 16 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t8 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (16))))) := A1.Dn K O x hD (13) (2) (13) (14) (15) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            have t9 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (18))))) := A1.Dn K O x hD (13) (4) (13) (14) (15) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (17))))) := A1.Dn K O x hD (14) (2) (14) (15) (16) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28)))) (K.neg (K.mul (Zs K x (15)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                                have h := A2.mk K O x hT (5) (5) (8)
                                                try rw [show (5) + (8) + 1 + (5) = 19 by lib_nat] at h
                                                try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                                try rw [show (5) + (5) = 10 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (13)))))) := by
                                                have h := A2.mk K O x hT (7) (5) (8)
                                                try rw [show (5) + (8) + 1 + (7) = 21 by lib_nat] at h
                                                try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                                try rw [show (5) + (7) = 12 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                                have h := A2.mk K O x hT (7) (5) (10)
                                                try rw [show (5) + (10) + 1 + (7) = 23 by lib_nat] at h
                                                try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                                try rw [show (5) + (7) = 12 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                                have h := A2.mk K O x hT (7) (5) (12)
                                                try rw [show (5) + (12) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                                try rw [show (5) + (7) = 12 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (13)))))) := by
                                                have h := A2.mk K O x hT (7) (5) (14)
                                                try rw [show (5) + (14) + 1 + (7) = 27 by lib_nat] at h
                                                try rw [show (5) + (14) + 1 = 20 by lib_nat] at h
                                                try rw [show (5) + (7) = 12 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (18)))))) := by
                                                have h := A2.mk K O x hT (5) (12) (0)
                                                try rw [show (12) + (0) + 1 + (5) = 18 by lib_nat] at h
                                                try rw [show (12) + (0) + 1 = 13 by lib_nat] at h
                                                try rw [show (12) + (5) = 17 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (2) (12) (1)
                                                try rw [show (12) + (1) + 1 + (2) = 16 by lib_nat] at h
                                                try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                                                try rw [show (12) + (2) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (18)))))) := by
                                                have h := A2.mk K O x hT (5) (12) (2)
                                                try rw [show (12) + (2) + 1 + (5) = 20 by lib_nat] at h
                                                try rw [show (12) + (2) + 1 = 15 by lib_nat] at h
                                                try rw [show (12) + (5) = 17 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))))) := A1.Dn K O x hD (14) (3) (14) (15) (16) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29)))) (K.neg (K.mul (Zs K x (16)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                                                  have h := A2.mk K O x hT (5) (5) (9)
                                                  try rw [show (5) + (9) + 1 + (5) = 20 by lib_nat] at h
                                                  try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                                  try rw [show (5) + (5) = 10 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (13)))))) := by
                                                  have h := A2.mk K O x hT (7) (5) (9)
                                                  try rw [show (5) + (9) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                                  try rw [show (5) + (7) = 12 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                                  have h := A2.mk K O x hT (7) (5) (13)
                                                  try rw [show (5) + (13) + 1 + (7) = 26 by lib_nat] at h
                                                  try rw [show (5) + (13) + 1 = 19 by lib_nat] at h
                                                  try rw [show (5) + (7) = 12 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (13)))))) := by
                                                  have h := A2.mk K O x hT (7) (5) (15)
                                                  try rw [show (5) + (15) + 1 + (7) = 28 by lib_nat] at h
                                                  try rw [show (5) + (15) + 1 = 21 by lib_nat] at h
                                                  try rw [show (5) + (7) = 12 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (8)))))) := by
                                                  have h := A2.mk K O x hT (2) (5) (16)
                                                  try rw [show (5) + (16) + 1 + (2) = 24 by lib_nat] at h
                                                  try rw [show (5) + (16) + 1 = 22 by lib_nat] at h
                                                  try rw [show (5) + (2) = 7 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15)))))) := by
                                                  have h := A2.mk K O x hT (7) (7) (7)
                                                  try rw [show (7) + (7) + 1 + (7) = 22 by lib_nat] at h
                                                  try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                                  try rw [show (7) + (7) = 14 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (18)))))) := by
                                                  have h := A2.mk K O x hT (5) (12) (1)
                                                  try rw [show (12) + (1) + 1 + (5) = 19 by lib_nat] at h
                                                  try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                                                  try rw [show (12) + (5) = 17 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (18)))))) := by
                                                  have h := A2.mk K O x hT (5) (12) (3)
                                                  try rw [show (12) + (3) + 1 + (5) = 21 by lib_nat] at h
                                                  try rw [show (12) + (3) + 1 = 16 by lib_nat] at h
                                                  try rw [show (12) + (5) = 17 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (18))))) := A1.Dn K O x hD (15) (2) (15) (16) (17) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (30)))) (K.neg (K.mul (Zs K x (17)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                                    have h := A2.mk K O x hT (5) (5) (10)
                                                    try rw [show (5) + (10) + 1 + (5) = 21 by lib_nat] at h
                                                    try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                                    try rw [show (5) + (5) = 10 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                                    have h := A2.mk K O x hT (7) (5) (10)
                                                    try rw [show (5) + (10) + 1 + (7) = 23 by lib_nat] at h
                                                    try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (13)))))) := by
                                                    have h := A2.mk K O x hT (7) (5) (14)
                                                    try rw [show (5) + (14) + 1 + (7) = 27 by lib_nat] at h
                                                    try rw [show (5) + (14) + 1 = 20 by lib_nat] at h
                                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (13)))))) := by
                                                    have h := A2.mk K O x hT (7) (5) (16)
                                                    try rw [show (5) + (16) + 1 + (7) = 29 by lib_nat] at h
                                                    try rw [show (5) + (16) + 1 = 22 by lib_nat] at h
                                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (8)))))) := by
                                                    have h := A2.mk K O x hT (2) (5) (17)
                                                    try rw [show (5) + (17) + 1 + (2) = 25 by lib_nat] at h
                                                    try rw [show (5) + (17) + 1 = 23 by lib_nat] at h
                                                    try rw [show (5) + (2) = 7 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (15)))))) := by
                                                    have h := A2.mk K O x hT (7) (7) (8)
                                                    try rw [show (7) + (8) + 1 + (7) = 23 by lib_nat] at h
                                                    try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                                                    try rw [show (7) + (7) = 14 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (5) (12) (2)
                                                    try rw [show (12) + (2) + 1 + (5) = 20 by lib_nat] at h
                                                    try rw [show (12) + (2) + 1 = 15 by lib_nat] at h
                                                    try rw [show (12) + (5) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (5) (12) (4)
                                                    try rw [show (12) + (4) + 1 + (5) = 22 by lib_nat] at h
                                                    try rw [show (12) + (4) + 1 = 17 by lib_nat] at h
                                                    try rw [show (12) + (5) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t10 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (18))))) := A1.Dn K O x hD (16) (1) (16) (17) (18) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29))) (Zs K x (31)))) (K.neg (K.mul (Zs K x (18)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                                      have h := A2.mk K O x hT (5) (5) (11)
                                                      try rw [show (5) + (11) + 1 + (5) = 22 by lib_nat] at h
                                                      try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                                      try rw [show (5) + (5) = 10 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13)))))) := by
                                                      have h := A2.mk K O x hT (7) (5) (11)
                                                      try rw [show (5) + (11) + 1 + (7) = 24 by lib_nat] at h
                                                      try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                                      try rw [show (5) + (7) = 12 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (13)))))) := by
                                                      have h := A2.mk K O x hT (7) (5) (15)
                                                      try rw [show (5) + (15) + 1 + (7) = 28 by lib_nat] at h
                                                      try rw [show (5) + (15) + 1 = 21 by lib_nat] at h
                                                      try rw [show (5) + (7) = 12 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (8)))))) := by
                                                      have h := A2.mk K O x hT (2) (5) (18)
                                                      try rw [show (5) + (18) + 1 + (2) = 26 by lib_nat] at h
                                                      try rw [show (5) + (18) + 1 = 24 by lib_nat] at h
                                                      try rw [show (5) + (2) = 7 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (31))) (K.neg (K.mul (Zs K x (26)) (Zs K x (11)))))) := by
                                                      have h := A2.mk K O x hT (5) (5) (19)
                                                      try rw [show (5) + (19) + 1 + (5) = 30 by lib_nat] at h
                                                      try rw [show (5) + (19) + 1 = 25 by lib_nat] at h
                                                      try rw [show (5) + (5) = 10 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (15)))))) := by
                                                      have h := A2.mk K O x hT (7) (7) (9)
                                                      try rw [show (7) + (9) + 1 + (7) = 24 by lib_nat] at h
                                                      try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                                      try rw [show (7) + (7) = 14 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (7) (10) (7)
                                                      try rw [show (10) + (7) + 1 + (7) = 25 by lib_nat] at h
                                                      try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                                      try rw [show (10) + (7) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (5) (12) (3)
                                                      try rw [show (12) + (3) + 1 + (5) = 21 by lib_nat] at h
                                                      try rw [show (12) + (3) + 1 = 16 by lib_nat] at h
                                                      try rw [show (12) + (5) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (30))) (Zs K x (32)))) (K.neg (K.mul (Zs K x (19)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                                        have h := A2.mk K O x hT (5) (5) (12)
                                                        try rw [show (5) + (12) + 1 + (5) = 23 by lib_nat] at h
                                                        try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                                        try rw [show (5) + (5) = 10 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                                        have h := A2.mk K O x hT (7) (5) (12)
                                                        try rw [show (5) + (12) + 1 + (7) = 25 by lib_nat] at h
                                                        try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                                        try rw [show (5) + (7) = 12 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (13)))))) := by
                                                        have h := A2.mk K O x hT (7) (5) (16)
                                                        try rw [show (5) + (16) + 1 + (7) = 29 by lib_nat] at h
                                                        try rw [show (5) + (16) + 1 = 22 by lib_nat] at h
                                                        try rw [show (5) + (7) = 12 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (8)))))) := by
                                                        have h := A2.mk K O x hT (2) (5) (19)
                                                        try rw [show (5) + (19) + 1 + (2) = 27 by lib_nat] at h
                                                        try rw [show (5) + (19) + 1 = 25 by lib_nat] at h
                                                        try rw [show (5) + (2) = 7 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (32))) (K.neg (K.mul (Zs K x (26)) (Zs K x (12)))))) := by
                                                        have h := A2.mk K O x hT (6) (5) (19)
                                                        try rw [show (5) + (19) + 1 + (6) = 31 by lib_nat] at h
                                                        try rw [show (5) + (19) + 1 = 25 by lib_nat] at h
                                                        try rw [show (5) + (6) = 11 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (15)))))) := by
                                                        have h := A2.mk K O x hT (7) (7) (10)
                                                        try rw [show (7) + (10) + 1 + (7) = 25 by lib_nat] at h
                                                        try rw [show (7) + (10) + 1 = 18 by lib_nat] at h
                                                        try rw [show (7) + (7) = 14 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (19)))))) := by
                                                        have h := A2.mk K O x hT (7) (11) (6)
                                                        try rw [show (11) + (6) + 1 + (7) = 25 by lib_nat] at h
                                                        try rw [show (11) + (6) + 1 = 18 by lib_nat] at h
                                                        try rw [show (11) + (7) = 18 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (19)))))) := by
                                                        have h := A2.mk K O x hT (6) (12) (3)
                                                        try rw [show (12) + (3) + 1 + (6) = 22 by lib_nat] at h
                                                        try rw [show (12) + (3) + 1 = 16 by lib_nat] at h
                                                        try rw [show (12) + (6) = 18 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29))) (Zs K x (31))) (Zs K x (33)))) (K.neg (K.mul (Zs K x (20)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (20)) (Zs K x (11)))))) := by
                                                          have h := A2.mk K O x hT (5) (5) (13)
                                                          try rw [show (5) + (13) + 1 + (5) = 24 by lib_nat] at h
                                                          try rw [show (5) + (13) + 1 = 19 by lib_nat] at h
                                                          try rw [show (5) + (5) = 10 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                                          have h := A2.mk K O x hT (7) (5) (13)
                                                          try rw [show (5) + (13) + 1 + (7) = 26 by lib_nat] at h
                                                          try rw [show (5) + (13) + 1 = 19 by lib_nat] at h
                                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (31))) (K.neg (K.mul (Zs K x (24)) (Zs K x (13)))))) := by
                                                          have h := A2.mk K O x hT (7) (5) (17)
                                                          try rw [show (5) + (17) + 1 + (7) = 30 by lib_nat] at h
                                                          try rw [show (5) + (17) + 1 = 23 by lib_nat] at h
                                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (29))) (K.neg (K.mul (Zs K x (27)) (Zs K x (8)))))) := by
                                                          have h := A2.mk K O x hT (2) (5) (20)
                                                          try rw [show (5) + (20) + 1 + (2) = 28 by lib_nat] at h
                                                          try rw [show (5) + (20) + 1 = 26 by lib_nat] at h
                                                          try rw [show (5) + (2) = 7 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (33))) (K.neg (K.mul (Zs K x (27)) (Zs K x (12)))))) := by
                                                          have h := A2.mk K O x hT (6) (5) (20)
                                                          try rw [show (5) + (20) + 1 + (6) = 32 by lib_nat] at h
                                                          try rw [show (5) + (20) + 1 = 26 by lib_nat] at h
                                                          try rw [show (5) + (6) = 11 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t7 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (15)))))) := by
                                                          have h := A2.mk K O x hT (7) (7) (11)
                                                          try rw [show (7) + (11) + 1 + (7) = 26 by lib_nat] at h
                                                          try rw [show (7) + (11) + 1 = 19 by lib_nat] at h
                                                          try rw [show (7) + (7) = 14 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t8 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (19)))))) := by
                                                          have h := A2.mk K O x hT (7) (11) (7)
                                                          try rw [show (11) + (7) + 1 + (7) = 26 by lib_nat] at h
                                                          try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                                          try rw [show (11) + (7) = 18 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t9 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (20)))))) := by
                                                          have h := A2.mk K O x hT (7) (12) (3)
                                                          try rw [show (12) + (3) + 1 + (7) = 23 by lib_nat] at h
                                                          try rw [show (12) + (3) + 1 = 16 by lib_nat] at h
                                                          try rw [show (12) + (7) = 19 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                                      | succ w =>
                                                        rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (w + 22)) (Zs K x (w + 24))) (Zs K x (w + 26))) (Zs K x (w + 28))) (Zs K x (w + 30))) (Zs K x (w + 32))) (Zs K x (w + 34)))) (K.neg (K.mul (Zs K x (w + 21)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19)))))))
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
                                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (11)) (Zs K x (w + 21)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (5) (4)
                                                          try rw [show (5) + (4) + 1 + (w + 15) = w + 25 by lib_nat] at h
                                                          try rw [show (5) + (4) + 1 = 10 by lib_nat] at h
                                                          try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (13)) (Zs K x (w + 21)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (5) (6)
                                                          try rw [show (5) + (6) + 1 + (w + 15) = w + 27 by lib_nat] at h
                                                          try rw [show (5) + (6) + 1 = 12 by lib_nat] at h
                                                          try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (15)) (Zs K x (w + 21)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (5) (8)
                                                          try rw [show (5) + (8) + 1 + (w + 15) = w + 29 by lib_nat] at h
                                                          try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                                          try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (17)) (Zs K x (w + 21)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (5) (10)
                                                          try rw [show (5) + (10) + 1 + (w + 15) = w + 31 by lib_nat] at h
                                                          try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                                          try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 34))) (K.neg (K.mul (Zs K x (19)) (Zs K x (w + 21)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (5) (12)
                                                          try rw [show (5) + (12) + 1 + (w + 15) = w + 33 by lib_nat] at h
                                                          try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                                          try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                          | succ a =>
                            cases w with
                            | zero =>
                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0 + 1 = a + 14 by lib_nat]
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 9)) (Zs K x (a + 11))) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 21)))) (K.neg (K.mul (Zs K x (a + 8)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 11))) (K.neg (K.mul (Zs K x (a + 9)) (Zs K x (a + 9)))))) := by
                                have h := A2.mk K O x hT (2) (a + 6) (1)
                                try rw [show (a + 6) + (1) + 1 + (2) = a + 10 by lib_nat] at h
                                try rw [show (a + 6) + (1) + 1 = a + 8 by lib_nat] at h
                                try rw [show (a + 6) + (2) = a + 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 15))) (K.neg (K.mul (Zs K x (a + 9)) (Zs K x (a + 13)))))) := by
                                have h := A2.mk K O x hT (6) (a + 6) (1)
                                try rw [show (a + 6) + (1) + 1 + (6) = a + 14 by lib_nat] at h
                                try rw [show (a + 6) + (1) + 1 = a + 8 by lib_nat] at h
                                try rw [show (a + 6) + (6) = a + 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 19))) (K.neg (K.mul (Zs K x (a + 17)) (Zs K x (a + 9)))))) := by
                                have h := A2.mk K O x hT (2) (a + 6) (9)
                                try rw [show (a + 6) + (9) + 1 + (2) = a + 18 by lib_nat] at h
                                try rw [show (a + 6) + (9) + 1 = a + 16 by lib_nat] at h
                                try rw [show (a + 6) + (2) = a + 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 8)))))) := by
                                have h := A2.mk K O x hT (1) (a + 6) (12)
                                try rw [show (a + 6) + (12) + 1 + (1) = a + 20 by lib_nat] at h
                                try rw [show (a + 6) + (12) + 1 = a + 19 by lib_nat] at h
                                try rw [show (a + 6) + (1) = a + 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 8))) (K.neg (K.mul (K.add (Zs K x (a + 7)) (Zs K x (a + 9))) (Zs K x (a + 9))))) := A1.Dn K O x hD (a + 7) (1) (a + 7) (a + 8) (a + 9) (a + 8) (a + 9) (a + 10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t5 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 8))) (K.neg (K.mul (K.add (Zs K x (a + 7)) (Zs K x (a + 9))) (Zs K x (a + 13))))) := A1.Dn K O x hD (a + 7) (5) (a + 7) (a + 8) (a + 9) (a + 12) (a + 13) (a + 14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 8))) (K.neg (K.mul (K.add (Zs K x (a + 7)) (Zs K x (a + 9))) (Zs K x (a + 17))))) := A1.Dn K O x hD (a + 7) (9) (a + 7) (a + 8) (a + 9) (a + 16) (a + 17) (a + 18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 10)) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20))) (Zs K x (a + 22)))) (K.neg (K.mul (Zs K x (a + 9)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 10))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 9)))))) := by
                                  have h := A2.mk K O x hT (2) (a + 6) (0)
                                  try rw [show (a + 6) + (0) + 1 + (2) = a + 9 by lib_nat] at h
                                  try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                  try rw [show (a + 6) + (2) = a + 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 12))) (K.neg (K.mul (Zs K x (a + 9)) (Zs K x (a + 10)))))) := by
                                  have h := A2.mk K O x hT (3) (a + 6) (1)
                                  try rw [show (a + 6) + (1) + 1 + (3) = a + 11 by lib_nat] at h
                                  try rw [show (a + 6) + (1) + 1 = a + 8 by lib_nat] at h
                                  try rw [show (a + 6) + (3) = a + 9 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 14))) (K.neg (K.mul (Zs K x (a + 9)) (Zs K x (a + 12)))))) := by
                                  have h := A2.mk K O x hT (5) (a + 6) (1)
                                  try rw [show (a + 6) + (1) + 1 + (5) = a + 13 by lib_nat] at h
                                  try rw [show (a + 6) + (1) + 1 = a + 8 by lib_nat] at h
                                  try rw [show (a + 6) + (5) = a + 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 16))) (K.neg (K.mul (Zs K x (a + 9)) (Zs K x (a + 14)))))) := by
                                  have h := A2.mk K O x hT (7) (a + 6) (1)
                                  try rw [show (a + 6) + (1) + 1 + (7) = a + 15 by lib_nat] at h
                                  try rw [show (a + 6) + (1) + 1 = a + 8 by lib_nat] at h
                                  try rw [show (a + 6) + (7) = a + 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 18))) (K.neg (K.mul (Zs K x (a + 9)) (Zs K x (a + 16)))))) := by
                                  have h := A2.mk K O x hT (9) (a + 6) (1)
                                  try rw [show (a + 6) + (1) + 1 + (9) = a + 17 by lib_nat] at h
                                  try rw [show (a + 6) + (1) + 1 = a + 8 by lib_nat] at h
                                  try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 20))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 9)))))) := by
                                  have h := A2.mk K O x hT (2) (a + 6) (10)
                                  try rw [show (a + 6) + (10) + 1 + (2) = a + 19 by lib_nat] at h
                                  try rw [show (a + 6) + (10) + 1 = a + 17 by lib_nat] at h
                                  try rw [show (a + 6) + (2) = a + 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 9)))))) := by
                                  have h := A2.mk K O x hT (2) (a + 6) (12)
                                  try rw [show (a + 6) + (12) + 1 + (2) = a + 21 by lib_nat] at h
                                  try rw [show (a + 6) + (12) + 1 = a + 19 by lib_nat] at h
                                  try rw [show (a + 6) + (2) = a + 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 21))) (Zs K x (a + 23)))) (K.neg (K.mul (Zs K x (a + 10)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 11))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 10)))))) := by
                                    have h := A2.mk K O x hT (3) (a + 6) (0)
                                    try rw [show (a + 6) + (0) + 1 + (3) = a + 10 by lib_nat] at h
                                    try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                    try rw [show (a + 6) + (3) = a + 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 13))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 10)))))) := by
                                    have h := A2.mk K O x hT (3) (a + 6) (2)
                                    try rw [show (a + 6) + (2) + 1 + (3) = a + 12 by lib_nat] at h
                                    try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                    try rw [show (a + 6) + (3) = a + 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 15))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 12)))))) := by
                                    have h := A2.mk K O x hT (5) (a + 6) (2)
                                    try rw [show (a + 6) + (2) + 1 + (5) = a + 14 by lib_nat] at h
                                    try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                    try rw [show (a + 6) + (5) = a + 11 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 17))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 14)))))) := by
                                    have h := A2.mk K O x hT (7) (a + 6) (2)
                                    try rw [show (a + 6) + (2) + 1 + (7) = a + 16 by lib_nat] at h
                                    try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                    try rw [show (a + 6) + (7) = a + 13 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 19))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 16)))))) := by
                                    have h := A2.mk K O x hT (9) (a + 6) (2)
                                    try rw [show (a + 6) + (2) + 1 + (9) = a + 18 by lib_nat] at h
                                    try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                    try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 18)))))) := by
                                    have h := A2.mk K O x hT (11) (a + 6) (2)
                                    try rw [show (a + 6) + (2) + 1 + (11) = a + 20 by lib_nat] at h
                                    try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                    try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 10)))))) := by
                                    have h := A2.mk K O x hT (3) (a + 6) (12)
                                    try rw [show (a + 6) + (12) + 1 + (3) = a + 22 by lib_nat] at h
                                    try rw [show (a + 6) + (12) + 1 = a + 19 by lib_nat] at h
                                    try rw [show (a + 6) + (3) = a + 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1) + 1 = a + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20))) (Zs K x (a + 22))) (Zs K x (a + 24)))) (K.neg (K.mul (Zs K x (a + 11)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 12))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 11)))))) := by
                                      have h := A2.mk K O x hT (4) (a + 6) (0)
                                      try rw [show (a + 6) + (0) + 1 + (4) = a + 11 by lib_nat] at h
                                      try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                      try rw [show (a + 6) + (4) = a + 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 14))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 11)))))) := by
                                      have h := A2.mk K O x hT (4) (a + 6) (2)
                                      try rw [show (a + 6) + (2) + 1 + (4) = a + 13 by lib_nat] at h
                                      try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                      try rw [show (a + 6) + (4) = a + 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 16))) (K.neg (K.mul (Zs K x (a + 11)) (Zs K x (a + 12)))))) := by
                                      have h := A2.mk K O x hT (5) (a + 6) (3)
                                      try rw [show (a + 6) + (3) + 1 + (5) = a + 15 by lib_nat] at h
                                      try rw [show (a + 6) + (3) + 1 = a + 10 by lib_nat] at h
                                      try rw [show (a + 6) + (5) = a + 11 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 18))) (K.neg (K.mul (Zs K x (a + 11)) (Zs K x (a + 14)))))) := by
                                      have h := A2.mk K O x hT (7) (a + 6) (3)
                                      try rw [show (a + 6) + (3) + 1 + (7) = a + 17 by lib_nat] at h
                                      try rw [show (a + 6) + (3) + 1 = a + 10 by lib_nat] at h
                                      try rw [show (a + 6) + (7) = a + 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 20))) (K.neg (K.mul (Zs K x (a + 11)) (Zs K x (a + 16)))))) := by
                                      have h := A2.mk K O x hT (9) (a + 6) (3)
                                      try rw [show (a + 6) + (3) + 1 + (9) = a + 19 by lib_nat] at h
                                      try rw [show (a + 6) + (3) + 1 = a + 10 by lib_nat] at h
                                      try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 11)) (Zs K x (a + 18)))))) := by
                                      have h := A2.mk K O x hT (11) (a + 6) (3)
                                      try rw [show (a + 6) + (3) + 1 + (11) = a + 21 by lib_nat] at h
                                      try rw [show (a + 6) + (3) + 1 = a + 10 by lib_nat] at h
                                      try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 11)))))) := by
                                      have h := A2.mk K O x hT (4) (a + 6) (12)
                                      try rw [show (a + 6) + (12) + 1 + (4) = a + 23 by lib_nat] at h
                                      try rw [show (a + 6) + (12) + 1 = a + 19 by lib_nat] at h
                                      try rw [show (a + 6) + (4) = a + 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1) + 1 = a + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 13)) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 21))) (Zs K x (a + 23))) (Zs K x (a + 25)))) (K.neg (K.mul (Zs K x (a + 12)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 13))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 12)))))) := by
                                        have h := A2.mk K O x hT (5) (a + 6) (0)
                                        try rw [show (a + 6) + (0) + 1 + (5) = a + 12 by lib_nat] at h
                                        try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                        try rw [show (a + 6) + (5) = a + 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 15))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 12)))))) := by
                                        have h := A2.mk K O x hT (5) (a + 6) (2)
                                        try rw [show (a + 6) + (2) + 1 + (5) = a + 14 by lib_nat] at h
                                        try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                        try rw [show (a + 6) + (5) = a + 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 17))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 12)))))) := by
                                        have h := A2.mk K O x hT (5) (a + 6) (4)
                                        try rw [show (a + 6) + (4) + 1 + (5) = a + 16 by lib_nat] at h
                                        try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                        try rw [show (a + 6) + (5) = a + 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 19))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 14)))))) := by
                                        have h := A2.mk K O x hT (7) (a + 6) (4)
                                        try rw [show (a + 6) + (4) + 1 + (7) = a + 18 by lib_nat] at h
                                        try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                        try rw [show (a + 6) + (7) = a + 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 16)))))) := by
                                        have h := A2.mk K O x hT (9) (a + 6) (4)
                                        try rw [show (a + 6) + (4) + 1 + (9) = a + 20 by lib_nat] at h
                                        try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                        try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 18)))))) := by
                                        have h := A2.mk K O x hT (11) (a + 6) (4)
                                        try rw [show (a + 6) + (4) + 1 + (11) = a + 22 by lib_nat] at h
                                        try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                        try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 20)))))) := by
                                        have h := A2.mk K O x hT (13) (a + 6) (4)
                                        try rw [show (a + 6) + (4) + 1 + (13) = a + 24 by lib_nat] at h
                                        try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                        try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1) + 1 = a + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 14)) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20))) (Zs K x (a + 22))) (Zs K x (a + 24))) (Zs K x (a + 26)))) (K.neg (K.mul (Zs K x (a + 13)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 14))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 13)))))) := by
                                          have h := A2.mk K O x hT (6) (a + 6) (0)
                                          try rw [show (a + 6) + (0) + 1 + (6) = a + 13 by lib_nat] at h
                                          try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                          try rw [show (a + 6) + (6) = a + 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 16))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 13)))))) := by
                                          have h := A2.mk K O x hT (6) (a + 6) (2)
                                          try rw [show (a + 6) + (2) + 1 + (6) = a + 15 by lib_nat] at h
                                          try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                          try rw [show (a + 6) + (6) = a + 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 18))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 13)))))) := by
                                          have h := A2.mk K O x hT (6) (a + 6) (4)
                                          try rw [show (a + 6) + (4) + 1 + (6) = a + 17 by lib_nat] at h
                                          try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                          try rw [show (a + 6) + (6) = a + 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 20))) (K.neg (K.mul (Zs K x (a + 13)) (Zs K x (a + 14)))))) := by
                                          have h := A2.mk K O x hT (7) (a + 6) (5)
                                          try rw [show (a + 6) + (5) + 1 + (7) = a + 19 by lib_nat] at h
                                          try rw [show (a + 6) + (5) + 1 = a + 12 by lib_nat] at h
                                          try rw [show (a + 6) + (7) = a + 13 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 13)) (Zs K x (a + 16)))))) := by
                                          have h := A2.mk K O x hT (9) (a + 6) (5)
                                          try rw [show (a + 6) + (5) + 1 + (9) = a + 21 by lib_nat] at h
                                          try rw [show (a + 6) + (5) + 1 = a + 12 by lib_nat] at h
                                          try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 13)) (Zs K x (a + 18)))))) := by
                                          have h := A2.mk K O x hT (11) (a + 6) (5)
                                          try rw [show (a + 6) + (5) + 1 + (11) = a + 23 by lib_nat] at h
                                          try rw [show (a + 6) + (5) + 1 = a + 12 by lib_nat] at h
                                          try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 13)) (Zs K x (a + 20)))))) := by
                                          have h := A2.mk K O x hT (13) (a + 6) (5)
                                          try rw [show (a + 6) + (5) + 1 + (13) = a + 25 by lib_nat] at h
                                          try rw [show (a + 6) + (5) + 1 = a + 12 by lib_nat] at h
                                          try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 15)) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 21))) (Zs K x (a + 23))) (Zs K x (a + 25))) (Zs K x (a + 27)))) (K.neg (K.mul (Zs K x (a + 14)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 15))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 14)))))) := by
                                            have h := A2.mk K O x hT (7) (a + 6) (0)
                                            try rw [show (a + 6) + (0) + 1 + (7) = a + 14 by lib_nat] at h
                                            try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                            try rw [show (a + 6) + (7) = a + 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 17))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 14)))))) := by
                                            have h := A2.mk K O x hT (7) (a + 6) (2)
                                            try rw [show (a + 6) + (2) + 1 + (7) = a + 16 by lib_nat] at h
                                            try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                            try rw [show (a + 6) + (7) = a + 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 19))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 14)))))) := by
                                            have h := A2.mk K O x hT (7) (a + 6) (4)
                                            try rw [show (a + 6) + (4) + 1 + (7) = a + 18 by lib_nat] at h
                                            try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                            try rw [show (a + 6) + (7) = a + 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 14)))))) := by
                                            have h := A2.mk K O x hT (7) (a + 6) (6)
                                            try rw [show (a + 6) + (6) + 1 + (7) = a + 20 by lib_nat] at h
                                            try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                            try rw [show (a + 6) + (7) = a + 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 16)))))) := by
                                            have h := A2.mk K O x hT (9) (a + 6) (6)
                                            try rw [show (a + 6) + (6) + 1 + (9) = a + 22 by lib_nat] at h
                                            try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                            try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 18)))))) := by
                                            have h := A2.mk K O x hT (11) (a + 6) (6)
                                            try rw [show (a + 6) + (6) + 1 + (11) = a + 24 by lib_nat] at h
                                            try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                            try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 20)))))) := by
                                            have h := A2.mk K O x hT (13) (a + 6) (6)
                                            try rw [show (a + 6) + (6) + 1 + (13) = a + 26 by lib_nat] at h
                                            try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                            try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 20))) (Zs K x (a + 22))) (Zs K x (a + 24))) (Zs K x (a + 26))) (Zs K x (a + 28)))) (K.neg (K.mul (Zs K x (a + 15)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 16))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 15)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 6) (0)
                                              try rw [show (a + 6) + (0) + 1 + (8) = a + 15 by lib_nat] at h
                                              try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                              try rw [show (a + 6) + (8) = a + 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 18))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 15)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 6) (2)
                                              try rw [show (a + 6) + (2) + 1 + (8) = a + 17 by lib_nat] at h
                                              try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                              try rw [show (a + 6) + (8) = a + 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 20))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 15)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 6) (4)
                                              try rw [show (a + 6) + (4) + 1 + (8) = a + 19 by lib_nat] at h
                                              try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                              try rw [show (a + 6) + (8) = a + 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 15)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 6) (6)
                                              try rw [show (a + 6) + (6) + 1 + (8) = a + 21 by lib_nat] at h
                                              try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                              try rw [show (a + 6) + (8) = a + 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 15)) (Zs K x (a + 16)))))) := by
                                              have h := A2.mk K O x hT (9) (a + 6) (7)
                                              try rw [show (a + 6) + (7) + 1 + (9) = a + 23 by lib_nat] at h
                                              try rw [show (a + 6) + (7) + 1 = a + 14 by lib_nat] at h
                                              try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 15)) (Zs K x (a + 18)))))) := by
                                              have h := A2.mk K O x hT (11) (a + 6) (7)
                                              try rw [show (a + 6) + (7) + 1 + (11) = a + 25 by lib_nat] at h
                                              try rw [show (a + 6) + (7) + 1 = a + 14 by lib_nat] at h
                                              try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 15)) (Zs K x (a + 20)))))) := by
                                              have h := A2.mk K O x hT (13) (a + 6) (7)
                                              try rw [show (a + 6) + (7) + 1 + (13) = a + 27 by lib_nat] at h
                                              try rw [show (a + 6) + (7) + 1 = a + 14 by lib_nat] at h
                                              try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 17)) (Zs K x (a + 19))) (Zs K x (a + 21))) (Zs K x (a + 23))) (Zs K x (a + 25))) (Zs K x (a + 27))) (Zs K x (a + 29)))) (K.neg (K.mul (Zs K x (a + 16)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 17))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 16)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 6) (0)
                                                try rw [show (a + 6) + (0) + 1 + (9) = a + 16 by lib_nat] at h
                                                try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                                try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 19))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 16)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 6) (2)
                                                try rw [show (a + 6) + (2) + 1 + (9) = a + 18 by lib_nat] at h
                                                try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                                try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 16)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 6) (4)
                                                try rw [show (a + 6) + (4) + 1 + (9) = a + 20 by lib_nat] at h
                                                try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                                try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 16)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 6) (6)
                                                try rw [show (a + 6) + (6) + 1 + (9) = a + 22 by lib_nat] at h
                                                try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                                try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 16)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 6) (8)
                                                try rw [show (a + 6) + (8) + 1 + (9) = a + 24 by lib_nat] at h
                                                try rw [show (a + 6) + (8) + 1 = a + 15 by lib_nat] at h
                                                try rw [show (a + 6) + (9) = a + 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 18)))))) := by
                                                have h := A2.mk K O x hT (11) (a + 6) (8)
                                                try rw [show (a + 6) + (8) + 1 + (11) = a + 26 by lib_nat] at h
                                                try rw [show (a + 6) + (8) + 1 = a + 15 by lib_nat] at h
                                                try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 20)))))) := by
                                                have h := A2.mk K O x hT (13) (a + 6) (8)
                                                try rw [show (a + 6) + (8) + 1 + (13) = a + 28 by lib_nat] at h
                                                try rw [show (a + 6) + (8) + 1 = a + 15 by lib_nat] at h
                                                try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 18)) (Zs K x (a + 20))) (Zs K x (a + 22))) (Zs K x (a + 24))) (Zs K x (a + 26))) (Zs K x (a + 28))) (Zs K x (a + 30)))) (K.neg (K.mul (Zs K x (a + 17)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 18))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 17)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 6) (0)
                                                  try rw [show (a + 6) + (0) + 1 + (10) = a + 17 by lib_nat] at h
                                                  try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                                  try rw [show (a + 6) + (10) = a + 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 20))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 17)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 6) (2)
                                                  try rw [show (a + 6) + (2) + 1 + (10) = a + 19 by lib_nat] at h
                                                  try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                                  try rw [show (a + 6) + (10) = a + 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 17)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 6) (4)
                                                  try rw [show (a + 6) + (4) + 1 + (10) = a + 21 by lib_nat] at h
                                                  try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                                  try rw [show (a + 6) + (10) = a + 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 17)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 6) (6)
                                                  try rw [show (a + 6) + (6) + 1 + (10) = a + 23 by lib_nat] at h
                                                  try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                                  try rw [show (a + 6) + (10) = a + 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 17)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 6) (8)
                                                  try rw [show (a + 6) + (8) + 1 + (10) = a + 25 by lib_nat] at h
                                                  try rw [show (a + 6) + (8) + 1 = a + 15 by lib_nat] at h
                                                  try rw [show (a + 6) + (10) = a + 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 17)) (Zs K x (a + 18)))))) := by
                                                  have h := A2.mk K O x hT (11) (a + 6) (9)
                                                  try rw [show (a + 6) + (9) + 1 + (11) = a + 27 by lib_nat] at h
                                                  try rw [show (a + 6) + (9) + 1 = a + 16 by lib_nat] at h
                                                  try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 17)) (Zs K x (a + 20)))))) := by
                                                  have h := A2.mk K O x hT (13) (a + 6) (9)
                                                  try rw [show (a + 6) + (9) + 1 + (13) = a + 29 by lib_nat] at h
                                                  try rw [show (a + 6) + (9) + 1 = a + 16 by lib_nat] at h
                                                  try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 19)) (Zs K x (a + 21))) (Zs K x (a + 23))) (Zs K x (a + 25))) (Zs K x (a + 27))) (Zs K x (a + 29))) (Zs K x (a + 31)))) (K.neg (K.mul (Zs K x (a + 18)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 19))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 18)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 6) (0)
                                                    try rw [show (a + 6) + (0) + 1 + (11) = a + 18 by lib_nat] at h
                                                    try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                                    try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 18)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 6) (2)
                                                    try rw [show (a + 6) + (2) + 1 + (11) = a + 20 by lib_nat] at h
                                                    try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                                    try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 18)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 6) (4)
                                                    try rw [show (a + 6) + (4) + 1 + (11) = a + 22 by lib_nat] at h
                                                    try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                                    try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 18)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 6) (6)
                                                    try rw [show (a + 6) + (6) + 1 + (11) = a + 24 by lib_nat] at h
                                                    try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                                    try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 18)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 6) (8)
                                                    try rw [show (a + 6) + (8) + 1 + (11) = a + 26 by lib_nat] at h
                                                    try rw [show (a + 6) + (8) + 1 = a + 15 by lib_nat] at h
                                                    try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 18)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 6) (10)
                                                    try rw [show (a + 6) + (10) + 1 + (11) = a + 28 by lib_nat] at h
                                                    try rw [show (a + 6) + (10) + 1 = a + 17 by lib_nat] at h
                                                    try rw [show (a + 6) + (11) = a + 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 20)))))) := by
                                                    have h := A2.mk K O x hT (13) (a + 6) (10)
                                                    try rw [show (a + 6) + (10) + 1 + (13) = a + 30 by lib_nat] at h
                                                    try rw [show (a + 6) + (10) + 1 = a + 17 by lib_nat] at h
                                                    try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 20)) (Zs K x (a + 22))) (Zs K x (a + 24))) (Zs K x (a + 26))) (Zs K x (a + 28))) (Zs K x (a + 30))) (Zs K x (a + 32)))) (K.neg (K.mul (Zs K x (a + 19)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 20))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 19)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 6) (0)
                                                      try rw [show (a + 6) + (0) + 1 + (12) = a + 19 by lib_nat] at h
                                                      try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                                      try rw [show (a + 6) + (12) = a + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 19)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 6) (2)
                                                      try rw [show (a + 6) + (2) + 1 + (12) = a + 21 by lib_nat] at h
                                                      try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                                      try rw [show (a + 6) + (12) = a + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 19)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 6) (4)
                                                      try rw [show (a + 6) + (4) + 1 + (12) = a + 23 by lib_nat] at h
                                                      try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                                      try rw [show (a + 6) + (12) = a + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 19)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 6) (6)
                                                      try rw [show (a + 6) + (6) + 1 + (12) = a + 25 by lib_nat] at h
                                                      try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                                      try rw [show (a + 6) + (12) = a + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 19)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 6) (8)
                                                      try rw [show (a + 6) + (8) + 1 + (12) = a + 27 by lib_nat] at h
                                                      try rw [show (a + 6) + (8) + 1 = a + 15 by lib_nat] at h
                                                      try rw [show (a + 6) + (12) = a + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 19)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 6) (10)
                                                      try rw [show (a + 6) + (10) + 1 + (12) = a + 29 by lib_nat] at h
                                                      try rw [show (a + 6) + (10) + 1 = a + 17 by lib_nat] at h
                                                      try rw [show (a + 6) + (12) = a + 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 19)) (Zs K x (a + 20)))))) := by
                                                      have h := A2.mk K O x hT (13) (a + 6) (11)
                                                      try rw [show (a + 6) + (11) + 1 + (13) = a + 31 by lib_nat] at h
                                                      try rw [show (a + 6) + (11) + 1 = a + 18 by lib_nat] at h
                                                      try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 21)) (Zs K x (a + 23))) (Zs K x (a + 25))) (Zs K x (a + 27))) (Zs K x (a + 29))) (Zs K x (a + 31))) (Zs K x (a + 33)))) (K.neg (K.mul (Zs K x (a + 20)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 20)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 6) (0)
                                                        try rw [show (a + 6) + (0) + 1 + (13) = a + 20 by lib_nat] at h
                                                        try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                                        try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 20)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 6) (2)
                                                        try rw [show (a + 6) + (2) + 1 + (13) = a + 22 by lib_nat] at h
                                                        try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                                        try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 20)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 6) (4)
                                                        try rw [show (a + 6) + (4) + 1 + (13) = a + 24 by lib_nat] at h
                                                        try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                                        try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 20)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 6) (6)
                                                        try rw [show (a + 6) + (6) + 1 + (13) = a + 26 by lib_nat] at h
                                                        try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                                        try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 20)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 6) (8)
                                                        try rw [show (a + 6) + (8) + 1 + (13) = a + 28 by lib_nat] at h
                                                        try rw [show (a + 6) + (8) + 1 = a + 15 by lib_nat] at h
                                                        try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 20)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 6) (10)
                                                        try rw [show (a + 6) + (10) + 1 + (13) = a + 30 by lib_nat] at h
                                                        try rw [show (a + 6) + (10) + 1 = a + 17 by lib_nat] at h
                                                        try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 33))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 20)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 6) (12)
                                                        try rw [show (a + 6) + (12) + 1 + (13) = a + 32 by lib_nat] at h
                                                        try rw [show (a + 6) + (12) + 1 = a + 19 by lib_nat] at h
                                                        try rw [show (a + 6) + (13) = a + 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 22)) (Zs K x (a + 24))) (Zs K x (a + 26))) (Zs K x (a + 28))) (Zs K x (a + 30))) (Zs K x (a + 32))) (Zs K x (a + 34)))) (K.neg (K.mul (Zs K x (a + 21)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 21)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 6) (0)
                                                          try rw [show (a + 6) + (0) + 1 + (14) = a + 21 by lib_nat] at h
                                                          try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                                          try rw [show (a + 6) + (14) = a + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + 21)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 6) (2)
                                                          try rw [show (a + 6) + (2) + 1 + (14) = a + 23 by lib_nat] at h
                                                          try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                                          try rw [show (a + 6) + (14) = a + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + 21)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 6) (4)
                                                          try rw [show (a + 6) + (4) + 1 + (14) = a + 25 by lib_nat] at h
                                                          try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                                          try rw [show (a + 6) + (14) = a + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 21)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 6) (6)
                                                          try rw [show (a + 6) + (6) + 1 + (14) = a + 27 by lib_nat] at h
                                                          try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                                          try rw [show (a + 6) + (14) = a + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 21)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 6) (8)
                                                          try rw [show (a + 6) + (8) + 1 + (14) = a + 29 by lib_nat] at h
                                                          try rw [show (a + 6) + (8) + 1 = a + 15 by lib_nat] at h
                                                          try rw [show (a + 6) + (14) = a + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 21)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 6) (10)
                                                          try rw [show (a + 6) + (10) + 1 + (14) = a + 31 by lib_nat] at h
                                                          try rw [show (a + 6) + (10) + 1 = a + 17 by lib_nat] at h
                                                          try rw [show (a + 6) + (14) = a + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + 34))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 21)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 6) (12)
                                                          try rw [show (a + 6) + (12) + 1 + (14) = a + 33 by lib_nat] at h
                                                          try rw [show (a + 6) + (12) + 1 = a + 19 by lib_nat] at h
                                                          try rw [show (a + 6) + (14) = a + 20 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                      | succ w =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + w + 28 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + w + 23)) (Zs K x (a + w + 25))) (Zs K x (a + w + 27))) (Zs K x (a + w + 29))) (Zs K x (a + w + 31))) (Zs K x (a + w + 33))) (Zs K x (a + w + 35)))) (K.neg (K.mul (Zs K x (a + w + 22)) (K.add (K.add (K.add (K.add (K.add (K.add (Zs K x (a + 8)) (Zs K x (a + 10))) (Zs K x (a + 12))) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20)))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + w + 23))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + w + 22)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 6) (0)
                                                          try rw [show (a + 6) + (0) + 1 + (w + 15) = a + w + 22 by lib_nat] at h
                                                          try rw [show (a + 6) + (0) + 1 = a + 7 by lib_nat] at h
                                                          try rw [show (a + 6) + (w + 15) = a + w + 21 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + w + 25))) (K.neg (K.mul (Zs K x (a + 10)) (Zs K x (a + w + 22)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 6) (2)
                                                          try rw [show (a + 6) + (2) + 1 + (w + 15) = a + w + 24 by lib_nat] at h
                                                          try rw [show (a + 6) + (2) + 1 = a + 9 by lib_nat] at h
                                                          try rw [show (a + 6) + (w + 15) = a + w + 21 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + w + 27))) (K.neg (K.mul (Zs K x (a + 12)) (Zs K x (a + w + 22)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 6) (4)
                                                          try rw [show (a + 6) + (4) + 1 + (w + 15) = a + w + 26 by lib_nat] at h
                                                          try rw [show (a + 6) + (4) + 1 = a + 11 by lib_nat] at h
                                                          try rw [show (a + 6) + (w + 15) = a + w + 21 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + w + 29))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + w + 22)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 6) (6)
                                                          try rw [show (a + 6) + (6) + 1 + (w + 15) = a + w + 28 by lib_nat] at h
                                                          try rw [show (a + 6) + (6) + 1 = a + 13 by lib_nat] at h
                                                          try rw [show (a + 6) + (w + 15) = a + w + 21 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + w + 31))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + w + 22)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 6) (8)
                                                          try rw [show (a + 6) + (8) + 1 + (w + 15) = a + w + 30 by lib_nat] at h
                                                          try rw [show (a + 6) + (8) + 1 = a + 15 by lib_nat] at h
                                                          try rw [show (a + 6) + (w + 15) = a + w + 21 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + w + 33))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + w + 22)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 6) (10)
                                                          try rw [show (a + 6) + (10) + 1 + (w + 15) = a + w + 32 by lib_nat] at h
                                                          try rw [show (a + 6) + (10) + 1 = a + 17 by lib_nat] at h
                                                          try rw [show (a + 6) + (w + 15) = a + w + 21 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 7)) (Zs K x (a + w + 35))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + w + 22)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 6) (12)
                                                          try rw [show (a + 6) + (12) + 1 + (w + 15) = a + w + 34 by lib_nat] at h
                                                          try rw [show (a + 6) + (12) + 1 = a + 19 by lib_nat] at h
                                                          try rw [show (a + 6) + (w + 15) = a + w + 21 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)

end signs

end GenA7
