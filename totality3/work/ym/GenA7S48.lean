/-
  ym/GenA7S48 — T45, G54: part of the generated proof of (A) (GenA7 split by cert/A/gen/split_gen.py).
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
theorem sg48 (i w : Nat) : O.le K.zero (K.neg (Lagrange.minor K (pv1 K (fun i => x (i + 3))) (fun i => x (i + 3)) i (i + w + 1))) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (4))))))
      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (5))))) := A1.Dn K O x hD (3) (1) (3) (4) (5) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
      have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (5))) := O.mul_nonneg _ _ (hx (2)) (hx (4))
      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (4))))))
        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (6))))) := A1.Dn K O x hD (3) (2) (3) (4) (5) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
        have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (6))) := O.mul_nonneg _ _ (hx (2)) (hx (5))
        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (4))))))
          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))))) := A1.Dn K O x hD (3) (3) (3) (4) (5) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (7))) := O.mul_nonneg _ _ (hx (2)) (hx (6))
          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (4))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (8))))) := A1.Dn K O x hD (3) (4) (3) (4) (5) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (2)) (hx (7))
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (4))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (9))))) := A1.Dn K O x hD (3) (5) (3) (4) (5) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (2)) (hx (8))
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (4))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (10))))) := A1.Dn K O x hD (3) (6) (3) (4) (5) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (2)) (hx (9))
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (4))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (11))))) := A1.Dn K O x hD (3) (7) (3) (4) (5) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (2)) (hx (10))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (4))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (12))))) := A1.Dn K O x hD (3) (8) (3) (4) (5) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (2)) (hx (11))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (4))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (13))))) := A1.Dn K O x hD (3) (9) (3) (4) (5) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (2)) (hx (12))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (4))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (14))))) := A1.Dn K O x hD (3) (10) (3) (4) (5) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (2)) (hx (13))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (4))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (15))))) := A1.Dn K O x hD (3) (11) (3) (4) (5) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (2)) (hx (14))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (4))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (16))))) := A1.Dn K O x hD (3) (12) (3) (4) (5) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (2)) (hx (15))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (4))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (17))))) := A1.Dn K O x hD (3) (13) (3) (4) (5) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (2)) (hx (16))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (4))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (18))))) := A1.Dn K O x hD (3) (14) (3) (4) (5) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (2)) (hx (17))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
                              | succ w =>
                                rw [show 0 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 19))) (K.neg (K.mul (K.add (Zs K x (w + 18)) (Zs K x (w + 20))) (Zs K x (4))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (w + 19))) := O.mul_nonneg _ _ (hx (2)) (hx (w + 18))
                                have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 18)) (Zs K x (w + 20))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (w + 19))))) := A1.Dn K O x hD (3) (w + 15) (3) (4) (5) (w + 18) (w + 19) (w + 20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (5))))))
        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (6))))) := A1.Dn K O x hD (4) (1) (4) (5) (6) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (5))))))
          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (7))))) := A1.Dn K O x hD (4) (2) (4) (5) (6) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (5))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))))) := A1.Dn K O x hD (4) (3) (4) (5) (6) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (5))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (9))))) := A1.Dn K O x hD (4) (4) (4) (5) (6) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (5))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (10))))) := A1.Dn K O x hD (4) (5) (4) (5) (6) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (5))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (11))))) := A1.Dn K O x hD (4) (6) (4) (5) (6) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (5))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (12))))) := A1.Dn K O x hD (4) (7) (4) (5) (6) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (5))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (13))))) := A1.Dn K O x hD (4) (8) (4) (5) (6) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (5))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (14))))) := A1.Dn K O x hD (4) (9) (4) (5) (6) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (5))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (15))))) := A1.Dn K O x hD (4) (10) (4) (5) (6) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (5))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (16))))) := A1.Dn K O x hD (4) (11) (4) (5) (6) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (5))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (17))))) := A1.Dn K O x hD (4) (12) (4) (5) (6) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (5))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (18))))) := A1.Dn K O x hD (4) (13) (4) (5) (6) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (5))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (19))))) := A1.Dn K O x hD (4) (14) (4) (5) (6) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  rw [show 0 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (w + 20))) (K.neg (K.mul (K.add (Zs K x (w + 19)) (Zs K x (w + 21))) (Zs K x (5))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 19)) (Zs K x (w + 21))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (w + 20))))) := A1.Dn K O x hD (4) (w + 15) (4) (5) (6) (w + 19) (w + 20) (w + 21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (6))))))
          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (7))))) := A1.Dn K O x hD (5) (1) (5) (6) (7) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (6))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (8))))) := A1.Dn K O x hD (5) (2) (5) (6) (7) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (6))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))))) := A1.Dn K O x hD (5) (3) (5) (6) (7) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (6))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (10))))) := A1.Dn K O x hD (5) (4) (5) (6) (7) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (6))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (11))))) := A1.Dn K O x hD (5) (5) (5) (6) (7) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (6))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (12))))) := A1.Dn K O x hD (5) (6) (5) (6) (7) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (6))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (13))))) := A1.Dn K O x hD (5) (7) (5) (6) (7) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (6))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (14))))) := A1.Dn K O x hD (5) (8) (5) (6) (7) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (6))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (15))))) := A1.Dn K O x hD (5) (9) (5) (6) (7) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (6))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (16))))) := A1.Dn K O x hD (5) (10) (5) (6) (7) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (6))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (17))))) := A1.Dn K O x hD (5) (11) (5) (6) (7) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (6))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (18))))) := A1.Dn K O x hD (5) (12) (5) (6) (7) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (6))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (19))))) := A1.Dn K O x hD (5) (13) (5) (6) (7) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (6))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (20))))) := A1.Dn K O x hD (5) (14) (5) (6) (7) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    rw [show 0 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (w + 21))) (K.neg (K.mul (K.add (Zs K x (w + 20)) (Zs K x (w + 22))) (Zs K x (6))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 20)) (Zs K x (w + 22))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (w + 21))))) := A1.Dn K O x hD (5) (w + 15) (5) (6) (7) (w + 20) (w + 21) (w + 22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (7))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (8))))) := A1.Dn K O x hD (6) (1) (6) (7) (8) (7) (8) (9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (7))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (9))))) := A1.Dn K O x hD (6) (2) (6) (7) (8) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (7))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))))) := A1.Dn K O x hD (6) (3) (6) (7) (8) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (7))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (11))))) := A1.Dn K O x hD (6) (4) (6) (7) (8) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (7))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (12))))) := A1.Dn K O x hD (6) (5) (6) (7) (8) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (7))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (13))))) := A1.Dn K O x hD (6) (6) (6) (7) (8) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (7))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (14))))) := A1.Dn K O x hD (6) (7) (6) (7) (8) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (7))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (15))))) := A1.Dn K O x hD (6) (8) (6) (7) (8) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (7))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (16))))) := A1.Dn K O x hD (6) (9) (6) (7) (8) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (7))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (17))))) := A1.Dn K O x hD (6) (10) (6) (7) (8) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (7))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (18))))) := A1.Dn K O x hD (6) (11) (6) (7) (8) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (7))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (19))))) := A1.Dn K O x hD (6) (12) (6) (7) (8) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (7))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (20))))) := A1.Dn K O x hD (6) (13) (6) (7) (8) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (21))) (K.neg (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (7))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (21))))) := A1.Dn K O x hD (6) (14) (6) (7) (8) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (w + 22))) (K.neg (K.mul (K.add (Zs K x (w + 21)) (Zs K x (w + 23))) (Zs K x (7))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 21)) (Zs K x (w + 23))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (w + 22))))) := A1.Dn K O x hD (6) (w + 15) (6) (7) (8) (w + 21) (w + 22) (w + 23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ i =>
          cases i with
          | zero =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (8))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (9))))) := A1.Dn K O x hD (7) (1) (7) (8) (9) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (8))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (10))))) := A1.Dn K O x hD (7) (2) (7) (8) (9) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (8))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))))) := A1.Dn K O x hD (7) (3) (7) (8) (9) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (8))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (12))))) := A1.Dn K O x hD (7) (4) (7) (8) (9) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (8))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (13))))) := A1.Dn K O x hD (7) (5) (7) (8) (9) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (8))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (14))))) := A1.Dn K O x hD (7) (6) (7) (8) (9) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (8))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (15))))) := A1.Dn K O x hD (7) (7) (7) (8) (9) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (8))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (16))))) := A1.Dn K O x hD (7) (8) (7) (8) (9) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (8))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (17))))) := A1.Dn K O x hD (7) (9) (7) (8) (9) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (8))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (18))))) := A1.Dn K O x hD (7) (10) (7) (8) (9) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (8))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (19))))) := A1.Dn K O x hD (7) (11) (7) (8) (9) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (8))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (20))))) := A1.Dn K O x hD (7) (12) (7) (8) (9) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (21))) (K.neg (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (8))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (21))))) := A1.Dn K O x hD (7) (13) (7) (8) (9) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (22))) (K.neg (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (8))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (22))))) := A1.Dn K O x hD (7) (14) (7) (8) (9) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        rw [show 0 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (w + 23))) (K.neg (K.mul (K.add (Zs K x (w + 22)) (Zs K x (w + 24))) (Zs K x (8))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 22)) (Zs K x (w + 24))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (w + 23))))) := A1.Dn K O x hD (7) (w + 15) (7) (8) (9) (w + 22) (w + 23) (w + 24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ i =>
            cases i with
            | zero =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (9))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (10))))) := A1.Dn K O x hD (8) (1) (8) (9) (10) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (9))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (11))))) := A1.Dn K O x hD (8) (2) (8) (9) (10) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (9))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))))) := A1.Dn K O x hD (8) (3) (8) (9) (10) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (9))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (13))))) := A1.Dn K O x hD (8) (4) (8) (9) (10) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (9))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (14))))) := A1.Dn K O x hD (8) (5) (8) (9) (10) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (9))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (15))))) := A1.Dn K O x hD (8) (6) (8) (9) (10) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (9))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (16))))) := A1.Dn K O x hD (8) (7) (8) (9) (10) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (9))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (17))))) := A1.Dn K O x hD (8) (8) (8) (9) (10) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (9))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (18))))) := A1.Dn K O x hD (8) (9) (8) (9) (10) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (9))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (19))))) := A1.Dn K O x hD (8) (10) (8) (9) (10) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (9))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (20))))) := A1.Dn K O x hD (8) (11) (8) (9) (10) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (21))) (K.neg (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (9))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (21))))) := A1.Dn K O x hD (8) (12) (8) (9) (10) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (22))) (K.neg (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (9))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (22))))) := A1.Dn K O x hD (8) (13) (8) (9) (10) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (23))) (K.neg (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (9))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (23))))) := A1.Dn K O x hD (8) (14) (8) (9) (10) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          rw [show 0 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (w + 24))) (K.neg (K.mul (K.add (Zs K x (w + 23)) (Zs K x (w + 25))) (Zs K x (9))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 23)) (Zs K x (w + 25))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (w + 24))))) := A1.Dn K O x hD (8) (w + 15) (8) (9) (10) (w + 23) (w + 24) (w + 25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ i =>
              cases i with
              | zero =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (10))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (11))))) := A1.Dn K O x hD (9) (1) (9) (10) (11) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (10))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (12))))) := A1.Dn K O x hD (9) (2) (9) (10) (11) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (10))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))))) := A1.Dn K O x hD (9) (3) (9) (10) (11) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (10))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (14))))) := A1.Dn K O x hD (9) (4) (9) (10) (11) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (10))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (15))))) := A1.Dn K O x hD (9) (5) (9) (10) (11) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (10))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (16))))) := A1.Dn K O x hD (9) (6) (9) (10) (11) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (10))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (17))))) := A1.Dn K O x hD (9) (7) (9) (10) (11) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (10))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (18))))) := A1.Dn K O x hD (9) (8) (9) (10) (11) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (10))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (19))))) := A1.Dn K O x hD (9) (9) (9) (10) (11) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (10))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (20))))) := A1.Dn K O x hD (9) (10) (9) (10) (11) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (21))) (K.neg (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (10))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (21))))) := A1.Dn K O x hD (9) (11) (9) (10) (11) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (22))) (K.neg (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (10))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (22))))) := A1.Dn K O x hD (9) (12) (9) (10) (11) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (23))) (K.neg (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (10))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (23))))) := A1.Dn K O x hD (9) (13) (9) (10) (11) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (24))) (K.neg (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (10))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (24))))) := A1.Dn K O x hD (9) (14) (9) (10) (11) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (w + 25))) (K.neg (K.mul (K.add (Zs K x (w + 24)) (Zs K x (w + 26))) (Zs K x (10))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 24)) (Zs K x (w + 26))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (w + 25))))) := A1.Dn K O x hD (9) (w + 15) (9) (10) (11) (w + 24) (w + 25) (w + 26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ i =>
                cases i with
                | zero =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (11))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (12))))) := A1.Dn K O x hD (10) (1) (10) (11) (12) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (11))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (13))))) := A1.Dn K O x hD (10) (2) (10) (11) (12) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (11))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))))) := A1.Dn K O x hD (10) (3) (10) (11) (12) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (11))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (15))))) := A1.Dn K O x hD (10) (4) (10) (11) (12) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (11))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (16))))) := A1.Dn K O x hD (10) (5) (10) (11) (12) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (11))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (17))))) := A1.Dn K O x hD (10) (6) (10) (11) (12) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (11))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (18))))) := A1.Dn K O x hD (10) (7) (10) (11) (12) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (11))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (19))))) := A1.Dn K O x hD (10) (8) (10) (11) (12) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (11))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (20))))) := A1.Dn K O x hD (10) (9) (10) (11) (12) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (21))) (K.neg (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (11))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (21))))) := A1.Dn K O x hD (10) (10) (10) (11) (12) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (22))) (K.neg (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (11))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (22))))) := A1.Dn K O x hD (10) (11) (10) (11) (12) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (23))) (K.neg (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (11))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (23))))) := A1.Dn K O x hD (10) (12) (10) (11) (12) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (24))) (K.neg (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (11))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (24))))) := A1.Dn K O x hD (10) (13) (10) (11) (12) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (25))) (K.neg (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (11))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (25))))) := A1.Dn K O x hD (10) (14) (10) (11) (12) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (w + 26))) (K.neg (K.mul (K.add (Zs K x (w + 25)) (Zs K x (w + 27))) (Zs K x (11))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 25)) (Zs K x (w + 27))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (w + 26))))) := A1.Dn K O x hD (10) (w + 15) (10) (11) (12) (w + 25) (w + 26) (w + 27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ i =>
                  cases i with
                  | zero =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (12))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (13))))) := A1.Dn K O x hD (11) (1) (11) (12) (13) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (12))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (14))))) := A1.Dn K O x hD (11) (2) (11) (12) (13) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (12))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))))) := A1.Dn K O x hD (11) (3) (11) (12) (13) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (12))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (16))))) := A1.Dn K O x hD (11) (4) (11) (12) (13) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (12))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (17))))) := A1.Dn K O x hD (11) (5) (11) (12) (13) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (12))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (18))))) := A1.Dn K O x hD (11) (6) (11) (12) (13) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (12))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (19))))) := A1.Dn K O x hD (11) (7) (11) (12) (13) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (12))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (20))))) := A1.Dn K O x hD (11) (8) (11) (12) (13) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (21))) (K.neg (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (12))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (21))))) := A1.Dn K O x hD (11) (9) (11) (12) (13) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (22))) (K.neg (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (12))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (22))))) := A1.Dn K O x hD (11) (10) (11) (12) (13) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (23))) (K.neg (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (12))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (23))))) := A1.Dn K O x hD (11) (11) (11) (12) (13) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (24))) (K.neg (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (12))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (24))))) := A1.Dn K O x hD (11) (12) (11) (12) (13) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (25))) (K.neg (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (12))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (25))))) := A1.Dn K O x hD (11) (13) (11) (12) (13) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (26))) (K.neg (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (12))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (26))))) := A1.Dn K O x hD (11) (14) (11) (12) (13) (25) (26) (27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (w + 27))) (K.neg (K.mul (K.add (Zs K x (w + 26)) (Zs K x (w + 28))) (Zs K x (12))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 26)) (Zs K x (w + 28))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (w + 27))))) := A1.Dn K O x hD (11) (w + 15) (11) (12) (13) (w + 26) (w + 27) (w + 28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ i =>
                    cases i with
                    | zero =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (13))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (14))))) := A1.Dn K O x hD (12) (1) (12) (13) (14) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (13))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (15))))) := A1.Dn K O x hD (12) (2) (12) (13) (14) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (13))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))))) := A1.Dn K O x hD (12) (3) (12) (13) (14) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (13))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (17))))) := A1.Dn K O x hD (12) (4) (12) (13) (14) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (13))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (18))))) := A1.Dn K O x hD (12) (5) (12) (13) (14) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (13))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (19))))) := A1.Dn K O x hD (12) (6) (12) (13) (14) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (13))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (20))))) := A1.Dn K O x hD (12) (7) (12) (13) (14) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (21))) (K.neg (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (13))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (21))))) := A1.Dn K O x hD (12) (8) (12) (13) (14) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (22))) (K.neg (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (13))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (22))))) := A1.Dn K O x hD (12) (9) (12) (13) (14) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (23))) (K.neg (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (13))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (23))))) := A1.Dn K O x hD (12) (10) (12) (13) (14) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (24))) (K.neg (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (13))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (24))))) := A1.Dn K O x hD (12) (11) (12) (13) (14) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (25))) (K.neg (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (13))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (25))))) := A1.Dn K O x hD (12) (12) (12) (13) (14) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (26))) (K.neg (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (13))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (26))))) := A1.Dn K O x hD (12) (13) (12) (13) (14) (25) (26) (27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (27))) (K.neg (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (13))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (27))))) := A1.Dn K O x hD (12) (14) (12) (13) (14) (26) (27) (28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (w + 28))) (K.neg (K.mul (K.add (Zs K x (w + 27)) (Zs K x (w + 29))) (Zs K x (13))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 27)) (Zs K x (w + 29))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (w + 28))))) := A1.Dn K O x hD (12) (w + 15) (12) (13) (14) (w + 27) (w + 28) (w + 29) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ i =>
                      cases i with
                      | zero =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (14))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (15))))) := A1.Dn K O x hD (13) (1) (13) (14) (15) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (14))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (16))))) := A1.Dn K O x hD (13) (2) (13) (14) (15) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (14))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))))) := A1.Dn K O x hD (13) (3) (13) (14) (15) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (14))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (18))))) := A1.Dn K O x hD (13) (4) (13) (14) (15) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (14))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (19))))) := A1.Dn K O x hD (13) (5) (13) (14) (15) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (14))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (20))))) := A1.Dn K O x hD (13) (6) (13) (14) (15) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (21))) (K.neg (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (14))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (21))))) := A1.Dn K O x hD (13) (7) (13) (14) (15) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (22))) (K.neg (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (14))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (22))))) := A1.Dn K O x hD (13) (8) (13) (14) (15) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (23))) (K.neg (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (14))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (23))))) := A1.Dn K O x hD (13) (9) (13) (14) (15) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (24))) (K.neg (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (14))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (24))))) := A1.Dn K O x hD (13) (10) (13) (14) (15) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (25))) (K.neg (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (14))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (25))))) := A1.Dn K O x hD (13) (11) (13) (14) (15) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (26))) (K.neg (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (14))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (26))))) := A1.Dn K O x hD (13) (12) (13) (14) (15) (25) (26) (27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (27))) (K.neg (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (14))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (27))))) := A1.Dn K O x hD (13) (13) (13) (14) (15) (26) (27) (28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (28))) (K.neg (K.mul (K.add (Zs K x (27)) (Zs K x (29))) (Zs K x (14))))))
                                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (27)) (Zs K x (29))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (28))))) := A1.Dn K O x hD (13) (14) (13) (14) (15) (27) (28) (29) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (w + 29))) (K.neg (K.mul (K.add (Zs K x (w + 28)) (Zs K x (w + 30))) (Zs K x (14))))))
                                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 28)) (Zs K x (w + 30))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (w + 29))))) := A1.Dn K O x hD (13) (w + 15) (13) (14) (15) (w + 28) (w + 29) (w + 30) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ i =>
                        cases i with
                        | zero =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (15))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (16))))) := A1.Dn K O x hD (14) (1) (14) (15) (16) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (15))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (17))))) := A1.Dn K O x hD (14) (2) (14) (15) (16) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (15))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))))) := A1.Dn K O x hD (14) (3) (14) (15) (16) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (15))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (19))))) := A1.Dn K O x hD (14) (4) (14) (15) (16) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (15))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (20))))) := A1.Dn K O x hD (14) (5) (14) (15) (16) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (21))) (K.neg (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (15))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (21))))) := A1.Dn K O x hD (14) (6) (14) (15) (16) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (22))) (K.neg (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (15))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (22))))) := A1.Dn K O x hD (14) (7) (14) (15) (16) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (23))) (K.neg (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (15))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (23))))) := A1.Dn K O x hD (14) (8) (14) (15) (16) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (24))) (K.neg (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (15))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (24))))) := A1.Dn K O x hD (14) (9) (14) (15) (16) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (25))) (K.neg (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (15))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (25))))) := A1.Dn K O x hD (14) (10) (14) (15) (16) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (26))) (K.neg (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (15))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (26))))) := A1.Dn K O x hD (14) (11) (14) (15) (16) (25) (26) (27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (27))) (K.neg (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (15))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (27))))) := A1.Dn K O x hD (14) (12) (14) (15) (16) (26) (27) (28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (28))) (K.neg (K.mul (K.add (Zs K x (27)) (Zs K x (29))) (Zs K x (15))))))
                                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (27)) (Zs K x (29))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (28))))) := A1.Dn K O x hD (14) (13) (14) (15) (16) (27) (28) (29) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (29))) (K.neg (K.mul (K.add (Zs K x (28)) (Zs K x (30))) (Zs K x (15))))))
                                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (28)) (Zs K x (30))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (29))))) := A1.Dn K O x hD (14) (14) (14) (15) (16) (28) (29) (30) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                    | succ w =>
                                                      rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (w + 30))) (K.neg (K.mul (K.add (Zs K x (w + 29)) (Zs K x (w + 31))) (Zs K x (15))))))
                                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 29)) (Zs K x (w + 31))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (w + 30))))) := A1.Dn K O x hD (14) (w + 15) (14) (15) (16) (w + 29) (w + 30) (w + 31) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ i =>
                          cases i with
                          | zero =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (16))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (17))))) := A1.Dn K O x hD (15) (1) (15) (16) (17) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (16))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (18))))) := A1.Dn K O x hD (15) (2) (15) (16) (17) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (16))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))))) := A1.Dn K O x hD (15) (3) (15) (16) (17) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (16))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (20))))) := A1.Dn K O x hD (15) (4) (15) (16) (17) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (21))) (K.neg (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (16))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (21))))) := A1.Dn K O x hD (15) (5) (15) (16) (17) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (22))) (K.neg (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (16))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (22))))) := A1.Dn K O x hD (15) (6) (15) (16) (17) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (23))) (K.neg (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (16))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (23))))) := A1.Dn K O x hD (15) (7) (15) (16) (17) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (24))) (K.neg (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (16))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (24))))) := A1.Dn K O x hD (15) (8) (15) (16) (17) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (25))) (K.neg (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (16))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (25))))) := A1.Dn K O x hD (15) (9) (15) (16) (17) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (26))) (K.neg (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (16))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (26))))) := A1.Dn K O x hD (15) (10) (15) (16) (17) (25) (26) (27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (27))) (K.neg (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (16))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (27))))) := A1.Dn K O x hD (15) (11) (15) (16) (17) (26) (27) (28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (28))) (K.neg (K.mul (K.add (Zs K x (27)) (Zs K x (29))) (Zs K x (16))))))
                                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (27)) (Zs K x (29))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (28))))) := A1.Dn K O x hD (15) (12) (15) (16) (17) (27) (28) (29) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (29))) (K.neg (K.mul (K.add (Zs K x (28)) (Zs K x (30))) (Zs K x (16))))))
                                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (28)) (Zs K x (30))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (29))))) := A1.Dn K O x hD (15) (13) (15) (16) (17) (28) (29) (30) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (30))) (K.neg (K.mul (K.add (Zs K x (29)) (Zs K x (31))) (Zs K x (16))))))
                                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (29)) (Zs K x (31))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (30))))) := A1.Dn K O x hD (15) (14) (15) (16) (17) (29) (30) (31) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                      | succ w =>
                                                        rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (w + 31))) (K.neg (K.mul (K.add (Zs K x (w + 30)) (Zs K x (w + 32))) (Zs K x (16))))))
                                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 30)) (Zs K x (w + 32))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (w + 31))))) := A1.Dn K O x hD (15) (w + 15) (15) (16) (17) (w + 30) (w + 31) (w + 32) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ a =>
                            cases w with
                            | zero =>
                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0 + 1 = a + 14 by lib_nat]
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 18))) (K.neg (K.mul (K.add (Zs K x (a + 17)) (Zs K x (a + 19))) (Zs K x (a + 17))))))
                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 17)) (Zs K x (a + 19))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 18))))) := A1.Dn K O x hD (a + 16) (1) (a + 16) (a + 17) (a + 18) (a + 17) (a + 18) (a + 19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 19))) (K.neg (K.mul (K.add (Zs K x (a + 18)) (Zs K x (a + 20))) (Zs K x (a + 17))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 18)) (Zs K x (a + 20))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 19))))) := A1.Dn K O x hD (a + 16) (2) (a + 16) (a + 17) (a + 18) (a + 18) (a + 19) (a + 20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 20))) (K.neg (K.mul (K.add (Zs K x (a + 19)) (Zs K x (a + 21))) (Zs K x (a + 17))))))
                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 19)) (Zs K x (a + 21))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 20))))) := A1.Dn K O x hD (a + 16) (3) (a + 16) (a + 17) (a + 18) (a + 19) (a + 20) (a + 21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1) + 1 = a + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 21))) (K.neg (K.mul (K.add (Zs K x (a + 20)) (Zs K x (a + 22))) (Zs K x (a + 17))))))
                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 20)) (Zs K x (a + 22))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 21))))) := A1.Dn K O x hD (a + 16) (4) (a + 16) (a + 17) (a + 18) (a + 20) (a + 21) (a + 22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1) + 1 = a + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 22))) (K.neg (K.mul (K.add (Zs K x (a + 21)) (Zs K x (a + 23))) (Zs K x (a + 17))))))
                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 21)) (Zs K x (a + 23))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 22))))) := A1.Dn K O x hD (a + 16) (5) (a + 16) (a + 17) (a + 18) (a + 21) (a + 22) (a + 23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1) + 1 = a + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 23))) (K.neg (K.mul (K.add (Zs K x (a + 22)) (Zs K x (a + 24))) (Zs K x (a + 17))))))
                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 22)) (Zs K x (a + 24))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 23))))) := A1.Dn K O x hD (a + 16) (6) (a + 16) (a + 17) (a + 18) (a + 22) (a + 23) (a + 24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 24))) (K.neg (K.mul (K.add (Zs K x (a + 23)) (Zs K x (a + 25))) (Zs K x (a + 17))))))
                                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 23)) (Zs K x (a + 25))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 24))))) := A1.Dn K O x hD (a + 16) (7) (a + 16) (a + 17) (a + 18) (a + 23) (a + 24) (a + 25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 25))) (K.neg (K.mul (K.add (Zs K x (a + 24)) (Zs K x (a + 26))) (Zs K x (a + 17))))))
                                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 24)) (Zs K x (a + 26))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 25))))) := A1.Dn K O x hD (a + 16) (8) (a + 16) (a + 17) (a + 18) (a + 24) (a + 25) (a + 26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 26))) (K.neg (K.mul (K.add (Zs K x (a + 25)) (Zs K x (a + 27))) (Zs K x (a + 17))))))
                                              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 25)) (Zs K x (a + 27))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 26))))) := A1.Dn K O x hD (a + 16) (9) (a + 16) (a + 17) (a + 18) (a + 25) (a + 26) (a + 27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 27))) (K.neg (K.mul (K.add (Zs K x (a + 26)) (Zs K x (a + 28))) (Zs K x (a + 17))))))
                                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 26)) (Zs K x (a + 28))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 27))))) := A1.Dn K O x hD (a + 16) (10) (a + 16) (a + 17) (a + 18) (a + 26) (a + 27) (a + 28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 28))) (K.neg (K.mul (K.add (Zs K x (a + 27)) (Zs K x (a + 29))) (Zs K x (a + 17))))))
                                                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 27)) (Zs K x (a + 29))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 28))))) := A1.Dn K O x hD (a + 16) (11) (a + 16) (a + 17) (a + 18) (a + 27) (a + 28) (a + 29) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 29))) (K.neg (K.mul (K.add (Zs K x (a + 28)) (Zs K x (a + 30))) (Zs K x (a + 17))))))
                                                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 28)) (Zs K x (a + 30))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 29))))) := A1.Dn K O x hD (a + 16) (12) (a + 16) (a + 17) (a + 18) (a + 28) (a + 29) (a + 30) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 30))) (K.neg (K.mul (K.add (Zs K x (a + 29)) (Zs K x (a + 31))) (Zs K x (a + 17))))))
                                                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 29)) (Zs K x (a + 31))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 30))))) := A1.Dn K O x hD (a + 16) (13) (a + 16) (a + 17) (a + 18) (a + 29) (a + 30) (a + 31) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 31))) (K.neg (K.mul (K.add (Zs K x (a + 30)) (Zs K x (a + 32))) (Zs K x (a + 17))))))
                                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 30)) (Zs K x (a + 32))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 31))))) := A1.Dn K O x hD (a + 16) (14) (a + 16) (a + 17) (a + 18) (a + 30) (a + 31) (a + 32) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                      | succ w =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + w + 28 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + w + 32))) (K.neg (K.mul (K.add (Zs K x (a + w + 31)) (Zs K x (a + w + 33))) (Zs K x (a + 17))))))
                                                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + w + 31)) (Zs K x (a + w + 33))) (Zs K x (a + 17))) (K.neg (K.mul (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + w + 32))))) := A1.Dn K O x hD (a + 16) (w + 15) (a + 16) (a + 17) (a + 18) (a + w + 31) (a + w + 32) (a + w + 33) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)

end signs

end GenA7
