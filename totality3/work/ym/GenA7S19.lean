/-
  ym/GenA7S19 — T45, G54: part of the generated proof of (A) (GenA7 split by cert/A/gen/split_gen.py).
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
theorem sg19 (i w : Nat) : O.le K.zero (K.neg (Lagrange.minor K (Zs K (pv4 K (fun i => x (i + 2)))) (fun i => x (i + 7)) i (i + w + 1))) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (9))) (K.neg (K.mul (Zs K x (7)) (Zs K x (8))))))
      have t0 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (8))))))
        have t0 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
        have t1 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (7)) (hx (7))
        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (11))) (K.neg (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (8))))))
          have t0 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
          have t1 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
          have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (12))) (K.neg (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (8))))))
            have t0 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (3)) (hx (7))
            have t1 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
            have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (7)) (hx (7))
            have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (7)) (hx (9))
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (13))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (8))))))
              have t0 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (2)) (hx (7))
              have t1 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
              have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
              have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
              have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (7)) (hx (10))
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (14))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (8))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (9))))) := A1.Dn K O x hD (7) (1) (7) (8) (9) (8) (9) (10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t1 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (3)) (hx (7))
                have t2 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
                have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (6)) (hx (8))
                have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (7)) (hx (11))
                have t5 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (8)) (hx (8))
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (15))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (8))))))
                  have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (11))))) := A1.Dn K O x hD (6) (4) (6) (7) (8) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (10))))) := A1.Dn K O x hD (7) (2) (7) (8) (9) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (12))))) := A1.Dn K O x hD (7) (4) (7) (8) (9) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (11))))) := A1.Dn K O x hD (8) (2) (8) (9) (10) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t4 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (4)) (hx (7))
                  have t5 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (5)) (hx (10))
                  have t6 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                  have t7 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (7)) (hx (10))
                  have t8 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (9)) (hx (10))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (16))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (8))))))
                    have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))))) := A1.Dn K O x hD (7) (3) (7) (8) (9) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t1 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (5)) (hx (7))
                    have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (6)) (hx (10))
                    have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (7)) (hx (7))
                    have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (7)) (hx (13))
                    have t5 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (8)) (hx (10))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (17))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (8))))))
                      have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (12))))) := A1.Dn K O x hD (7) (4) (7) (8) (9) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t1 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (6)) (hx (7))
                      have t2 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (6)) (hx (11))
                      have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                      have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (7)) (hx (14))
                      have t5 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (8)) (hx (11))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (18))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (8))))))
                        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (13))))) := A1.Dn K O x hD (7) (5) (7) (8) (9) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t1 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (6)) (hx (12))
                        have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (8))) := O.mul_nonneg _ _ (hx (7)) (hx (7))
                        have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (7)) (hx (9))
                        have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (7)) (hx (15))
                        have t5 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (8)) (hx (12))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (8))))))
                          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (14))))) := A1.Dn K O x hD (7) (6) (7) (8) (9) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t1 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (6)) (hx (13))
                          have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                          have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (7)) (hx (10))
                          have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (7)) (hx (16))
                          have t5 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (8)) (hx (13))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (8))))))
                            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (14))))) := A1.Dn K O x hD (6) (7) (6) (7) (8) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (13))))) := A1.Dn K O x hD (7) (5) (7) (8) (9) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (15))))) := A1.Dn K O x hD (7) (7) (7) (8) (9) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (14))))) := A1.Dn K O x hD (8) (5) (8) (9) (10) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t4 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (5)) (hx (13))
                            have t5 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (7)) (hx (9))
                            have t6 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (7)) (hx (13))
                            have t7 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (7)) (hx (17))
                            have t8 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (9)) (hx (13))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (8))))))
                              have t0 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (7)) (hx (10))
                              have t1 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (7)) (hx (12))
                              have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (7)) (hx (14))
                              have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (7)) (hx (16))
                              have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (7)) (hx (18))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (8))))))
                                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (16))))) := A1.Dn K O x hD (6) (9) (6) (7) (8) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (15))))) := A1.Dn K O x hD (7) (7) (7) (8) (9) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (17))))) := A1.Dn K O x hD (7) (9) (7) (8) (9) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (16))))) := A1.Dn K O x hD (8) (7) (8) (9) (10) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                have t4 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (5)) (hx (15))
                                have t5 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (7)) (hx (11))
                                have t6 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (7)) (hx (15))
                                have t7 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (20))) := O.mul_nonneg _ _ (hx (7)) (hx (19))
                                have t8 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (9)) (hx (15))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                              | succ w =>
                                rw [show 0 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 13)) (Zs K x (w + 15))) (Zs K x (w + 17))) (Zs K x (w + 19))) (Zs K x (w + 21))) (Zs K x (8))))))
                                have t0 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (w + 13))) := O.mul_nonneg _ _ (hx (7)) (hx (w + 12))
                                have t1 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (7)) (hx (w + 14))
                                have t2 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (w + 17))) := O.mul_nonneg _ _ (hx (7)) (hx (w + 16))
                                have t3 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (w + 19))) := O.mul_nonneg _ _ (hx (7)) (hx (w + 18))
                                have t4 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (w + 21))) := O.mul_nonneg _ _ (hx (7)) (hx (w + 20))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (9))))))
        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (11))) (K.neg (K.mul (Zs K x (8)) (Zs K x (9)))))) := by
          have h := A2.mk K O x hT (3) (5) (1)
          try rw [show (5) + (1) + 1 + (3) = 10 by lib_nat] at h
          try rw [show (5) + (1) + 1 = 7 by lib_nat] at h
          try rw [show (5) + (3) = 8 by lib_nat] at h
          exact A2.nn_of_nonpos_neg K O _ h
        have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (10))))) := A1.Dn K O x hD (5) (4) (5) (6) (7) (9) (10) (11) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
        have t2 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (4)) (hx (9))
        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (11))) (K.neg (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (9))))))
          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (10))) (K.neg (K.mul (Zs K x (5)) (Zs K x (9)))))) := by
            have h := A2.mk K O x hT (5) (3) (0)
            try rw [show (3) + (0) + 1 + (5) = 9 by lib_nat] at h
            try rw [show (3) + (0) + 1 = 4 by lib_nat] at h
            try rw [show (3) + (5) = 8 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (11))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9)))))) := by
            have h := A2.mk K O x hT (2) (6) (1)
            try rw [show (6) + (1) + 1 + (2) = 10 by lib_nat] at h
            try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
            try rw [show (6) + (2) = 8 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          have t2 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (3)) (hx (9))
          have t3 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (6)) (hx (8))
          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (12))) (K.neg (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (9))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (13))) (K.neg (K.mul (Zs K x (6)) (Zs K x (9)))))) := by
              have h := A2.mk K O x hT (7) (1) (3)
              try rw [show (1) + (3) + 1 + (7) = 12 by lib_nat] at h
              try rw [show (1) + (3) + 1 = 5 by lib_nat] at h
              try rw [show (1) + (7) = 8 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (12))))) := A1.Dn K O x hD (1) (10) (1) (2) (3) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (10))) (K.neg (K.mul (Zs K x (4)) (Zs K x (9)))))) := by
              have h := A2.mk K O x hT (6) (2) (0)
              try rw [show (2) + (0) + 1 + (6) = 9 by lib_nat] at h
              try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
              try rw [show (2) + (6) = 8 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (11))))) := A1.Dn K O x hD (2) (8) (2) (3) (4) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (12))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
              have h := A2.mk K O x hT (3) (6) (1)
              try rw [show (6) + (1) + 1 + (3) = 11 by lib_nat] at h
              try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
              try rw [show (6) + (3) = 9 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t5 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (0)) (hx (11))
            have t6 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (3)) (hx (10))
            have t7 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (13))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (9))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (11))) (K.neg (K.mul (Zs K x (9)) (Zs K x (3)))))) := by
                have h := A2.mk K O x hT (2) (0) (7)
                try rw [show (0) + (7) + 1 + (2) = 10 by lib_nat] at h
                try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                try rw [show (0) + (2) = 2 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (13))) (K.neg (K.mul (Zs K x (9)) (Zs K x (5)))))) := by
                have h := A2.mk K O x hT (4) (0) (7)
                try rw [show (0) + (7) + 1 + (4) = 12 by lib_nat] at h
                try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                try rw [show (0) + (4) = 4 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (12))))) := A1.Dn K O x hD (0) (11) (0) (1) (2) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (10))) (K.neg (K.mul (Zs K x (7)) (Zs K x (9)))))) := by
                have h := A2.mk K O x hT (3) (5) (0)
                try rw [show (5) + (0) + 1 + (3) = 9 by lib_nat] at h
                try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                try rw [show (5) + (3) = 8 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (12))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9)))))) := by
                have h := A2.mk K O x hT (3) (5) (2)
                try rw [show (5) + (2) + 1 + (3) = 11 by lib_nat] at h
                try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                try rw [show (5) + (3) = 8 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (13))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (4) (6) (1)
                try rw [show (6) + (1) + 1 + (4) = 12 by lib_nat] at h
                try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
                try rw [show (6) + (4) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (1)) (hx (11))
              have t7 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (5)) (hx (9))
              have t8 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (5)) (hx (11))
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (14))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (9))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (12))) (K.neg (K.mul (Zs K x (9)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT (3) (0) (7)
                  try rw [show (0) + (7) + 1 + (3) = 11 by lib_nat] at h
                  try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                  try rw [show (0) + (3) = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (6)))))) := by
                  have h := A2.mk K O x hT (5) (0) (7)
                  try rw [show (0) + (7) + 1 + (5) = 13 by lib_nat] at h
                  try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                  try rw [show (0) + (5) = 5 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (13))))) := A1.Dn K O x hD (0) (12) (0) (1) (2) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (5) (6) (1)
                  try rw [show (6) + (1) + 1 + (5) = 13 by lib_nat] at h
                  try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
                  try rw [show (6) + (5) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t4 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (1)) (hx (12))
                have t5 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (9))) := O.mul_nonneg _ _ (hx (7)) (hx (8))
                have t6 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (10))) := O.mul_nonneg _ _ (hx (8)) (hx (9))
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (15))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (9))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (13))) (K.neg (K.mul (Zs K x (9)) (Zs K x (5)))))) := by
                    have h := A2.mk K O x hT (4) (0) (7)
                    try rw [show (0) + (7) + 1 + (4) = 12 by lib_nat] at h
                    try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                    try rw [show (0) + (4) = 4 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (7)))))) := by
                    have h := A2.mk K O x hT (6) (0) (7)
                    try rw [show (0) + (7) + 1 + (6) = 14 by lib_nat] at h
                    try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                    try rw [show (0) + (6) = 6 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (14))))) := A1.Dn K O x hD (0) (13) (0) (1) (2) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9)))))) := by
                    have h := A2.mk K O x hT (5) (3) (4)
                    try rw [show (3) + (4) + 1 + (5) = 13 by lib_nat] at h
                    try rw [show (3) + (4) + 1 = 8 by lib_nat] at h
                    try rw [show (3) + (5) = 8 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (6) (6) (1)
                    try rw [show (6) + (1) + 1 + (6) = 14 by lib_nat] at h
                    try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
                    try rw [show (6) + (6) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (1)) (hx (13))
                  have t6 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (3)) (hx (13))
                  have t7 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (8)) (hx (10))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (16))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (9))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (5) (0) (7)
                      try rw [show (0) + (7) + 1 + (5) = 13 by lib_nat] at h
                      try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                      try rw [show (0) + (5) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (8)))))) := by
                      have h := A2.mk K O x hT (7) (0) (7)
                      try rw [show (0) + (7) + 1 + (7) = 15 by lib_nat] at h
                      try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                      try rw [show (0) + (7) = 7 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (15))))) := A1.Dn K O x hD (0) (14) (0) (1) (2) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
                      have h := A2.mk K O x hT (6) (3) (4)
                      try rw [show (3) + (4) + 1 + (6) = 14 by lib_nat] at h
                      try rw [show (3) + (4) + 1 = 8 by lib_nat] at h
                      try rw [show (3) + (6) = 9 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (12)))))) := by
                      have h := A2.mk K O x hT (5) (6) (1)
                      try rw [show (6) + (1) + 1 + (5) = 13 by lib_nat] at h
                      try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
                      try rw [show (6) + (5) = 11 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (7) (6) (1)
                      try rw [show (6) + (1) + 1 + (7) = 15 by lib_nat] at h
                      try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
                      try rw [show (6) + (7) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (1)) (hx (14))
                    have t7 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (3)) (hx (14))
                    have t8 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (6)) (hx (13))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (17))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (9))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (6) (0) (7)
                        try rw [show (0) + (7) + 1 + (6) = 14 by lib_nat] at h
                        try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                        try rw [show (0) + (6) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9)))))) := by
                        have h := A2.mk K O x hT (7) (1) (6)
                        try rw [show (1) + (6) + 1 + (7) = 15 by lib_nat] at h
                        try rw [show (1) + (6) + 1 = 8 by lib_nat] at h
                        try rw [show (1) + (7) = 8 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                        have h := A2.mk K O x hT (7) (3) (4)
                        try rw [show (3) + (4) + 1 + (7) = 15 by lib_nat] at h
                        try rw [show (3) + (4) + 1 = 8 by lib_nat] at h
                        try rw [show (3) + (7) = 10 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                        have h := A2.mk K O x hT (2) (6) (7)
                        try rw [show (6) + (7) + 1 + (2) = 16 by lib_nat] at h
                        try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                        try rw [show (6) + (2) = 8 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t4 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (0)) (hx (14))
                      have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (1)) (hx (15))
                      have t6 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (3)) (hx (15))
                      have t7 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (8)) (hx (12))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (18))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (9))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (7) (0) (7)
                          try rw [show (0) + (7) + 1 + (7) = 15 by lib_nat] at h
                          try rw [show (0) + (7) + 1 = 8 by lib_nat] at h
                          try rw [show (0) + (7) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (7) (0) (9)
                          try rw [show (0) + (9) + 1 + (7) = 17 by lib_nat] at h
                          try rw [show (0) + (9) + 1 = 10 by lib_nat] at h
                          try rw [show (0) + (7) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (17))))) := A1.Dn K O x hD (0) (16) (0) (1) (2) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (4) (3) (8)
                          try rw [show (3) + (8) + 1 + (4) = 16 by lib_nat] at h
                          try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                          try rw [show (3) + (4) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                          have h := A2.mk K O x hT (2) (6) (8)
                          try rw [show (6) + (8) + 1 + (2) = 17 by lib_nat] at h
                          try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                          try rw [show (6) + (2) = 8 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t5 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (11))))) := A1.Dn K O x hD (8) (2) (8) (9) (10) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (13))))) := A1.Dn K O x hD (8) (4) (8) (9) (10) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t7 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (12))))) := A1.Dn K O x hD (9) (2) (9) (10) (11) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t8 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (1)) (hx (16))
                        have t9 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (3)) (hx (16))
                        have t10 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (10)) (hx (11))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (9))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (7) (1) (6)
                            try rw [show (1) + (6) + 1 + (7) = 15 by lib_nat] at h
                            try rw [show (1) + (6) + 1 = 8 by lib_nat] at h
                            try rw [show (1) + (7) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (7) (3) (4)
                            try rw [show (3) + (4) + 1 + (7) = 15 by lib_nat] at h
                            try rw [show (3) + (4) + 1 = 8 by lib_nat] at h
                            try rw [show (3) + (7) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (5) (3) (8)
                            try rw [show (3) + (8) + 1 + (5) = 17 by lib_nat] at h
                            try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                            try rw [show (3) + (5) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (17))))) := A1.Dn K O x hD (3) (13) (3) (4) (5) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (4) (4) (9)
                            try rw [show (4) + (9) + 1 + (4) = 18 by lib_nat] at h
                            try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                            try rw [show (4) + (4) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (2) (6) (9)
                            try rw [show (6) + (9) + 1 + (2) = 18 by lib_nat] at h
                            try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                            try rw [show (6) + (2) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (1)) (hx (15))
                          have t7 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (2)) (hx (16))
                          have t8 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (4)) (hx (16))
                          have t9 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (4)) (hx (18))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (9))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (9)))))) := by
                              have h := A2.mk K O x hT (7) (1) (7)
                              try rw [show (1) + (7) + 1 + (7) = 16 by lib_nat] at h
                              try rw [show (1) + (7) + 1 = 9 by lib_nat] at h
                              try rw [show (1) + (7) = 8 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (9)))))) := by
                              have h := A2.mk K O x hT (5) (3) (7)
                              try rw [show (3) + (7) + 1 + (5) = 16 by lib_nat] at h
                              try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                              try rw [show (3) + (5) = 8 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9)))))) := by
                              have h := A2.mk K O x hT (5) (3) (9)
                              try rw [show (3) + (9) + 1 + (5) = 18 by lib_nat] at h
                              try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                              try rw [show (3) + (5) = 8 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (18))))) := A1.Dn K O x hD (3) (14) (3) (4) (5) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                              have h := A2.mk K O x hT (4) (4) (10)
                              try rw [show (4) + (10) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                              try rw [show (4) + (4) = 8 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (9)))))) := by
                              have h := A2.mk K O x hT (2) (6) (10)
                              try rw [show (6) + (10) + 1 + (2) = 19 by lib_nat] at h
                              try rw [show (6) + (10) + 1 = 17 by lib_nat] at h
                              try rw [show (6) + (2) = 8 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (1)) (hx (16))
                            have t7 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (2)) (hx (17))
                            have t8 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (4)) (hx (17))
                            have t9 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (20))) := O.mul_nonneg _ _ (hx (4)) (hx (19))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (9))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (9)))))) := by
                                have h := A2.mk K O x hT (7) (1) (8)
                                try rw [show (1) + (8) + 1 + (7) = 17 by lib_nat] at h
                                try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                                try rw [show (1) + (7) = 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9)))))) := by
                                have h := A2.mk K O x hT (5) (3) (8)
                                try rw [show (3) + (8) + 1 + (5) = 17 by lib_nat] at h
                                try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                try rw [show (3) + (5) = 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                                have h := A2.mk K O x hT (5) (3) (10)
                                try rw [show (3) + (10) + 1 + (5) = 19 by lib_nat] at h
                                try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                try rw [show (3) + (5) = 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (19))))) := A1.Dn K O x hD (3) (15) (3) (4) (5) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                                have h := A2.mk K O x hT (4) (4) (11)
                                try rw [show (4) + (11) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                try rw [show (4) + (4) = 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (9)))))) := by
                                have h := A2.mk K O x hT (2) (6) (11)
                                try rw [show (6) + (11) + 1 + (2) = 20 by lib_nat] at h
                                try rw [show (6) + (11) + 1 = 18 by lib_nat] at h
                                try rw [show (6) + (2) = 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (1)) (hx (17))
                              have t7 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (2)) (hx (18))
                              have t8 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (4)) (hx (18))
                              have t9 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (21))) := O.mul_nonneg _ _ (hx (4)) (hx (20))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (9))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (7) (1) (9)
                                  try rw [show (1) + (9) + 1 + (7) = 18 by lib_nat] at h
                                  try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                                  try rw [show (1) + (7) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (5) (3) (9)
                                  try rw [show (3) + (9) + 1 + (5) = 18 by lib_nat] at h
                                  try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                  try rw [show (3) + (5) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (5) (3) (11)
                                  try rw [show (3) + (11) + 1 + (5) = 20 by lib_nat] at h
                                  try rw [show (3) + (11) + 1 = 15 by lib_nat] at h
                                  try rw [show (3) + (5) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (20))))) := A1.Dn K O x hD (3) (16) (3) (4) (5) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (2) (6) (12)
                                  try rw [show (6) + (12) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                  try rw [show (6) + (2) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (1)) (hx (18))
                                have t6 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (20))) := O.mul_nonneg _ _ (hx (2)) (hx (19))
                                have t7 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (20))) := O.mul_nonneg _ _ (hx (4)) (hx (19))
                                have t8 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (8)) (hx (17))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (9))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (7) (1) (10)
                                    try rw [show (1) + (10) + 1 + (7) = 19 by lib_nat] at h
                                    try rw [show (1) + (10) + 1 = 12 by lib_nat] at h
                                    try rw [show (1) + (7) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (5) (3) (10)
                                    try rw [show (3) + (10) + 1 + (5) = 19 by lib_nat] at h
                                    try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                    try rw [show (3) + (5) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (5) (3) (12)
                                    try rw [show (3) + (12) + 1 + (5) = 21 by lib_nat] at h
                                    try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                    try rw [show (3) + (5) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (21))))) := A1.Dn K O x hD (3) (17) (3) (4) (5) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (4) (4) (13)
                                    try rw [show (4) + (13) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (4) + (13) + 1 = 18 by lib_nat] at h
                                    try rw [show (4) + (4) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (2) (6) (13)
                                    try rw [show (6) + (13) + 1 + (2) = 22 by lib_nat] at h
                                    try rw [show (6) + (13) + 1 = 20 by lib_nat] at h
                                    try rw [show (6) + (2) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (20))) := O.mul_nonneg _ _ (hx (1)) (hx (19))
                                  have t7 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (21))) := O.mul_nonneg _ _ (hx (2)) (hx (20))
                                  have t8 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (21))) := O.mul_nonneg _ _ (hx (4)) (hx (20))
                                  have t9 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (23))) := O.mul_nonneg _ _ (hx (4)) (hx (22))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) (by lib_ring)
                                | succ w =>
                                  rw [show 0 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 14)) (Zs K x (w + 16))) (Zs K x (w + 18))) (Zs K x (w + 20))) (Zs K x (w + 22))) (Zs K x (9))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 24))) (K.neg (K.mul (Zs K x (9)) (Zs K x (w + 22)))))) := by
                                    have h := A2.mk K O x hT (w + 15) (6) (1)
                                    try rw [show (6) + (1) + 1 + (w + 15) = w + 23 by lib_nat] at h
                                    try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
                                    try rw [show (6) + (w + 15) = w + 21 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (w + 14))) := O.mul_nonneg _ _ (hx (8)) (hx (w + 13))
                                  have t2 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (w + 16))) := O.mul_nonneg _ _ (hx (8)) (hx (w + 15))
                                  have t3 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (w + 18))) := O.mul_nonneg _ _ (hx (8)) (hx (w + 17))
                                  have t4 : O.le K.zero (K.mul (Zs K x (9)) (Zs K x (w + 20))) := O.mul_nonneg _ _ (hx (8)) (hx (w + 19))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (11))) (K.neg (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (10))))))
          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (11))) (K.neg (K.mul (Zs K x (5)) (Zs K x (10)))))) := by
            have h := A2.mk K O x hT (6) (3) (0)
            try rw [show (3) + (0) + 1 + (6) = 10 by lib_nat] at h
            try rw [show (3) + (0) + 1 = 4 by lib_nat] at h
            try rw [show (3) + (6) = 9 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (12))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
            have h := A2.mk K O x hT (3) (6) (1)
            try rw [show (6) + (1) + 1 + (3) = 11 by lib_nat] at h
            try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
            try rw [show (6) + (3) = 9 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (11))))) := A1.Dn K O x hD (6) (4) (6) (7) (8) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          have t3 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (3)) (hx (10))
          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (12))) (K.neg (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (10))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (13))) (K.neg (K.mul (Zs K x (6)) (Zs K x (10)))))) := by
              have h := A2.mk K O x hT (7) (2) (2)
              try rw [show (2) + (2) + 1 + (7) = 12 by lib_nat] at h
              try rw [show (2) + (2) + 1 = 5 by lib_nat] at h
              try rw [show (2) + (7) = 9 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (12))))) := A1.Dn K O x hD (2) (9) (2) (3) (4) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (11))))) := A1.Dn K O x hD (3) (7) (3) (4) (5) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (12))) (K.neg (K.mul (Zs K x (8)) (Zs K x (10)))))) := by
              have h := A2.mk K O x hT (4) (5) (1)
              try rw [show (5) + (1) + 1 + (4) = 11 by lib_nat] at h
              try rw [show (5) + (1) + 1 = 7 by lib_nat] at h
              try rw [show (5) + (4) = 9 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (12))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10)))))) := by
              have h := A2.mk K O x hT (2) (7) (1)
              try rw [show (7) + (1) + 1 + (2) = 11 by lib_nat] at h
              try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
              try rw [show (7) + (2) = 9 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (1)) (hx (11))
            have t6 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (4)) (hx (10))
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (13))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (10))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (12))) (K.neg (K.mul (Zs K x (10)) (Zs K x (3)))))) := by
                have h := A2.mk K O x hT (2) (0) (8)
                try rw [show (0) + (8) + 1 + (2) = 11 by lib_nat] at h
                try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                try rw [show (0) + (2) = 2 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (5)))))) := by
                have h := A2.mk K O x hT (4) (0) (8)
                try rw [show (0) + (8) + 1 + (4) = 13 by lib_nat] at h
                try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                try rw [show (0) + (4) = 4 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (13))))) := A1.Dn K O x hD (0) (12) (0) (1) (2) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (12))) (K.neg (K.mul (Zs K x (7)) (Zs K x (10)))))) := by
                have h := A2.mk K O x hT (5) (4) (1)
                try rw [show (4) + (1) + 1 + (5) = 11 by lib_nat] at h
                try rw [show (4) + (1) + 1 = 6 by lib_nat] at h
                try rw [show (4) + (5) = 9 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (13))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
                have h := A2.mk K O x hT (4) (5) (2)
                try rw [show (5) + (2) + 1 + (4) = 12 by lib_nat] at h
                try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                try rw [show (5) + (4) = 9 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (3) (7) (1)
                try rw [show (7) + (1) + 1 + (3) = 12 by lib_nat] at h
                try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                try rw [show (7) + (3) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (1)) (hx (12))
              have t7 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (4)) (hx (11))
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (14))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (10))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT (3) (0) (8)
                  try rw [show (0) + (8) + 1 + (3) = 12 by lib_nat] at h
                  try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                  try rw [show (0) + (3) = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (6)))))) := by
                  have h := A2.mk K O x hT (5) (0) (8)
                  try rw [show (0) + (8) + 1 + (5) = 14 by lib_nat] at h
                  try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                  try rw [show (0) + (5) = 5 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (14))))) := A1.Dn K O x hD (0) (13) (0) (1) (2) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10)))))) := by
                  have h := A2.mk K O x hT (4) (5) (3)
                  try rw [show (5) + (3) + 1 + (4) = 13 by lib_nat] at h
                  try rw [show (5) + (3) + 1 = 9 by lib_nat] at h
                  try rw [show (5) + (4) = 9 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (11))) (K.neg (K.mul (Zs K x (8)) (Zs K x (10)))))) := by
                  have h := A2.mk K O x hT (3) (6) (0)
                  try rw [show (6) + (0) + 1 + (3) = 10 by lib_nat] at h
                  try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                  try rw [show (6) + (3) = 9 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (4) (7) (1)
                  try rw [show (7) + (1) + 1 + (4) = 13 by lib_nat] at h
                  try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                  try rw [show (7) + (4) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (1)) (hx (13))
                have t7 : O.le K.zero (K.mul (Zs K x (7)) (Zs K x (11))) := O.mul_nonneg _ _ (hx (6)) (hx (10))
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (15))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (10))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (5)))))) := by
                    have h := A2.mk K O x hT (4) (0) (8)
                    try rw [show (0) + (8) + 1 + (4) = 13 by lib_nat] at h
                    try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                    try rw [show (0) + (4) = 4 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (7)))))) := by
                    have h := A2.mk K O x hT (6) (0) (8)
                    try rw [show (0) + (8) + 1 + (6) = 15 by lib_nat] at h
                    try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                    try rw [show (0) + (6) = 6 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (15))))) := A1.Dn K O x hD (0) (14) (0) (1) (2) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
                    have h := A2.mk K O x hT (6) (3) (4)
                    try rw [show (3) + (4) + 1 + (6) = 14 by lib_nat] at h
                    try rw [show (3) + (4) + 1 = 8 by lib_nat] at h
                    try rw [show (3) + (6) = 9 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                    have h := A2.mk K O x hT (5) (5) (3)
                    try rw [show (5) + (3) + 1 + (5) = 14 by lib_nat] at h
                    try rw [show (5) + (3) + 1 = 9 by lib_nat] at h
                    try rw [show (5) + (5) = 10 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (5) (7) (1)
                    try rw [show (7) + (1) + 1 + (5) = 14 by lib_nat] at h
                    try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                    try rw [show (7) + (5) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (1)) (hx (14))
                  have t7 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (3)) (hx (14))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (16))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (10))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (5) (0) (8)
                      try rw [show (0) + (8) + 1 + (5) = 14 by lib_nat] at h
                      try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                      try rw [show (0) + (5) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (8)))))) := by
                      have h := A2.mk K O x hT (7) (0) (8)
                      try rw [show (0) + (8) + 1 + (7) = 16 by lib_nat] at h
                      try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                      try rw [show (0) + (7) = 7 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (16))))) := A1.Dn K O x hD (0) (15) (0) (1) (2) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                      have h := A2.mk K O x hT (6) (5) (3)
                      try rw [show (5) + (3) + 1 + (6) = 15 by lib_nat] at h
                      try rw [show (5) + (3) + 1 = 9 by lib_nat] at h
                      try rw [show (5) + (6) = 11 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (12))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10)))))) := by
                      have h := A2.mk K O x hT (2) (7) (1)
                      try rw [show (7) + (1) + 1 + (2) = 11 by lib_nat] at h
                      try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                      try rw [show (7) + (2) = 9 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (6) (7) (1)
                      try rw [show (7) + (1) + 1 + (6) = 15 by lib_nat] at h
                      try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                      try rw [show (7) + (6) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t6 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (1)) (hx (15))
                    have t7 : O.le K.zero (K.mul (Zs K x (8)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (7)) (hx (11))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (17))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (10))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (6) (0) (8)
                        try rw [show (0) + (8) + 1 + (6) = 15 by lib_nat] at h
                        try rw [show (0) + (8) + 1 = 9 by lib_nat] at h
                        try rw [show (0) + (6) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
                        have h := A2.mk K O x hT (7) (2) (5)
                        try rw [show (2) + (5) + 1 + (7) = 15 by lib_nat] at h
                        try rw [show (2) + (5) + 1 = 8 by lib_nat] at h
                        try rw [show (2) + (7) = 9 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                        have h := A2.mk K O x hT (6) (4) (4)
                        try rw [show (4) + (4) + 1 + (6) = 15 by lib_nat] at h
                        try rw [show (4) + (4) + 1 = 9 by lib_nat] at h
                        try rw [show (4) + (6) = 10 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (13)))))) := by
                        have h := A2.mk K O x hT (7) (5) (3)
                        try rw [show (5) + (3) + 1 + (7) = 16 by lib_nat] at h
                        try rw [show (5) + (3) + 1 = 9 by lib_nat] at h
                        try rw [show (5) + (7) = 12 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (7) (7) (1)
                        try rw [show (7) + (1) + 1 + (7) = 16 by lib_nat] at h
                        try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                        try rw [show (7) + (7) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t5 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (0)) (hx (15))
                      have t6 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (2)) (hx (15))
                      have t7 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (4)) (hx (15))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (18))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (10))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (13))) (K.neg (K.mul (Zs K x (8)) (Zs K x (10)))))) := by
                          have h := A2.mk K O x hT (5) (4) (2)
                          try rw [show (4) + (2) + 1 + (5) = 12 by lib_nat] at h
                          try rw [show (4) + (2) + 1 = 7 by lib_nat] at h
                          try rw [show (4) + (5) = 9 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10)))))) := by
                          have h := A2.mk K O x hT (5) (4) (4)
                          try rw [show (4) + (4) + 1 + (5) = 14 by lib_nat] at h
                          try rw [show (4) + (4) + 1 = 9 by lib_nat] at h
                          try rw [show (4) + (5) = 9 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                          have h := A2.mk K O x hT (7) (4) (4)
                          try rw [show (4) + (4) + 1 + (7) = 16 by lib_nat] at h
                          try rw [show (4) + (4) + 1 = 9 by lib_nat] at h
                          try rw [show (4) + (7) = 11 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (14))))) := A1.Dn K O x hD (4) (9) (4) (5) (6) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                          have h := A2.mk K O x hT (4) (5) (7)
                          try rw [show (5) + (7) + 1 + (4) = 17 by lib_nat] at h
                          try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                          try rw [show (5) + (4) = 9 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                          have h := A2.mk K O x hT (2) (7) (7)
                          try rw [show (7) + (7) + 1 + (2) = 17 by lib_nat] at h
                          try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                          try rw [show (7) + (2) = 9 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t6 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (3)) (hx (13))
                        have t7 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (4)) (hx (16))
                        have t8 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (5)) (hx (13))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (10))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (8)))))) := by
                            have h := A2.mk K O x hT (7) (0) (9)
                            try rw [show (0) + (9) + 1 + (7) = 17 by lib_nat] at h
                            try rw [show (0) + (9) + 1 = 10 by lib_nat] at h
                            try rw [show (0) + (7) = 7 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (3)))))) := by
                            have h := A2.mk K O x hT (2) (0) (16)
                            try rw [show (0) + (16) + 1 + (2) = 19 by lib_nat] at h
                            try rw [show (0) + (16) + 1 = 17 by lib_nat] at h
                            try rw [show (0) + (2) = 2 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (19))))) := A1.Dn K O x hD (0) (18) (0) (1) (2) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (10)))))) := by
                            have h := A2.mk K O x hT (7) (2) (7)
                            try rw [show (2) + (7) + 1 + (7) = 17 by lib_nat] at h
                            try rw [show (2) + (7) + 1 = 10 by lib_nat] at h
                            try rw [show (2) + (7) = 9 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (7) (3) (7)
                            try rw [show (3) + (7) + 1 + (7) = 18 by lib_nat] at h
                            try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                            try rw [show (3) + (7) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                            have h := A2.mk K O x hT (4) (5) (8)
                            try rw [show (5) + (8) + 1 + (4) = 18 by lib_nat] at h
                            try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                            try rw [show (5) + (4) = 9 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                            have h := A2.mk K O x hT (2) (7) (8)
                            try rw [show (7) + (8) + 1 + (2) = 18 by lib_nat] at h
                            try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                            try rw [show (7) + (2) = 9 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t7 : O.le K.zero (K.add (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (11))))) := A1.Dn K O x hD (8) (2) (8) (9) (10) (10) (11) (12) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t8 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (12))))) := A1.Dn K O x hD (9) (2) (9) (10) (11) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t9 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (1)) (hx (18))
                          have t10 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (3)) (hx (18))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) t9) t10) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (10))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (3)))))) := by
                              have h := A2.mk K O x hT (2) (0) (15)
                              try rw [show (0) + (15) + 1 + (2) = 18 by lib_nat] at h
                              try rw [show (0) + (15) + 1 = 16 by lib_nat] at h
                              try rw [show (0) + (2) = 2 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (7) (2) (6)
                              try rw [show (2) + (6) + 1 + (7) = 16 by lib_nat] at h
                              try rw [show (2) + (6) + 1 = 9 by lib_nat] at h
                              try rw [show (2) + (7) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                              have h := A2.mk K O x hT (7) (4) (4)
                              try rw [show (4) + (4) + 1 + (7) = 16 by lib_nat] at h
                              try rw [show (4) + (4) + 1 = 9 by lib_nat] at h
                              try rw [show (4) + (7) = 11 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (5) (4) (8)
                              try rw [show (4) + (8) + 1 + (5) = 18 by lib_nat] at h
                              try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                              try rw [show (4) + (5) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (4) (5) (9)
                              try rw [show (5) + (9) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                              try rw [show (5) + (4) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (2) (7) (9)
                              try rw [show (7) + (9) + 1 + (2) = 19 by lib_nat] at h
                              try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                              try rw [show (7) + (2) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t6 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (0)) (hx (18))
                            have t7 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (4)) (hx (16))
                            have t8 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (4)) (hx (18))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (10))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (10)))))) := by
                                have h := A2.mk K O x hT (7) (2) (7)
                                try rw [show (2) + (7) + 1 + (7) = 17 by lib_nat] at h
                                try rw [show (2) + (7) + 1 = 10 by lib_nat] at h
                                try rw [show (2) + (7) = 9 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (10)))))) := by
                                have h := A2.mk K O x hT (7) (2) (9)
                                try rw [show (2) + (9) + 1 + (7) = 19 by lib_nat] at h
                                try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                                try rw [show (2) + (7) = 9 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                have h := A2.mk K O x hT (4) (5) (10)
                                try rw [show (5) + (10) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                try rw [show (5) + (4) = 9 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10)))))) := by
                                have h := A2.mk K O x hT (2) (7) (10)
                                try rw [show (7) + (10) + 1 + (2) = 20 by lib_nat] at h
                                try rw [show (7) + (10) + 1 = 18 by lib_nat] at h
                                try rw [show (7) + (2) = 9 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (2)) (hx (17))
                              have t5 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (20))) := O.mul_nonneg _ _ (hx (2)) (hx (19))
                              have t6 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (9)) (hx (14))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (10))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (10)))))) := by
                                  have h := A2.mk K O x hT (7) (2) (8)
                                  try rw [show (2) + (8) + 1 + (7) = 18 by lib_nat] at h
                                  try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                                  try rw [show (2) + (7) = 9 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                                  have h := A2.mk K O x hT (7) (2) (10)
                                  try rw [show (2) + (10) + 1 + (7) = 20 by lib_nat] at h
                                  try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                  try rw [show (2) + (7) = 9 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                                  have h := A2.mk K O x hT (4) (5) (9)
                                  try rw [show (5) + (9) + 1 + (4) = 19 by lib_nat] at h
                                  try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                  try rw [show (5) + (4) = 9 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                                  have h := A2.mk K O x hT (4) (5) (11)
                                  try rw [show (5) + (11) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                  try rw [show (5) + (4) = 9 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (10)))))) := by
                                  have h := A2.mk K O x hT (2) (7) (11)
                                  try rw [show (7) + (11) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (7) + (11) + 1 = 19 by lib_nat] at h
                                  try rw [show (7) + (2) = 9 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (2)) (hx (18))
                                have t6 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (21))) := O.mul_nonneg _ _ (hx (2)) (hx (20))
                                have t7 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (20))) := O.mul_nonneg _ _ (hx (5)) (hx (19))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (10))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (3)))))) := by
                                    have h := A2.mk K O x hT (2) (0) (18)
                                    try rw [show (0) + (18) + 1 + (2) = 21 by lib_nat] at h
                                    try rw [show (0) + (18) + 1 = 19 by lib_nat] at h
                                    try rw [show (0) + (2) = 2 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (7) (2) (9)
                                    try rw [show (2) + (9) + 1 + (7) = 19 by lib_nat] at h
                                    try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                                    try rw [show (2) + (7) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (7) (2) (11)
                                    try rw [show (2) + (11) + 1 + (7) = 21 by lib_nat] at h
                                    try rw [show (2) + (11) + 1 = 14 by lib_nat] at h
                                    try rw [show (2) + (7) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (5) (4) (11)
                                    try rw [show (4) + (11) + 1 + (5) = 21 by lib_nat] at h
                                    try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                    try rw [show (4) + (5) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (4) (5) (12)
                                    try rw [show (5) + (12) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                    try rw [show (5) + (4) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (2) (7) (12)
                                    try rw [show (7) + (12) + 1 + (2) = 22 by lib_nat] at h
                                    try rw [show (7) + (12) + 1 = 20 by lib_nat] at h
                                    try rw [show (7) + (2) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (22))) := O.mul_nonneg _ _ (hx (0)) (hx (21))
                                  have t7 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (22))) := O.mul_nonneg _ _ (hx (2)) (hx (21))
                                  have t8 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (22))) := O.mul_nonneg _ _ (hx (4)) (hx (21))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (10))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (3)))))) := by
                                      have h := A2.mk K O x hT (2) (0) (19)
                                      try rw [show (0) + (19) + 1 + (2) = 22 by lib_nat] at h
                                      try rw [show (0) + (19) + 1 = 20 by lib_nat] at h
                                      try rw [show (0) + (2) = 2 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (7) (2) (10)
                                      try rw [show (2) + (10) + 1 + (7) = 20 by lib_nat] at h
                                      try rw [show (2) + (10) + 1 = 13 by lib_nat] at h
                                      try rw [show (2) + (7) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (5) (4) (10)
                                      try rw [show (4) + (10) + 1 + (5) = 20 by lib_nat] at h
                                      try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                      try rw [show (4) + (5) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (5) (4) (12)
                                      try rw [show (4) + (12) + 1 + (5) = 22 by lib_nat] at h
                                      try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                      try rw [show (4) + (5) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (4) (5) (13)
                                      try rw [show (5) + (13) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (5) + (13) + 1 = 19 by lib_nat] at h
                                      try rw [show (5) + (4) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (2) (7) (13)
                                      try rw [show (7) + (13) + 1 + (2) = 23 by lib_nat] at h
                                      try rw [show (7) + (13) + 1 = 21 by lib_nat] at h
                                      try rw [show (7) + (2) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (23))) := O.mul_nonneg _ _ (hx (0)) (hx (22))
                                    have t7 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (21))) := O.mul_nonneg _ _ (hx (4)) (hx (20))
                                    have t8 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (23))) := O.mul_nonneg _ _ (hx (4)) (hx (22))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                                  | succ w =>
                                    rw [show 0 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (w + 25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 15)) (Zs K x (w + 17))) (Zs K x (w + 19))) (Zs K x (w + 21))) (Zs K x (w + 23))) (Zs K x (10))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 25))) (K.neg (K.mul (Zs K x (10)) (Zs K x (w + 21)))))) := by
                                      have h := A2.mk K O x hT (w + 15) (5) (3)
                                      try rw [show (5) + (3) + 1 + (w + 15) = w + 24 by lib_nat] at h
                                      try rw [show (5) + (3) + 1 = 9 by lib_nat] at h
                                      try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (w + 25))) (K.neg (K.mul (Zs K x (10)) (Zs K x (w + 23)))))) := by
                                      have h := A2.mk K O x hT (w + 15) (7) (1)
                                      try rw [show (7) + (1) + 1 + (w + 15) = w + 24 by lib_nat] at h
                                      try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                                      try rw [show (7) + (w + 15) = w + 22 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (w + 15))) := O.mul_nonneg _ _ (hx (9)) (hx (w + 14))
                                    have t3 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (w + 17))) := O.mul_nonneg _ _ (hx (9)) (hx (w + 16))
                                    have t4 : O.le K.zero (K.mul (Zs K x (10)) (Zs K x (w + 19))) := O.mul_nonneg _ _ (hx (9)) (hx (w + 18))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (12))) (K.neg (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (11))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (13))) (K.neg (K.mul (Zs K x (6)) (Zs K x (11)))))) := by
              have h := A2.mk K O x hT (7) (3) (1)
              try rw [show (3) + (1) + 1 + (7) = 12 by lib_nat] at h
              try rw [show (3) + (1) + 1 = 5 by lib_nat] at h
              try rw [show (3) + (7) = 10 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (12))))) := A1.Dn K O x hD (3) (8) (3) (4) (5) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
              have h := A2.mk K O x hT (3) (7) (1)
              try rw [show (7) + (1) + 1 + (3) = 12 by lib_nat] at h
              try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
              try rw [show (7) + (3) = 10 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (12))))) := A1.Dn K O x hD (7) (4) (7) (8) (9) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t4 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (2)) (hx (11))
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (13))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (11))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (3)))))) := by
                have h := A2.mk K O x hT (1) (1) (8)
                try rw [show (1) + (8) + 1 + (1) = 11 by lib_nat] at h
                try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                try rw [show (1) + (1) = 2 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (12))) (K.neg (K.mul (Zs K x (5)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (7) (3) (0)
                try rw [show (3) + (0) + 1 + (7) = 11 by lib_nat] at h
                try rw [show (3) + (0) + 1 = 4 by lib_nat] at h
                try rw [show (3) + (7) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (13))) (K.neg (K.mul (Zs K x (7)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (6) (4) (1)
                try rw [show (4) + (1) + 1 + (6) = 12 by lib_nat] at h
                try rw [show (4) + (1) + 1 = 6 by lib_nat] at h
                try rw [show (4) + (6) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (13))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (4) (6) (1)
                try rw [show (6) + (1) + 1 + (4) = 12 by lib_nat] at h
                try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
                try rw [show (6) + (4) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (13))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (2) (8) (1)
                try rw [show (8) + (1) + 1 + (2) = 12 by lib_nat] at h
                try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                try rw [show (8) + (2) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (1)) (hx (11))
              have t6 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (3)) (hx (11))
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (14))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (11))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (6)))))) := by
                  have h := A2.mk K O x hT (4) (1) (8)
                  try rw [show (1) + (8) + 1 + (4) = 14 by lib_nat] at h
                  try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                  try rw [show (1) + (4) = 5 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (14))))) := A1.Dn K O x hD (1) (12) (1) (2) (3) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (13))))) := A1.Dn K O x hD (2) (10) (2) (3) (4) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (12))))) := A1.Dn K O x hD (3) (8) (3) (4) (5) (11) (12) (13) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (14))) (K.neg (K.mul (Zs K x (8)) (Zs K x (11)))))) := by
                  have h := A2.mk K O x hT (6) (4) (2)
                  try rw [show (4) + (2) + 1 + (6) = 13 by lib_nat] at h
                  try rw [show (4) + (2) + 1 = 7 by lib_nat] at h
                  try rw [show (4) + (6) = 10 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                  have h := A2.mk K O x hT (4) (6) (2)
                  try rw [show (6) + (2) + 1 + (4) = 13 by lib_nat] at h
                  try rw [show (6) + (2) + 1 = 9 by lib_nat] at h
                  try rw [show (6) + (4) = 10 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (3) (8) (1)
                  try rw [show (8) + (1) + 1 + (3) = 13 by lib_nat] at h
                  try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                  try rw [show (8) + (3) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t7 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (0)) (hx (13))
                have t8 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (12))) := O.mul_nonneg _ _ (hx (4)) (hx (11))
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (15))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (11))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (7)))))) := by
                    have h := A2.mk K O x hT (5) (1) (8)
                    try rw [show (1) + (8) + 1 + (5) = 15 by lib_nat] at h
                    try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                    try rw [show (1) + (5) = 6 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (15))))) := A1.Dn K O x hD (1) (13) (1) (2) (3) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (13))) (K.neg (K.mul (Zs K x (11)) (Zs K x (5)))))) := by
                    have h := A2.mk K O x hT (2) (2) (7)
                    try rw [show (2) + (7) + 1 + (2) = 12 by lib_nat] at h
                    try rw [show (2) + (7) + 1 = 10 by lib_nat] at h
                    try rw [show (2) + (2) = 4 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (14))))) := A1.Dn K O x hD (2) (11) (2) (3) (4) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                    have h := A2.mk K O x hT (6) (4) (3)
                    try rw [show (4) + (3) + 1 + (6) = 14 by lib_nat] at h
                    try rw [show (4) + (3) + 1 = 8 by lib_nat] at h
                    try rw [show (4) + (6) = 10 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                    have h := A2.mk K O x hT (4) (6) (3)
                    try rw [show (6) + (3) + 1 + (4) = 14 by lib_nat] at h
                    try rw [show (6) + (3) + 1 = 10 by lib_nat] at h
                    try rw [show (6) + (4) = 10 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (4) (8) (1)
                    try rw [show (8) + (1) + 1 + (4) = 14 by lib_nat] at h
                    try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                    try rw [show (8) + (4) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t7 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (0)) (hx (14))
                  have t8 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (3)) (hx (13))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (16))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (11))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (4) (1) (8)
                      try rw [show (1) + (8) + 1 + (4) = 14 by lib_nat] at h
                      try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                      try rw [show (1) + (4) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (8)))))) := by
                      have h := A2.mk K O x hT (6) (1) (8)
                      try rw [show (1) + (8) + 1 + (6) = 16 by lib_nat] at h
                      try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                      try rw [show (1) + (6) = 7 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (16))))) := A1.Dn K O x hD (1) (14) (1) (2) (3) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                      have h := A2.mk K O x hT (6) (4) (4)
                      try rw [show (4) + (4) + 1 + (6) = 15 by lib_nat] at h
                      try rw [show (4) + (4) + 1 = 9 by lib_nat] at h
                      try rw [show (4) + (6) = 10 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                      have h := A2.mk K O x hT (5) (6) (3)
                      try rw [show (6) + (3) + 1 + (5) = 15 by lib_nat] at h
                      try rw [show (6) + (3) + 1 = 10 by lib_nat] at h
                      try rw [show (6) + (5) = 11 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (5) (8) (1)
                      try rw [show (8) + (1) + 1 + (5) = 15 by lib_nat] at h
                      try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                      try rw [show (8) + (5) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t6 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (0)) (hx (15))
                    have t7 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (2)) (hx (15))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (17))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (11))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (5) (1) (8)
                        try rw [show (1) + (8) + 1 + (5) = 15 by lib_nat] at h
                        try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                        try rw [show (1) + (5) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (9)))))) := by
                        have h := A2.mk K O x hT (7) (1) (8)
                        try rw [show (1) + (8) + 1 + (7) = 17 by lib_nat] at h
                        try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                        try rw [show (1) + (7) = 8 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (17))))) := A1.Dn K O x hD (1) (15) (1) (2) (3) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                        have h := A2.mk K O x hT (6) (4) (5)
                        try rw [show (4) + (5) + 1 + (6) = 16 by lib_nat] at h
                        try rw [show (4) + (5) + 1 = 10 by lib_nat] at h
                        try rw [show (4) + (6) = 10 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                        have h := A2.mk K O x hT (6) (6) (3)
                        try rw [show (6) + (3) + 1 + (6) = 16 by lib_nat] at h
                        try rw [show (6) + (3) + 1 = 10 by lib_nat] at h
                        try rw [show (6) + (6) = 12 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (6) (8) (1)
                        try rw [show (8) + (1) + 1 + (6) = 16 by lib_nat] at h
                        try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                        try rw [show (8) + (6) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t6 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (0)) (hx (16))
                      have t7 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (2)) (hx (16))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (18))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (11))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (6) (1) (8)
                          try rw [show (1) + (8) + 1 + (6) = 16 by lib_nat] at h
                          try rw [show (1) + (8) + 1 = 10 by lib_nat] at h
                          try rw [show (1) + (6) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                          have h := A2.mk K O x hT (7) (4) (5)
                          try rw [show (4) + (5) + 1 + (7) = 17 by lib_nat] at h
                          try rw [show (4) + (5) + 1 = 10 by lib_nat] at h
                          try rw [show (4) + (7) = 11 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                          have h := A2.mk K O x hT (5) (5) (3)
                          try rw [show (5) + (3) + 1 + (5) = 14 by lib_nat] at h
                          try rw [show (5) + (3) + 1 = 9 by lib_nat] at h
                          try rw [show (5) + (5) = 10 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (14)))))) := by
                          have h := A2.mk K O x hT (7) (6) (3)
                          try rw [show (6) + (3) + 1 + (7) = 17 by lib_nat] at h
                          try rw [show (6) + (3) + 1 = 10 by lib_nat] at h
                          try rw [show (6) + (7) = 13 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (7) (8) (1)
                          try rw [show (8) + (1) + 1 + (7) = 17 by lib_nat] at h
                          try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                          try rw [show (8) + (7) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (1)) (hx (16))
                        have t6 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (5)) (hx (14))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (11))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (7) (3) (6)
                            try rw [show (3) + (6) + 1 + (7) = 17 by lib_nat] at h
                            try rw [show (3) + (6) + 1 = 10 by lib_nat] at h
                            try rw [show (3) + (7) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (6) (4) (3)
                            try rw [show (4) + (3) + 1 + (6) = 14 by lib_nat] at h
                            try rw [show (4) + (3) + 1 = 8 by lib_nat] at h
                            try rw [show (4) + (6) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (6) (4) (7)
                            try rw [show (4) + (7) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                            try rw [show (4) + (6) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (4) (6) (7)
                            try rw [show (6) + (7) + 1 + (4) = 18 by lib_nat] at h
                            try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                            try rw [show (6) + (4) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (2) (8) (7)
                            try rw [show (8) + (7) + 1 + (2) = 18 by lib_nat] at h
                            try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                            try rw [show (8) + (2) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t5 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (3)) (hx (17))
                          have t6 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (4)) (hx (14))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (11))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (3)))))) := by
                              have h := A2.mk K O x hT (1) (1) (15)
                              try rw [show (1) + (15) + 1 + (1) = 18 by lib_nat] at h
                              try rw [show (1) + (15) + 1 = 17 by lib_nat] at h
                              try rw [show (1) + (1) = 2 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (7) (3) (5)
                              try rw [show (3) + (5) + 1 + (7) = 16 by lib_nat] at h
                              try rw [show (3) + (5) + 1 = 9 by lib_nat] at h
                              try rw [show (3) + (7) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (7) (3) (7)
                              try rw [show (3) + (7) + 1 + (7) = 18 by lib_nat] at h
                              try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                              try rw [show (3) + (7) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (18))))) := A1.Dn K O x hD (3) (14) (3) (4) (5) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (6) (4) (8)
                              try rw [show (4) + (8) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                              try rw [show (4) + (6) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (4) (6) (8)
                              try rw [show (6) + (8) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                              try rw [show (6) + (4) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (2) (8) (8)
                              try rw [show (8) + (8) + 1 + (2) = 19 by lib_nat] at h
                              try rw [show (8) + (8) + 1 = 17 by lib_nat] at h
                              try rw [show (8) + (2) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t7 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (1)) (hx (18))
                            have t8 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (4)) (hx (17))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (11))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (7) (3) (6)
                                try rw [show (3) + (6) + 1 + (7) = 17 by lib_nat] at h
                                try rw [show (3) + (6) + 1 = 10 by lib_nat] at h
                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (7) (3) (8)
                                try rw [show (3) + (8) + 1 + (7) = 19 by lib_nat] at h
                                try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (6) (4) (9)
                                try rw [show (4) + (9) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                try rw [show (4) + (6) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (4) (6) (9)
                                try rw [show (6) + (9) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                try rw [show (6) + (4) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (2) (8) (9)
                                try rw [show (8) + (9) + 1 + (2) = 20 by lib_nat] at h
                                try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                try rw [show (8) + (2) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t5 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (3)) (hx (17))
                              have t6 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (20))) := O.mul_nonneg _ _ (hx (3)) (hx (19))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (11))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                                  have h := A2.mk K O x hT (7) (3) (9)
                                  try rw [show (3) + (9) + 1 + (7) = 20 by lib_nat] at h
                                  try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                  try rw [show (3) + (7) = 10 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (20))))) := A1.Dn K O x hD (3) (16) (3) (4) (5) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (5)
                                  try rw [show (4) + (5) + 1 + (7) = 17 by lib_nat] at h
                                  try rw [show (4) + (5) + 1 = 10 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                                  have h := A2.mk K O x hT (6) (4) (10)
                                  try rw [show (4) + (10) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                  try rw [show (4) + (6) = 10 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (19))))) := A1.Dn K O x hD (4) (14) (4) (5) (6) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                  have h := A2.mk K O x hT (4) (6) (10)
                                  try rw [show (6) + (10) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (6) + (10) + 1 = 17 by lib_nat] at h
                                  try rw [show (6) + (4) = 10 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (11)))))) := by
                                  have h := A2.mk K O x hT (2) (8) (10)
                                  try rw [show (8) + (10) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (8) + (10) + 1 = 19 by lib_nat] at h
                                  try rw [show (8) + (2) = 10 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t7 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (20))) := O.mul_nonneg _ _ (hx (2)) (hx (19))
                                have t8 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (5)) (hx (18))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) t8) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (11))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (11)))))) := by
                                    have h := A2.mk K O x hT (7) (3) (8)
                                    try rw [show (3) + (8) + 1 + (7) = 19 by lib_nat] at h
                                    try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                    try rw [show (3) + (7) = 10 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                    have h := A2.mk K O x hT (7) (3) (10)
                                    try rw [show (3) + (10) + 1 + (7) = 21 by lib_nat] at h
                                    try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                    try rw [show (3) + (7) = 10 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (21))))) := A1.Dn K O x hD (3) (17) (3) (4) (5) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                    have h := A2.mk K O x hT (6) (4) (11)
                                    try rw [show (4) + (11) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                    try rw [show (4) + (6) = 10 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                    have h := A2.mk K O x hT (4) (6) (11)
                                    try rw [show (6) + (11) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (6) + (11) + 1 = 18 by lib_nat] at h
                                    try rw [show (6) + (4) = 10 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (11)))))) := by
                                    have h := A2.mk K O x hT (2) (8) (11)
                                    try rw [show (8) + (11) + 1 + (2) = 22 by lib_nat] at h
                                    try rw [show (8) + (11) + 1 = 20 by lib_nat] at h
                                    try rw [show (8) + (2) = 10 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (21))) := O.mul_nonneg _ _ (hx (2)) (hx (20))
                                  have t7 : O.le K.zero (K.mul (Zs K x (5)) (Zs K x (21))) := O.mul_nonneg _ _ (hx (4)) (hx (20))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (11))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (24))) (K.neg (K.mul (Zs K x (21)) (Zs K x (4)))))) := by
                                      have h := A2.mk K O x hT (3) (0) (19)
                                      try rw [show (0) + (19) + 1 + (3) = 23 by lib_nat] at h
                                      try rw [show (0) + (19) + 1 = 20 by lib_nat] at h
                                      try rw [show (0) + (3) = 3 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (7) (3) (9)
                                      try rw [show (3) + (9) + 1 + (7) = 20 by lib_nat] at h
                                      try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                      try rw [show (3) + (7) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (6) (4) (12)
                                      try rw [show (4) + (12) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                      try rw [show (4) + (6) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (5) (5) (9)
                                      try rw [show (5) + (9) + 1 + (5) = 20 by lib_nat] at h
                                      try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                      try rw [show (5) + (5) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (4) (6) (12)
                                      try rw [show (6) + (12) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                      try rw [show (6) + (4) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (2) (8) (12)
                                      try rw [show (8) + (12) + 1 + (2) = 23 by lib_nat] at h
                                      try rw [show (8) + (12) + 1 = 21 by lib_nat] at h
                                      try rw [show (8) + (2) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (24))) := O.mul_nonneg _ _ (hx (0)) (hx (23))
                                    have t7 : O.le K.zero (K.mul (Zs K x (6)) (Zs K x (21))) := O.mul_nonneg _ _ (hx (5)) (hx (20))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (11))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (7) (3) (10)
                                        try rw [show (3) + (10) + 1 + (7) = 21 by lib_nat] at h
                                        try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                        try rw [show (3) + (7) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (7) (3) (12)
                                        try rw [show (3) + (12) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (3) + (12) + 1 = 16 by lib_nat] at h
                                        try rw [show (3) + (7) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (6) (4) (13)
                                        try rw [show (4) + (13) + 1 + (6) = 24 by lib_nat] at h
                                        try rw [show (4) + (13) + 1 = 18 by lib_nat] at h
                                        try rw [show (4) + (6) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (25))) (K.neg (K.mul (Zs K x (21)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (4) (6) (13)
                                        try rw [show (6) + (13) + 1 + (4) = 24 by lib_nat] at h
                                        try rw [show (6) + (13) + 1 = 20 by lib_nat] at h
                                        try rw [show (6) + (4) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (2) (8) (13)
                                        try rw [show (8) + (13) + 1 + (2) = 24 by lib_nat] at h
                                        try rw [show (8) + (13) + 1 = 22 by lib_nat] at h
                                        try rw [show (8) + (2) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (22))) := O.mul_nonneg _ _ (hx (3)) (hx (21))
                                      have t6 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (24))) := O.mul_nonneg _ _ (hx (3)) (hx (23))
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (w + 26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 16)) (Zs K x (w + 18))) (Zs K x (w + 20))) (Zs K x (w + 22))) (Zs K x (w + 24))) (Zs K x (11))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (11)) (Zs K x (w + 20)))))) := by
                                        have h := A2.mk K O x hT (w + 15) (4) (5)
                                        try rw [show (4) + (5) + 1 + (w + 15) = w + 25 by lib_nat] at h
                                        try rw [show (4) + (5) + 1 = 10 by lib_nat] at h
                                        try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (11)) (Zs K x (w + 22)))))) := by
                                        have h := A2.mk K O x hT (w + 15) (6) (3)
                                        try rw [show (6) + (3) + 1 + (w + 15) = w + 25 by lib_nat] at h
                                        try rw [show (6) + (3) + 1 = 10 by lib_nat] at h
                                        try rw [show (6) + (w + 15) = w + 21 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (11)) (Zs K x (w + 24)))))) := by
                                        have h := A2.mk K O x hT (w + 15) (8) (1)
                                        try rw [show (8) + (1) + 1 + (w + 15) = w + 25 by lib_nat] at h
                                        try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                                        try rw [show (8) + (w + 15) = w + 23 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (w + 16))) := O.mul_nonneg _ _ (hx (10)) (hx (w + 15))
                                      have t4 : O.le K.zero (K.mul (Zs K x (11)) (Zs K x (w + 18))) := O.mul_nonneg _ _ (hx (10)) (hx (w + 17))
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
        | succ i =>
          cases i with
          | zero =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (13))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (12))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (3)))))) := by
                have h := A2.mk K O x hT (1) (1) (9)
                try rw [show (1) + (9) + 1 + (1) = 12 by lib_nat] at h
                try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                try rw [show (1) + (1) = 2 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (14))) (K.neg (K.mul (Zs K x (7)) (Zs K x (12)))))) := by
                have h := A2.mk K O x hT (7) (4) (1)
                try rw [show (4) + (1) + 1 + (7) = 13 by lib_nat] at h
                try rw [show (4) + (1) + 1 = 6 by lib_nat] at h
                try rw [show (4) + (7) = 11 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (13))))) := A1.Dn K O x hD (4) (8) (4) (5) (6) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                have h := A2.mk K O x hT (3) (8) (1)
                try rw [show (8) + (1) + 1 + (3) = 13 by lib_nat] at h
                try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                try rw [show (8) + (3) = 11 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (13))))) := A1.Dn K O x hD (8) (4) (8) (9) (10) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (13))) := O.mul_nonneg _ _ (hx (1)) (hx (12))
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (14))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (12))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (14))) (K.neg (K.mul (Zs K x (12)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT (2) (1) (9)
                  try rw [show (1) + (9) + 1 + (2) = 13 by lib_nat] at h
                  try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                  try rw [show (1) + (2) = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (14))) (K.neg (K.mul (Zs K x (12)) (Zs K x (6)))))) := by
                  have h := A2.mk K O x hT (2) (3) (7)
                  try rw [show (3) + (7) + 1 + (2) = 13 by lib_nat] at h
                  try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                  try rw [show (3) + (2) = 5 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (14))) (K.neg (K.mul (Zs K x (8)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (6) (5) (1)
                  try rw [show (5) + (1) + 1 + (6) = 13 by lib_nat] at h
                  try rw [show (5) + (1) + 1 = 7 by lib_nat] at h
                  try rw [show (5) + (6) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (4) (7) (1)
                  try rw [show (7) + (1) + 1 + (4) = 13 by lib_nat] at h
                  try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                  try rw [show (7) + (4) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (14))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (2) (9) (1)
                  try rw [show (9) + (1) + 1 + (2) = 13 by lib_nat] at h
                  try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                  try rw [show (9) + (2) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (14))) := O.mul_nonneg _ _ (hx (1)) (hx (13))
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (15))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (12))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (5)))))) := by
                    have h := A2.mk K O x hT (3) (1) (9)
                    try rw [show (1) + (9) + 1 + (3) = 14 by lib_nat] at h
                    try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                    try rw [show (1) + (3) = 4 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (7)))))) := by
                    have h := A2.mk K O x hT (3) (3) (7)
                    try rw [show (3) + (7) + 1 + (3) = 14 by lib_nat] at h
                    try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                    try rw [show (3) + (3) = 6 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (12)))))) := by
                    have h := A2.mk K O x hT (6) (5) (2)
                    try rw [show (5) + (2) + 1 + (6) = 14 by lib_nat] at h
                    try rw [show (5) + (2) + 1 = 8 by lib_nat] at h
                    try rw [show (5) + (6) = 11 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                    have h := A2.mk K O x hT (4) (7) (2)
                    try rw [show (7) + (2) + 1 + (4) = 14 by lib_nat] at h
                    try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                    try rw [show (7) + (4) = 11 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (3) (9) (1)
                    try rw [show (9) + (1) + 1 + (3) = 14 by lib_nat] at h
                    try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                    try rw [show (9) + (3) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (15))) := O.mul_nonneg _ _ (hx (1)) (hx (14))
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (16))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (12))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (4) (1) (9)
                      try rw [show (1) + (9) + 1 + (4) = 15 by lib_nat] at h
                      try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                      try rw [show (1) + (4) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (8)))))) := by
                      have h := A2.mk K O x hT (4) (3) (7)
                      try rw [show (3) + (7) + 1 + (4) = 15 by lib_nat] at h
                      try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                      try rw [show (3) + (4) = 7 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                      have h := A2.mk K O x hT (6) (5) (3)
                      try rw [show (5) + (3) + 1 + (6) = 15 by lib_nat] at h
                      try rw [show (5) + (3) + 1 = 9 by lib_nat] at h
                      try rw [show (5) + (6) = 11 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12)))))) := by
                      have h := A2.mk K O x hT (4) (7) (3)
                      try rw [show (7) + (3) + 1 + (4) = 15 by lib_nat] at h
                      try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                      try rw [show (7) + (4) = 11 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (4) (9) (1)
                      try rw [show (9) + (1) + 1 + (4) = 15 by lib_nat] at h
                      try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                      try rw [show (9) + (4) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (16))) := O.mul_nonneg _ _ (hx (1)) (hx (15))
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (17))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (12))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (5) (1) (9)
                        try rw [show (1) + (9) + 1 + (5) = 16 by lib_nat] at h
                        try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                        try rw [show (1) + (5) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (9)))))) := by
                        have h := A2.mk K O x hT (5) (3) (7)
                        try rw [show (3) + (7) + 1 + (5) = 16 by lib_nat] at h
                        try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                        try rw [show (3) + (5) = 8 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                        have h := A2.mk K O x hT (6) (5) (4)
                        try rw [show (5) + (4) + 1 + (6) = 16 by lib_nat] at h
                        try rw [show (5) + (4) + 1 = 10 by lib_nat] at h
                        try rw [show (5) + (6) = 11 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                        have h := A2.mk K O x hT (5) (7) (3)
                        try rw [show (7) + (3) + 1 + (5) = 16 by lib_nat] at h
                        try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                        try rw [show (7) + (5) = 12 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (5) (9) (1)
                        try rw [show (9) + (1) + 1 + (5) = 16 by lib_nat] at h
                        try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                        try rw [show (9) + (5) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (17))) := O.mul_nonneg _ _ (hx (1)) (hx (16))
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (18))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (12))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (6) (1) (9)
                          try rw [show (1) + (9) + 1 + (6) = 17 by lib_nat] at h
                          try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                          try rw [show (1) + (6) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (10)))))) := by
                          have h := A2.mk K O x hT (6) (3) (7)
                          try rw [show (3) + (7) + 1 + (6) = 17 by lib_nat] at h
                          try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                          try rw [show (3) + (6) = 9 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12)))))) := by
                          have h := A2.mk K O x hT (6) (5) (5)
                          try rw [show (5) + (5) + 1 + (6) = 17 by lib_nat] at h
                          try rw [show (5) + (5) + 1 = 11 by lib_nat] at h
                          try rw [show (5) + (6) = 11 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14)))))) := by
                          have h := A2.mk K O x hT (6) (7) (3)
                          try rw [show (7) + (3) + 1 + (6) = 17 by lib_nat] at h
                          try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                          try rw [show (7) + (6) = 13 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (6) (9) (1)
                          try rw [show (9) + (1) + 1 + (6) = 17 by lib_nat] at h
                          try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                          try rw [show (9) + (6) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (18))) := O.mul_nonneg _ _ (hx (1)) (hx (17))
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (12))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (7) (1) (9)
                            try rw [show (1) + (9) + 1 + (7) = 18 by lib_nat] at h
                            try rw [show (1) + (9) + 1 = 11 by lib_nat] at h
                            try rw [show (1) + (7) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (7) (3) (7)
                            try rw [show (3) + (7) + 1 + (7) = 18 by lib_nat] at h
                            try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                            try rw [show (3) + (7) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                            have h := A2.mk K O x hT (7) (5) (5)
                            try rw [show (5) + (5) + 1 + (7) = 18 by lib_nat] at h
                            try rw [show (5) + (5) + 1 = 11 by lib_nat] at h
                            try rw [show (5) + (7) = 12 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (15)))))) := by
                            have h := A2.mk K O x hT (7) (7) (3)
                            try rw [show (7) + (3) + 1 + (7) = 18 by lib_nat] at h
                            try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                            try rw [show (7) + (7) = 14 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (7) (9) (1)
                            try rw [show (9) + (1) + 1 + (7) = 18 by lib_nat] at h
                            try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                            try rw [show (9) + (7) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t5 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (1)) (hx (18))
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (12))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (3)))))) := by
                              have h := A2.mk K O x hT (1) (1) (16)
                              try rw [show (1) + (16) + 1 + (1) = 19 by lib_nat] at h
                              try rw [show (1) + (16) + 1 = 18 by lib_nat] at h
                              try rw [show (1) + (1) = 2 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (7) (2) (8)
                              try rw [show (2) + (8) + 1 + (7) = 18 by lib_nat] at h
                              try rw [show (2) + (8) + 1 = 11 by lib_nat] at h
                              try rw [show (2) + (7) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (7) (3) (8)
                              try rw [show (3) + (8) + 1 + (7) = 19 by lib_nat] at h
                              try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                              try rw [show (3) + (7) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                              have h := A2.mk K O x hT (7) (5) (6)
                              try rw [show (5) + (6) + 1 + (7) = 19 by lib_nat] at h
                              try rw [show (5) + (6) + 1 = 12 by lib_nat] at h
                              try rw [show (5) + (7) = 12 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                              have h := A2.mk K O x hT (4) (7) (7)
                              try rw [show (7) + (7) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                              try rw [show (7) + (4) = 11 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                              have h := A2.mk K O x hT (2) (9) (7)
                              try rw [show (9) + (7) + 1 + (2) = 19 by lib_nat] at h
                              try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                              try rw [show (9) + (2) = 11 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (13))))) := A1.Dn K O x hD (11) (1) (11) (12) (13) (12) (13) (14) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t7 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (20))) := O.mul_nonneg _ _ (hx (1)) (hx (19))
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (12))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (7) (3) (7)
                                try rw [show (3) + (7) + 1 + (7) = 18 by lib_nat] at h
                                try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (7) (3) (9)
                                try rw [show (3) + (9) + 1 + (7) = 20 by lib_nat] at h
                                try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (7) (5) (7)
                                try rw [show (5) + (7) + 1 + (7) = 20 by lib_nat] at h
                                try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                try rw [show (5) + (7) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                                have h := A2.mk K O x hT (4) (7) (8)
                                try rw [show (7) + (8) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                                try rw [show (7) + (4) = 11 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                have h := A2.mk K O x hT (2) (9) (8)
                                try rw [show (9) + (8) + 1 + (2) = 20 by lib_nat] at h
                                try rw [show (9) + (8) + 1 = 18 by lib_nat] at h
                                try rw [show (9) + (2) = 11 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t5 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (14))))) := A1.Dn K O x hD (11) (2) (11) (12) (13) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t6 : O.le K.zero (K.mul (Zs K x (4)) (Zs K x (19))) := O.mul_nonneg _ _ (hx (3)) (hx (18))
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (12))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (6)))))) := by
                                  have h := A2.mk K O x hT (4) (1) (15)
                                  try rw [show (1) + (15) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (1) + (15) + 1 = 17 by lib_nat] at h
                                  try rw [show (1) + (4) = 5 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (8)
                                  try rw [show (4) + (8) + 1 + (7) = 20 by lib_nat] at h
                                  try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (10)
                                  try rw [show (4) + (10) + 1 + (7) = 22 by lib_nat] at h
                                  try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (22))))) := A1.Dn K O x hD (4) (17) (4) (5) (6) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (6) (5) (5)
                                  try rw [show (5) + (5) + 1 + (6) = 17 by lib_nat] at h
                                  try rw [show (5) + (5) + 1 = 11 by lib_nat] at h
                                  try rw [show (5) + (6) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (4) (7) (9)
                                  try rw [show (7) + (9) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                  try rw [show (7) + (4) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (2) (9) (9)
                                  try rw [show (9) + (9) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                  try rw [show (9) + (2) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t7 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (22))) := O.mul_nonneg _ _ (hx (1)) (hx (21))
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (12))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (6)))))) := by
                                    have h := A2.mk K O x hT (4) (1) (16)
                                    try rw [show (1) + (16) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (1) + (16) + 1 = 18 by lib_nat] at h
                                    try rw [show (1) + (4) = 5 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12)))))) := by
                                    have h := A2.mk K O x hT (7) (4) (9)
                                    try rw [show (4) + (9) + 1 + (7) = 21 by lib_nat] at h
                                    try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                    try rw [show (4) + (7) = 11 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                                    have h := A2.mk K O x hT (7) (4) (11)
                                    try rw [show (4) + (11) + 1 + (7) = 23 by lib_nat] at h
                                    try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                    try rw [show (4) + (7) = 11 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (23))))) := A1.Dn K O x hD (4) (18) (4) (5) (6) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (5)
                                    try rw [show (5) + (5) + 1 + (7) = 18 by lib_nat] at h
                                    try rw [show (5) + (5) + 1 = 11 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                    have h := A2.mk K O x hT (4) (7) (10)
                                    try rw [show (7) + (10) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (7) + (10) + 1 = 18 by lib_nat] at h
                                    try rw [show (7) + (4) = 11 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (12)))))) := by
                                    have h := A2.mk K O x hT (2) (9) (10)
                                    try rw [show (9) + (10) + 1 + (2) = 22 by lib_nat] at h
                                    try rw [show (9) + (10) + 1 = 20 by lib_nat] at h
                                    try rw [show (9) + (2) = 11 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t7 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (23))) := O.mul_nonneg _ _ (hx (1)) (hx (22))
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (12))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (6)))))) := by
                                      have h := A2.mk K O x hT (4) (1) (17)
                                      try rw [show (1) + (17) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (1) + (17) + 1 = 19 by lib_nat] at h
                                      try rw [show (1) + (4) = 5 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                                      have h := A2.mk K O x hT (7) (4) (10)
                                      try rw [show (4) + (10) + 1 + (7) = 22 by lib_nat] at h
                                      try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                      try rw [show (4) + (7) = 11 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                                      have h := A2.mk K O x hT (7) (4) (12)
                                      try rw [show (4) + (12) + 1 + (7) = 24 by lib_nat] at h
                                      try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                      try rw [show (4) + (7) = 11 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (24))))) := A1.Dn K O x hD (4) (19) (4) (5) (6) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (12)))))) := by
                                      have h := A2.mk K O x hT (6) (5) (7)
                                      try rw [show (5) + (7) + 1 + (6) = 19 by lib_nat] at h
                                      try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                      try rw [show (5) + (6) = 11 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (12)))))) := by
                                      have h := A2.mk K O x hT (4) (7) (11)
                                      try rw [show (7) + (11) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (7) + (11) + 1 = 19 by lib_nat] at h
                                      try rw [show (7) + (4) = 11 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (12)))))) := by
                                      have h := A2.mk K O x hT (2) (9) (11)
                                      try rw [show (9) + (11) + 1 + (2) = 23 by lib_nat] at h
                                      try rw [show (9) + (11) + 1 = 21 by lib_nat] at h
                                      try rw [show (9) + (2) = 11 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t7 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (24))) := O.mul_nonneg _ _ (hx (1)) (hx (23))
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (12))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (25))) (K.neg (K.mul (Zs K x (21)) (Zs K x (6)))))) := by
                                        have h := A2.mk K O x hT (4) (1) (18)
                                        try rw [show (1) + (18) + 1 + (4) = 24 by lib_nat] at h
                                        try rw [show (1) + (18) + 1 = 20 by lib_nat] at h
                                        try rw [show (1) + (4) = 5 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (7) (4) (11)
                                        try rw [show (4) + (11) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (4) + (11) + 1 = 16 by lib_nat] at h
                                        try rw [show (4) + (7) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (7) (4) (13)
                                        try rw [show (4) + (13) + 1 + (7) = 25 by lib_nat] at h
                                        try rw [show (4) + (13) + 1 = 18 by lib_nat] at h
                                        try rw [show (4) + (7) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (25))))) := A1.Dn K O x hD (4) (20) (4) (5) (6) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (6) (5) (8)
                                        try rw [show (5) + (8) + 1 + (6) = 20 by lib_nat] at h
                                        try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                        try rw [show (5) + (6) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (25))) (K.neg (K.mul (Zs K x (21)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (4) (7) (12)
                                        try rw [show (7) + (12) + 1 + (4) = 24 by lib_nat] at h
                                        try rw [show (7) + (12) + 1 = 20 by lib_nat] at h
                                        try rw [show (7) + (4) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (2) (9) (12)
                                        try rw [show (9) + (12) + 1 + (2) = 24 by lib_nat] at h
                                        try rw [show (9) + (12) + 1 = 22 by lib_nat] at h
                                        try rw [show (9) + (2) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t7 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (25))) := O.mul_nonneg _ _ (hx (1)) (hx (24))
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (12))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (26))) (K.neg (K.mul (Zs K x (22)) (Zs K x (6)))))) := by
                                          have h := A2.mk K O x hT (4) (1) (19)
                                          try rw [show (1) + (19) + 1 + (4) = 25 by lib_nat] at h
                                          try rw [show (1) + (19) + 1 = 21 by lib_nat] at h
                                          try rw [show (1) + (4) = 5 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (7) (4) (12)
                                          try rw [show (4) + (12) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (4) + (12) + 1 = 17 by lib_nat] at h
                                          try rw [show (4) + (7) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (7) (4) (14)
                                          try rw [show (4) + (14) + 1 + (7) = 26 by lib_nat] at h
                                          try rw [show (4) + (14) + 1 = 19 by lib_nat] at h
                                          try rw [show (4) + (7) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (26))))) := A1.Dn K O x hD (4) (21) (4) (5) (6) (25) (26) (27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (6) (5) (9)
                                          try rw [show (5) + (9) + 1 + (6) = 21 by lib_nat] at h
                                          try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                          try rw [show (5) + (6) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (26))) (K.neg (K.mul (Zs K x (22)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (4) (7) (13)
                                          try rw [show (7) + (13) + 1 + (4) = 25 by lib_nat] at h
                                          try rw [show (7) + (13) + 1 = 21 by lib_nat] at h
                                          try rw [show (7) + (4) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (2) (9) (13)
                                          try rw [show (9) + (13) + 1 + (2) = 25 by lib_nat] at h
                                          try rw [show (9) + (13) + 1 = 23 by lib_nat] at h
                                          try rw [show (9) + (2) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t7 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (26))) := O.mul_nonneg _ _ (hx (1)) (hx (25))
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) t7) (by lib_ring)
                                      | succ w =>
                                        rw [show 0 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (w + 27))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 17)) (Zs K x (w + 19))) (Zs K x (w + 21))) (Zs K x (w + 23))) (Zs K x (w + 25))) (Zs K x (12))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (12)) (Zs K x (w + 19)))))) := by
                                          have h := A2.mk K O x hT (w + 15) (3) (7)
                                          try rw [show (3) + (7) + 1 + (w + 15) = w + 26 by lib_nat] at h
                                          try rw [show (3) + (7) + 1 = 11 by lib_nat] at h
                                          try rw [show (3) + (w + 15) = w + 18 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (12)) (Zs K x (w + 21)))))) := by
                                          have h := A2.mk K O x hT (w + 15) (5) (5)
                                          try rw [show (5) + (5) + 1 + (w + 15) = w + 26 by lib_nat] at h
                                          try rw [show (5) + (5) + 1 = 11 by lib_nat] at h
                                          try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (12)) (Zs K x (w + 23)))))) := by
                                          have h := A2.mk K O x hT (w + 15) (7) (3)
                                          try rw [show (7) + (3) + 1 + (w + 15) = w + 26 by lib_nat] at h
                                          try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                                          try rw [show (7) + (w + 15) = w + 22 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (12)) (Zs K x (w + 25)))))) := by
                                          have h := A2.mk K O x hT (w + 15) (9) (1)
                                          try rw [show (9) + (1) + 1 + (w + 15) = w + 26 by lib_nat] at h
                                          try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                                          try rw [show (9) + (w + 15) = w + 24 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.mul (Zs K x (12)) (Zs K x (w + 17))) := O.mul_nonneg _ _ (hx (11)) (hx (w + 16))
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
          | succ i =>
            cases i with
            | zero =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (14))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (13))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (15))) (K.neg (K.mul (Zs K x (13)) (Zs K x (6)))))) := by
                  have h := A2.mk K O x hT (2) (3) (8)
                  try rw [show (3) + (8) + 1 + (2) = 14 by lib_nat] at h
                  try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                  try rw [show (3) + (2) = 5 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (14))))) := A1.Dn K O x hD (3) (10) (3) (4) (5) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (14))) (K.neg (K.mul (Zs K x (8)) (Zs K x (13)))))) := by
                  have h := A2.mk K O x hT (6) (6) (0)
                  try rw [show (6) + (0) + 1 + (6) = 13 by lib_nat] at h
                  try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                  try rw [show (6) + (6) = 12 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                  have h := A2.mk K O x hT (3) (9) (1)
                  try rw [show (9) + (1) + 1 + (3) = 14 by lib_nat] at h
                  try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                  try rw [show (9) + (3) = 12 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (14))))) := A1.Dn K O x hD (9) (4) (9) (10) (11) (13) (14) (15) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (15))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (13))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (15))) (K.neg (K.mul (Zs K x (13)) (Zs K x (5)))))) := by
                    have h := A2.mk K O x hT (2) (2) (9)
                    try rw [show (2) + (9) + 1 + (2) = 14 by lib_nat] at h
                    try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                    try rw [show (2) + (2) = 4 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (15))) (K.neg (K.mul (Zs K x (13)) (Zs K x (7)))))) := by
                    have h := A2.mk K O x hT (2) (4) (7)
                    try rw [show (4) + (7) + 1 + (2) = 14 by lib_nat] at h
                    try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                    try rw [show (4) + (2) = 6 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (6) (6) (1)
                    try rw [show (6) + (1) + 1 + (6) = 14 by lib_nat] at h
                    try rw [show (6) + (1) + 1 = 8 by lib_nat] at h
                    try rw [show (6) + (6) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (4) (8) (1)
                    try rw [show (8) + (1) + 1 + (4) = 14 by lib_nat] at h
                    try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                    try rw [show (8) + (4) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (15))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (2) (10) (1)
                    try rw [show (10) + (1) + 1 + (2) = 14 by lib_nat] at h
                    try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                    try rw [show (10) + (2) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (16))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (13))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (3) (2) (9)
                      try rw [show (2) + (9) + 1 + (3) = 15 by lib_nat] at h
                      try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                      try rw [show (2) + (3) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8)))))) := by
                      have h := A2.mk K O x hT (3) (4) (7)
                      try rw [show (4) + (7) + 1 + (3) = 15 by lib_nat] at h
                      try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                      try rw [show (4) + (3) = 7 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (13)))))) := by
                      have h := A2.mk K O x hT (6) (6) (2)
                      try rw [show (6) + (2) + 1 + (6) = 15 by lib_nat] at h
                      try rw [show (6) + (2) + 1 = 9 by lib_nat] at h
                      try rw [show (6) + (6) = 12 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                      have h := A2.mk K O x hT (4) (8) (2)
                      try rw [show (8) + (2) + 1 + (4) = 15 by lib_nat] at h
                      try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                      try rw [show (8) + (4) = 12 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (3) (10) (1)
                      try rw [show (10) + (1) + 1 + (3) = 15 by lib_nat] at h
                      try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                      try rw [show (10) + (3) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (17))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (13))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (4) (2) (9)
                        try rw [show (2) + (9) + 1 + (4) = 16 by lib_nat] at h
                        try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                        try rw [show (2) + (4) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9)))))) := by
                        have h := A2.mk K O x hT (4) (4) (7)
                        try rw [show (4) + (7) + 1 + (4) = 16 by lib_nat] at h
                        try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                        try rw [show (4) + (4) = 8 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                        have h := A2.mk K O x hT (6) (6) (3)
                        try rw [show (6) + (3) + 1 + (6) = 16 by lib_nat] at h
                        try rw [show (6) + (3) + 1 = 10 by lib_nat] at h
                        try rw [show (6) + (6) = 12 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                        have h := A2.mk K O x hT (4) (8) (3)
                        try rw [show (8) + (3) + 1 + (4) = 16 by lib_nat] at h
                        try rw [show (8) + (3) + 1 = 12 by lib_nat] at h
                        try rw [show (8) + (4) = 12 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (4) (10) (1)
                        try rw [show (10) + (1) + 1 + (4) = 16 by lib_nat] at h
                        try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                        try rw [show (10) + (4) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (18))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (13))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (5) (2) (9)
                          try rw [show (2) + (9) + 1 + (5) = 17 by lib_nat] at h
                          try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                          try rw [show (2) + (5) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (10)))))) := by
                          have h := A2.mk K O x hT (5) (4) (7)
                          try rw [show (4) + (7) + 1 + (5) = 17 by lib_nat] at h
                          try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                          try rw [show (4) + (5) = 9 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                          have h := A2.mk K O x hT (6) (6) (4)
                          try rw [show (6) + (4) + 1 + (6) = 17 by lib_nat] at h
                          try rw [show (6) + (4) + 1 = 11 by lib_nat] at h
                          try rw [show (6) + (6) = 12 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                          have h := A2.mk K O x hT (5) (8) (3)
                          try rw [show (8) + (3) + 1 + (5) = 17 by lib_nat] at h
                          try rw [show (8) + (3) + 1 = 12 by lib_nat] at h
                          try rw [show (8) + (5) = 13 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (5) (10) (1)
                          try rw [show (10) + (1) + 1 + (5) = 17 by lib_nat] at h
                          try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                          try rw [show (10) + (5) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (13))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (6) (2) (9)
                            try rw [show (2) + (9) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                            try rw [show (2) + (6) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (6) (4) (7)
                            try rw [show (4) + (7) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                            try rw [show (4) + (6) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                            have h := A2.mk K O x hT (6) (6) (5)
                            try rw [show (6) + (5) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (6) + (5) + 1 = 12 by lib_nat] at h
                            try rw [show (6) + (6) = 12 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (15)))))) := by
                            have h := A2.mk K O x hT (6) (8) (3)
                            try rw [show (8) + (3) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (8) + (3) + 1 = 12 by lib_nat] at h
                            try rw [show (8) + (6) = 14 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (6) (10) (1)
                            try rw [show (10) + (1) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                            try rw [show (10) + (6) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (13))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (7) (2) (9)
                              try rw [show (2) + (9) + 1 + (7) = 19 by lib_nat] at h
                              try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                              try rw [show (2) + (7) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (12)))))) := by
                              have h := A2.mk K O x hT (7) (4) (7)
                              try rw [show (4) + (7) + 1 + (7) = 19 by lib_nat] at h
                              try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                              try rw [show (4) + (7) = 11 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                              have h := A2.mk K O x hT (7) (6) (5)
                              try rw [show (6) + (5) + 1 + (7) = 19 by lib_nat] at h
                              try rw [show (6) + (5) + 1 = 12 by lib_nat] at h
                              try rw [show (6) + (7) = 13 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (16)))))) := by
                              have h := A2.mk K O x hT (7) (8) (3)
                              try rw [show (8) + (3) + 1 + (7) = 19 by lib_nat] at h
                              try rw [show (8) + (3) + 1 = 12 by lib_nat] at h
                              try rw [show (8) + (7) = 15 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (7) (10) (1)
                              try rw [show (10) + (1) + 1 + (7) = 19 by lib_nat] at h
                              try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                              try rw [show (10) + (7) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (13))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (7) (3) (8)
                                try rw [show (3) + (8) + 1 + (7) = 19 by lib_nat] at h
                                try rw [show (3) + (8) + 1 = 12 by lib_nat] at h
                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (7) (3) (10)
                                try rw [show (3) + (10) + 1 + (7) = 21 by lib_nat] at h
                                try rw [show (3) + (10) + 1 = 14 by lib_nat] at h
                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (21))))) := A1.Dn K O x hD (3) (17) (3) (4) (5) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (6) (6) (7)
                                try rw [show (6) + (7) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                try rw [show (6) + (6) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (4) (8) (7)
                                try rw [show (8) + (7) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                try rw [show (8) + (4) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (15))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (2) (10) (1)
                                try rw [show (10) + (1) + 1 + (2) = 14 by lib_nat] at h
                                try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                                try rw [show (10) + (2) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (2) (10) (7)
                                try rw [show (10) + (7) + 1 + (2) = 20 by lib_nat] at h
                                try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                try rw [show (10) + (2) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (13))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (5)))))) := by
                                  have h := A2.mk K O x hT (2) (2) (16)
                                  try rw [show (2) + (16) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (2) + (16) + 1 = 19 by lib_nat] at h
                                  try rw [show (2) + (2) = 4 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (7)
                                  try rw [show (4) + (7) + 1 + (7) = 19 by lib_nat] at h
                                  try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (9)
                                  try rw [show (4) + (9) + 1 + (7) = 21 by lib_nat] at h
                                  try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (7) (6) (7)
                                  try rw [show (6) + (7) + 1 + (7) = 21 by lib_nat] at h
                                  try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                  try rw [show (6) + (7) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13)))))) := by
                                  have h := A2.mk K O x hT (4) (8) (8)
                                  try rw [show (8) + (8) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (8) + (8) + 1 = 17 by lib_nat] at h
                                  try rw [show (8) + (4) = 12 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                  have h := A2.mk K O x hT (2) (10) (8)
                                  try rw [show (10) + (8) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (10) + (8) + 1 = 19 by lib_nat] at h
                                  try rw [show (10) + (2) = 12 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (15))))) := A1.Dn K O x hD (12) (2) (12) (13) (14) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (13))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (23))) (K.neg (K.mul (Zs K x (20)) (Zs K x (6)))))) := by
                                    have h := A2.mk K O x hT (3) (2) (16)
                                    try rw [show (2) + (16) + 1 + (3) = 22 by lib_nat] at h
                                    try rw [show (2) + (16) + 1 = 19 by lib_nat] at h
                                    try rw [show (2) + (3) = 5 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (6)))))) := by
                                    have h := A2.mk K O x hT (1) (4) (16)
                                    try rw [show (4) + (16) + 1 + (1) = 22 by lib_nat] at h
                                    try rw [show (4) + (16) + 1 = 21 by lib_nat] at h
                                    try rw [show (4) + (1) = 5 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (6)
                                    try rw [show (5) + (6) + 1 + (7) = 19 by lib_nat] at h
                                    try rw [show (5) + (6) + 1 = 12 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (8)
                                    try rw [show (5) + (8) + 1 + (7) = 21 by lib_nat] at h
                                    try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (6) (6) (9)
                                    try rw [show (6) + (9) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                    try rw [show (6) + (6) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (4) (8) (9)
                                    try rw [show (8) + (9) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                    try rw [show (8) + (4) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (2) (10) (9)
                                    try rw [show (10) + (9) + 1 + (2) = 22 by lib_nat] at h
                                    try rw [show (10) + (9) + 1 = 20 by lib_nat] at h
                                    try rw [show (10) + (2) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (13))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (24))) (K.neg (K.mul (Zs K x (21)) (Zs K x (6)))))) := by
                                      have h := A2.mk K O x hT (3) (2) (17)
                                      try rw [show (2) + (17) + 1 + (3) = 23 by lib_nat] at h
                                      try rw [show (2) + (17) + 1 = 20 by lib_nat] at h
                                      try rw [show (2) + (3) = 5 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (13)))))) := by
                                      have h := A2.mk K O x hT (7) (5) (7)
                                      try rw [show (5) + (7) + 1 + (7) = 20 by lib_nat] at h
                                      try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                      try rw [show (5) + (7) = 12 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (13)))))) := by
                                      have h := A2.mk K O x hT (7) (5) (9)
                                      try rw [show (5) + (9) + 1 + (7) = 22 by lib_nat] at h
                                      try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                      try rw [show (5) + (7) = 12 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13)))))) := by
                                      have h := A2.mk K O x hT (7) (5) (11)
                                      try rw [show (5) + (11) + 1 + (7) = 24 by lib_nat] at h
                                      try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                      try rw [show (5) + (7) = 12 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (24))))) := A1.Dn K O x hD (5) (18) (5) (6) (7) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                      have h := A2.mk K O x hT (4) (8) (10)
                                      try rw [show (8) + (10) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (8) + (10) + 1 = 19 by lib_nat] at h
                                      try rw [show (8) + (4) = 12 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (13)))))) := by
                                      have h := A2.mk K O x hT (2) (10) (10)
                                      try rw [show (10) + (10) + 1 + (2) = 23 by lib_nat] at h
                                      try rw [show (10) + (10) + 1 = 21 by lib_nat] at h
                                      try rw [show (10) + (2) = 12 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (13))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (25))) (K.neg (K.mul (Zs K x (22)) (Zs K x (6)))))) := by
                                        have h := A2.mk K O x hT (3) (2) (18)
                                        try rw [show (2) + (18) + 1 + (3) = 24 by lib_nat] at h
                                        try rw [show (2) + (18) + 1 = 21 by lib_nat] at h
                                        try rw [show (2) + (3) = 5 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (13)))))) := by
                                        have h := A2.mk K O x hT (7) (5) (8)
                                        try rw [show (5) + (8) + 1 + (7) = 21 by lib_nat] at h
                                        try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                        try rw [show (5) + (7) = 12 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                        have h := A2.mk K O x hT (7) (5) (10)
                                        try rw [show (5) + (10) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                        try rw [show (5) + (7) = 12 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                        have h := A2.mk K O x hT (7) (5) (12)
                                        try rw [show (5) + (12) + 1 + (7) = 25 by lib_nat] at h
                                        try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                        try rw [show (5) + (7) = 12 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (25))))) := A1.Dn K O x hD (5) (19) (5) (6) (7) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (25))) (K.neg (K.mul (Zs K x (21)) (Zs K x (13)))))) := by
                                        have h := A2.mk K O x hT (4) (8) (11)
                                        try rw [show (8) + (11) + 1 + (4) = 24 by lib_nat] at h
                                        try rw [show (8) + (11) + 1 = 20 by lib_nat] at h
                                        try rw [show (8) + (4) = 12 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (13)))))) := by
                                        have h := A2.mk K O x hT (2) (10) (11)
                                        try rw [show (10) + (11) + 1 + (2) = 24 by lib_nat] at h
                                        try rw [show (10) + (11) + 1 = 22 by lib_nat] at h
                                        try rw [show (10) + (2) = 12 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (13))))))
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
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (7) (5) (11)
                                          try rw [show (5) + (11) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (7) (5) (13)
                                          try rw [show (5) + (13) + 1 + (7) = 26 by lib_nat] at h
                                          try rw [show (5) + (13) + 1 = 19 by lib_nat] at h
                                          try rw [show (5) + (7) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (26))))) := A1.Dn K O x hD (5) (20) (5) (6) (7) (25) (26) (27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (26))) (K.neg (K.mul (Zs K x (22)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (4) (8) (12)
                                          try rw [show (8) + (12) + 1 + (4) = 25 by lib_nat] at h
                                          try rw [show (8) + (12) + 1 = 21 by lib_nat] at h
                                          try rw [show (8) + (4) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (2) (10) (12)
                                          try rw [show (10) + (12) + 1 + (2) = 25 by lib_nat] at h
                                          try rw [show (10) + (12) + 1 = 23 by lib_nat] at h
                                          try rw [show (10) + (2) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (27))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (13))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (27))) (K.neg (K.mul (Zs K x (24)) (Zs K x (6)))))) := by
                                            have h := A2.mk K O x hT (3) (2) (20)
                                            try rw [show (2) + (20) + 1 + (3) = 26 by lib_nat] at h
                                            try rw [show (2) + (20) + 1 = 23 by lib_nat] at h
                                            try rw [show (2) + (3) = 5 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (6)))))) := by
                                            have h := A2.mk K O x hT (1) (4) (20)
                                            try rw [show (4) + (20) + 1 + (1) = 26 by lib_nat] at h
                                            try rw [show (4) + (20) + 1 = 25 by lib_nat] at h
                                            try rw [show (4) + (1) = 5 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (7) (5) (10)
                                            try rw [show (5) + (10) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                            try rw [show (5) + (7) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (7) (5) (12)
                                            try rw [show (5) + (12) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (5) + (12) + 1 = 18 by lib_nat] at h
                                            try rw [show (5) + (7) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (27))) (K.neg (K.mul (Zs K x (21)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (6) (6) (13)
                                            try rw [show (6) + (13) + 1 + (6) = 26 by lib_nat] at h
                                            try rw [show (6) + (13) + 1 = 20 by lib_nat] at h
                                            try rw [show (6) + (6) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (27))) (K.neg (K.mul (Zs K x (23)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (4) (8) (13)
                                            try rw [show (8) + (13) + 1 + (4) = 26 by lib_nat] at h
                                            try rw [show (8) + (13) + 1 = 22 by lib_nat] at h
                                            try rw [show (8) + (4) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (2) (10) (13)
                                            try rw [show (10) + (13) + 1 + (2) = 26 by lib_nat] at h
                                            try rw [show (10) + (13) + 1 = 24 by lib_nat] at h
                                            try rw [show (10) + (2) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                        | succ w =>
                                          rw [show 0 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (w + 28))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 18)) (Zs K x (w + 20))) (Zs K x (w + 22))) (Zs K x (w + 24))) (Zs K x (w + 26))) (Zs K x (13))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (13)) (Zs K x (w + 18)))))) := by
                                            have h := A2.mk K O x hT (w + 15) (2) (9)
                                            try rw [show (2) + (9) + 1 + (w + 15) = w + 27 by lib_nat] at h
                                            try rw [show (2) + (9) + 1 = 12 by lib_nat] at h
                                            try rw [show (2) + (w + 15) = w + 17 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (13)) (Zs K x (w + 20)))))) := by
                                            have h := A2.mk K O x hT (w + 15) (4) (7)
                                            try rw [show (4) + (7) + 1 + (w + 15) = w + 27 by lib_nat] at h
                                            try rw [show (4) + (7) + 1 = 12 by lib_nat] at h
                                            try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (13)) (Zs K x (w + 22)))))) := by
                                            have h := A2.mk K O x hT (w + 15) (6) (5)
                                            try rw [show (6) + (5) + 1 + (w + 15) = w + 27 by lib_nat] at h
                                            try rw [show (6) + (5) + 1 = 12 by lib_nat] at h
                                            try rw [show (6) + (w + 15) = w + 21 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (13)) (Zs K x (w + 24)))))) := by
                                            have h := A2.mk K O x hT (w + 15) (8) (3)
                                            try rw [show (8) + (3) + 1 + (w + 15) = w + 27 by lib_nat] at h
                                            try rw [show (8) + (3) + 1 = 12 by lib_nat] at h
                                            try rw [show (8) + (w + 15) = w + 23 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (13)) (Zs K x (w + 26)))))) := by
                                            have h := A2.mk K O x hT (w + 15) (10) (1)
                                            try rw [show (10) + (1) + 1 + (w + 15) = w + 27 by lib_nat] at h
                                            try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                                            try rw [show (10) + (w + 15) = w + 25 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
            | succ i =>
              cases i with
              | zero =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (15))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (14))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7)))))) := by
                    have h := A2.mk K O x hT (2) (4) (8)
                    try rw [show (4) + (8) + 1 + (2) = 15 by lib_nat] at h
                    try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                    try rw [show (4) + (2) = 6 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (15))))) := A1.Dn K O x hD (4) (10) (4) (5) (6) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (14)))))) := by
                    have h := A2.mk K O x hT (6) (7) (0)
                    try rw [show (7) + (0) + 1 + (6) = 14 by lib_nat] at h
                    try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                    try rw [show (7) + (6) = 13 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                    have h := A2.mk K O x hT (3) (10) (1)
                    try rw [show (10) + (1) + 1 + (3) = 15 by lib_nat] at h
                    try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                    try rw [show (10) + (3) = 13 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (15))))) := A1.Dn K O x hD (10) (4) (10) (11) (12) (14) (15) (16) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (16))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (14))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (6)))))) := by
                      have h := A2.mk K O x hT (2) (3) (9)
                      try rw [show (3) + (9) + 1 + (2) = 15 by lib_nat] at h
                      try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                      try rw [show (3) + (2) = 5 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                      have h := A2.mk K O x hT (2) (5) (7)
                      try rw [show (5) + (7) + 1 + (2) = 15 by lib_nat] at h
                      try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                      try rw [show (5) + (2) = 7 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (6) (7) (1)
                      try rw [show (7) + (1) + 1 + (6) = 15 by lib_nat] at h
                      try rw [show (7) + (1) + 1 = 9 by lib_nat] at h
                      try rw [show (7) + (6) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (4) (9) (1)
                      try rw [show (9) + (1) + 1 + (4) = 15 by lib_nat] at h
                      try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                      try rw [show (9) + (4) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (2) (11) (1)
                      try rw [show (11) + (1) + 1 + (2) = 15 by lib_nat] at h
                      try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                      try rw [show (11) + (2) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (17))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (14))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (3) (3) (9)
                        try rw [show (3) + (9) + 1 + (3) = 16 by lib_nat] at h
                        try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                        try rw [show (3) + (3) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9)))))) := by
                        have h := A2.mk K O x hT (3) (5) (7)
                        try rw [show (5) + (7) + 1 + (3) = 16 by lib_nat] at h
                        try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                        try rw [show (5) + (3) = 8 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (14)))))) := by
                        have h := A2.mk K O x hT (6) (7) (2)
                        try rw [show (7) + (2) + 1 + (6) = 16 by lib_nat] at h
                        try rw [show (7) + (2) + 1 = 10 by lib_nat] at h
                        try rw [show (7) + (6) = 13 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                        have h := A2.mk K O x hT (4) (9) (2)
                        try rw [show (9) + (2) + 1 + (4) = 16 by lib_nat] at h
                        try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                        try rw [show (9) + (4) = 13 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (3) (11) (1)
                        try rw [show (11) + (1) + 1 + (3) = 16 by lib_nat] at h
                        try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                        try rw [show (11) + (3) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (18))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (14))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (4) (3) (9)
                          try rw [show (3) + (9) + 1 + (4) = 17 by lib_nat] at h
                          try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                          try rw [show (3) + (4) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                          have h := A2.mk K O x hT (4) (5) (7)
                          try rw [show (5) + (7) + 1 + (4) = 17 by lib_nat] at h
                          try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                          try rw [show (5) + (4) = 9 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14)))))) := by
                          have h := A2.mk K O x hT (6) (7) (3)
                          try rw [show (7) + (3) + 1 + (6) = 17 by lib_nat] at h
                          try rw [show (7) + (3) + 1 = 11 by lib_nat] at h
                          try rw [show (7) + (6) = 13 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14)))))) := by
                          have h := A2.mk K O x hT (4) (9) (3)
                          try rw [show (9) + (3) + 1 + (4) = 17 by lib_nat] at h
                          try rw [show (9) + (3) + 1 = 13 by lib_nat] at h
                          try rw [show (9) + (4) = 13 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (4) (11) (1)
                          try rw [show (11) + (1) + 1 + (4) = 17 by lib_nat] at h
                          try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                          try rw [show (11) + (4) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (14))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (5) (3) (9)
                            try rw [show (3) + (9) + 1 + (5) = 18 by lib_nat] at h
                            try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                            try rw [show (3) + (5) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (5) (5) (7)
                            try rw [show (5) + (7) + 1 + (5) = 18 by lib_nat] at h
                            try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                            try rw [show (5) + (5) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                            have h := A2.mk K O x hT (6) (7) (4)
                            try rw [show (7) + (4) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (7) + (4) + 1 = 12 by lib_nat] at h
                            try rw [show (7) + (6) = 13 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                            have h := A2.mk K O x hT (5) (9) (3)
                            try rw [show (9) + (3) + 1 + (5) = 18 by lib_nat] at h
                            try rw [show (9) + (3) + 1 = 13 by lib_nat] at h
                            try rw [show (9) + (5) = 14 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (5) (11) (1)
                            try rw [show (11) + (1) + 1 + (5) = 18 by lib_nat] at h
                            try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                            try rw [show (11) + (5) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (14))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (6) (3) (9)
                              try rw [show (3) + (9) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                              try rw [show (3) + (6) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (12)))))) := by
                              have h := A2.mk K O x hT (6) (5) (7)
                              try rw [show (5) + (7) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                              try rw [show (5) + (6) = 11 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14)))))) := by
                              have h := A2.mk K O x hT (6) (7) (5)
                              try rw [show (7) + (5) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (7) + (5) + 1 = 13 by lib_nat] at h
                              try rw [show (7) + (6) = 13 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (16)))))) := by
                              have h := A2.mk K O x hT (6) (9) (3)
                              try rw [show (9) + (3) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (9) + (3) + 1 = 13 by lib_nat] at h
                              try rw [show (9) + (6) = 15 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (6) (11) (1)
                              try rw [show (11) + (1) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                              try rw [show (11) + (6) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (14))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (7) (3) (9)
                                try rw [show (3) + (9) + 1 + (7) = 20 by lib_nat] at h
                                try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                try rw [show (3) + (7) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (7) (5) (7)
                                try rw [show (5) + (7) + 1 + (7) = 20 by lib_nat] at h
                                try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                try rw [show (5) + (7) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                                have h := A2.mk K O x hT (7) (7) (5)
                                try rw [show (7) + (5) + 1 + (7) = 20 by lib_nat] at h
                                try rw [show (7) + (5) + 1 = 13 by lib_nat] at h
                                try rw [show (7) + (7) = 14 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (17)))))) := by
                                have h := A2.mk K O x hT (7) (9) (3)
                                try rw [show (9) + (3) + 1 + (7) = 20 by lib_nat] at h
                                try rw [show (9) + (3) + 1 = 13 by lib_nat] at h
                                try rw [show (9) + (7) = 16 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (7) (11) (1)
                                try rw [show (11) + (1) + 1 + (7) = 20 by lib_nat] at h
                                try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                                try rw [show (11) + (7) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (14))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (8)
                                  try rw [show (4) + (8) + 1 + (7) = 20 by lib_nat] at h
                                  try rw [show (4) + (8) + 1 = 13 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (10)
                                  try rw [show (4) + (10) + 1 + (7) = 22 by lib_nat] at h
                                  try rw [show (4) + (10) + 1 = 15 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (5))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (22))))) := A1.Dn K O x hD (4) (17) (4) (5) (6) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (6) (7) (7)
                                  try rw [show (7) + (7) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                  try rw [show (7) + (6) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (4) (9) (7)
                                  try rw [show (9) + (7) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                  try rw [show (9) + (4) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (2) (11) (1)
                                  try rw [show (11) + (1) + 1 + (2) = 15 by lib_nat] at h
                                  try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                                  try rw [show (11) + (2) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (2) (11) (7)
                                  try rw [show (11) + (7) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                  try rw [show (11) + (2) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (14))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (6)))))) := by
                                    have h := A2.mk K O x hT (2) (3) (16)
                                    try rw [show (3) + (16) + 1 + (2) = 22 by lib_nat] at h
                                    try rw [show (3) + (16) + 1 = 20 by lib_nat] at h
                                    try rw [show (3) + (2) = 5 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (7)
                                    try rw [show (5) + (7) + 1 + (7) = 20 by lib_nat] at h
                                    try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (9)
                                    try rw [show (5) + (9) + 1 + (7) = 22 by lib_nat] at h
                                    try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15)))))) := by
                                    have h := A2.mk K O x hT (7) (7) (7)
                                    try rw [show (7) + (7) + 1 + (7) = 22 by lib_nat] at h
                                    try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                    try rw [show (7) + (7) = 14 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (14)))))) := by
                                    have h := A2.mk K O x hT (4) (9) (8)
                                    try rw [show (9) + (8) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (9) + (8) + 1 = 18 by lib_nat] at h
                                    try rw [show (9) + (4) = 13 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (14)))))) := by
                                    have h := A2.mk K O x hT (2) (11) (8)
                                    try rw [show (11) + (8) + 1 + (2) = 22 by lib_nat] at h
                                    try rw [show (11) + (8) + 1 = 20 by lib_nat] at h
                                    try rw [show (11) + (2) = 13 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (16))))) := A1.Dn K O x hD (13) (2) (13) (14) (15) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (14))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (24))) (K.neg (K.mul (Zs K x (21)) (Zs K x (7)))))) := by
                                      have h := A2.mk K O x hT (3) (3) (16)
                                      try rw [show (3) + (16) + 1 + (3) = 23 by lib_nat] at h
                                      try rw [show (3) + (16) + 1 = 20 by lib_nat] at h
                                      try rw [show (3) + (3) = 6 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (7)))))) := by
                                      have h := A2.mk K O x hT (1) (5) (16)
                                      try rw [show (5) + (16) + 1 + (1) = 23 by lib_nat] at h
                                      try rw [show (5) + (16) + 1 = 22 by lib_nat] at h
                                      try rw [show (5) + (1) = 6 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (7) (6) (6)
                                      try rw [show (6) + (6) + 1 + (7) = 20 by lib_nat] at h
                                      try rw [show (6) + (6) + 1 = 13 by lib_nat] at h
                                      try rw [show (6) + (7) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (7) (6) (8)
                                      try rw [show (6) + (8) + 1 + (7) = 22 by lib_nat] at h
                                      try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                                      try rw [show (6) + (7) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (6) (7) (9)
                                      try rw [show (7) + (9) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                      try rw [show (7) + (6) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (4) (9) (9)
                                      try rw [show (9) + (9) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                      try rw [show (9) + (4) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (2) (11) (9)
                                      try rw [show (11) + (9) + 1 + (2) = 23 by lib_nat] at h
                                      try rw [show (11) + (9) + 1 = 21 by lib_nat] at h
                                      try rw [show (11) + (2) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (14))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (25))) (K.neg (K.mul (Zs K x (22)) (Zs K x (7)))))) := by
                                        have h := A2.mk K O x hT (3) (3) (17)
                                        try rw [show (3) + (17) + 1 + (3) = 24 by lib_nat] at h
                                        try rw [show (3) + (17) + 1 = 21 by lib_nat] at h
                                        try rw [show (3) + (3) = 6 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (14)))))) := by
                                        have h := A2.mk K O x hT (7) (6) (7)
                                        try rw [show (6) + (7) + 1 + (7) = 21 by lib_nat] at h
                                        try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                        try rw [show (6) + (7) = 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (14)))))) := by
                                        have h := A2.mk K O x hT (7) (6) (9)
                                        try rw [show (6) + (9) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                        try rw [show (6) + (7) = 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (14)))))) := by
                                        have h := A2.mk K O x hT (7) (6) (11)
                                        try rw [show (6) + (11) + 1 + (7) = 25 by lib_nat] at h
                                        try rw [show (6) + (11) + 1 = 18 by lib_nat] at h
                                        try rw [show (6) + (7) = 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (25))))) := A1.Dn K O x hD (6) (18) (6) (7) (8) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (21)) (Zs K x (14)))))) := by
                                        have h := A2.mk K O x hT (4) (9) (10)
                                        try rw [show (9) + (10) + 1 + (4) = 24 by lib_nat] at h
                                        try rw [show (9) + (10) + 1 = 20 by lib_nat] at h
                                        try rw [show (9) + (4) = 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (14)))))) := by
                                        have h := A2.mk K O x hT (2) (11) (10)
                                        try rw [show (11) + (10) + 1 + (2) = 24 by lib_nat] at h
                                        try rw [show (11) + (10) + 1 = 22 by lib_nat] at h
                                        try rw [show (11) + (2) = 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (14))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (26))) (K.neg (K.mul (Zs K x (23)) (Zs K x (7)))))) := by
                                          have h := A2.mk K O x hT (3) (3) (18)
                                          try rw [show (3) + (18) + 1 + (3) = 25 by lib_nat] at h
                                          try rw [show (3) + (18) + 1 = 22 by lib_nat] at h
                                          try rw [show (3) + (3) = 6 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (14)))))) := by
                                          have h := A2.mk K O x hT (7) (6) (8)
                                          try rw [show (6) + (8) + 1 + (7) = 22 by lib_nat] at h
                                          try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                                          try rw [show (6) + (7) = 13 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (14)))))) := by
                                          have h := A2.mk K O x hT (7) (6) (10)
                                          try rw [show (6) + (10) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (6) + (10) + 1 = 17 by lib_nat] at h
                                          try rw [show (6) + (7) = 13 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (14)))))) := by
                                          have h := A2.mk K O x hT (7) (6) (12)
                                          try rw [show (6) + (12) + 1 + (7) = 26 by lib_nat] at h
                                          try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                          try rw [show (6) + (7) = 13 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (26))))) := A1.Dn K O x hD (6) (19) (6) (7) (8) (25) (26) (27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (26))) (K.neg (K.mul (Zs K x (22)) (Zs K x (14)))))) := by
                                          have h := A2.mk K O x hT (4) (9) (11)
                                          try rw [show (9) + (11) + 1 + (4) = 25 by lib_nat] at h
                                          try rw [show (9) + (11) + 1 = 21 by lib_nat] at h
                                          try rw [show (9) + (4) = 13 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (14)))))) := by
                                          have h := A2.mk K O x hT (2) (11) (11)
                                          try rw [show (11) + (11) + 1 + (2) = 25 by lib_nat] at h
                                          try rw [show (11) + (11) + 1 = 23 by lib_nat] at h
                                          try rw [show (11) + (2) = 13 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (27))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (14))))))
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
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (7) (6) (11)
                                            try rw [show (6) + (11) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (6) + (11) + 1 = 18 by lib_nat] at h
                                            try rw [show (6) + (7) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (7) (6) (13)
                                            try rw [show (6) + (13) + 1 + (7) = 27 by lib_nat] at h
                                            try rw [show (6) + (13) + 1 = 20 by lib_nat] at h
                                            try rw [show (6) + (7) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (27))))) := A1.Dn K O x hD (6) (20) (6) (7) (8) (26) (27) (28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (27))) (K.neg (K.mul (Zs K x (23)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (4) (9) (12)
                                            try rw [show (9) + (12) + 1 + (4) = 26 by lib_nat] at h
                                            try rw [show (9) + (12) + 1 = 22 by lib_nat] at h
                                            try rw [show (9) + (4) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (2) (11) (12)
                                            try rw [show (11) + (12) + 1 + (2) = 26 by lib_nat] at h
                                            try rw [show (11) + (12) + 1 = 24 by lib_nat] at h
                                            try rw [show (11) + (2) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (28))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (14))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (28))) (K.neg (K.mul (Zs K x (25)) (Zs K x (7)))))) := by
                                              have h := A2.mk K O x hT (3) (3) (20)
                                              try rw [show (3) + (20) + 1 + (3) = 27 by lib_nat] at h
                                              try rw [show (3) + (20) + 1 = 24 by lib_nat] at h
                                              try rw [show (3) + (3) = 6 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (7)))))) := by
                                              have h := A2.mk K O x hT (1) (5) (20)
                                              try rw [show (5) + (20) + 1 + (1) = 27 by lib_nat] at h
                                              try rw [show (5) + (20) + 1 = 26 by lib_nat] at h
                                              try rw [show (5) + (1) = 6 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (7) (6) (10)
                                              try rw [show (6) + (10) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (6) + (10) + 1 = 17 by lib_nat] at h
                                              try rw [show (6) + (7) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (7) (6) (12)
                                              try rw [show (6) + (12) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (6) + (12) + 1 = 19 by lib_nat] at h
                                              try rw [show (6) + (7) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (28))) (K.neg (K.mul (Zs K x (22)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (6) (7) (13)
                                              try rw [show (7) + (13) + 1 + (6) = 27 by lib_nat] at h
                                              try rw [show (7) + (13) + 1 = 21 by lib_nat] at h
                                              try rw [show (7) + (6) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (28))) (K.neg (K.mul (Zs K x (24)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (4) (9) (13)
                                              try rw [show (9) + (13) + 1 + (4) = 27 by lib_nat] at h
                                              try rw [show (9) + (13) + 1 = 23 by lib_nat] at h
                                              try rw [show (9) + (4) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (2) (11) (13)
                                              try rw [show (11) + (13) + 1 + (2) = 27 by lib_nat] at h
                                              try rw [show (11) + (13) + 1 = 25 by lib_nat] at h
                                              try rw [show (11) + (2) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                          | succ w =>
                                            rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (w + 29))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 19)) (Zs K x (w + 21))) (Zs K x (w + 23))) (Zs K x (w + 25))) (Zs K x (w + 27))) (Zs K x (14))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (4)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (14)) (Zs K x (w + 19)))))) := by
                                              have h := A2.mk K O x hT (w + 15) (3) (9)
                                              try rw [show (3) + (9) + 1 + (w + 15) = w + 28 by lib_nat] at h
                                              try rw [show (3) + (9) + 1 = 13 by lib_nat] at h
                                              try rw [show (3) + (w + 15) = w + 18 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (14)) (Zs K x (w + 21)))))) := by
                                              have h := A2.mk K O x hT (w + 15) (5) (7)
                                              try rw [show (5) + (7) + 1 + (w + 15) = w + 28 by lib_nat] at h
                                              try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                                              try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (14)) (Zs K x (w + 23)))))) := by
                                              have h := A2.mk K O x hT (w + 15) (7) (5)
                                              try rw [show (7) + (5) + 1 + (w + 15) = w + 28 by lib_nat] at h
                                              try rw [show (7) + (5) + 1 = 13 by lib_nat] at h
                                              try rw [show (7) + (w + 15) = w + 22 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (14)) (Zs K x (w + 25)))))) := by
                                              have h := A2.mk K O x hT (w + 15) (9) (3)
                                              try rw [show (9) + (3) + 1 + (w + 15) = w + 28 by lib_nat] at h
                                              try rw [show (9) + (3) + 1 = 13 by lib_nat] at h
                                              try rw [show (9) + (w + 15) = w + 24 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (14)) (Zs K x (w + 27)))))) := by
                                              have h := A2.mk K O x hT (w + 15) (11) (1)
                                              try rw [show (11) + (1) + 1 + (w + 15) = w + 28 by lib_nat] at h
                                              try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                                              try rw [show (11) + (w + 15) = w + 26 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
              | succ i =>
                cases i with
                | zero =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (16))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (15))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                      have h := A2.mk K O x hT (2) (5) (8)
                      try rw [show (5) + (8) + 1 + (2) = 16 by lib_nat] at h
                      try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                      try rw [show (5) + (2) = 7 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (16))))) := A1.Dn K O x hD (5) (10) (5) (6) (7) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (15)))))) := by
                      have h := A2.mk K O x hT (6) (8) (0)
                      try rw [show (8) + (0) + 1 + (6) = 15 by lib_nat] at h
                      try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                      try rw [show (8) + (6) = 14 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                      have h := A2.mk K O x hT (3) (11) (1)
                      try rw [show (11) + (1) + 1 + (3) = 16 by lib_nat] at h
                      try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                      try rw [show (11) + (3) = 14 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (16))))) := A1.Dn K O x hD (11) (4) (11) (12) (13) (15) (16) (17) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (17))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (15))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (2) (4) (9)
                        try rw [show (4) + (9) + 1 + (2) = 16 by lib_nat] at h
                        try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                        try rw [show (4) + (2) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                        have h := A2.mk K O x hT (2) (6) (7)
                        try rw [show (6) + (7) + 1 + (2) = 16 by lib_nat] at h
                        try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                        try rw [show (6) + (2) = 8 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (6) (8) (1)
                        try rw [show (8) + (1) + 1 + (6) = 16 by lib_nat] at h
                        try rw [show (8) + (1) + 1 = 10 by lib_nat] at h
                        try rw [show (8) + (6) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (4) (10) (1)
                        try rw [show (10) + (1) + 1 + (4) = 16 by lib_nat] at h
                        try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                        try rw [show (10) + (4) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (2) (12) (1)
                        try rw [show (12) + (1) + 1 + (2) = 16 by lib_nat] at h
                        try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                        try rw [show (12) + (2) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (18))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (15))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (3) (4) (9)
                          try rw [show (4) + (9) + 1 + (3) = 17 by lib_nat] at h
                          try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                          try rw [show (4) + (3) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                          have h := A2.mk K O x hT (3) (6) (7)
                          try rw [show (6) + (7) + 1 + (3) = 17 by lib_nat] at h
                          try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                          try rw [show (6) + (3) = 9 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (15)))))) := by
                          have h := A2.mk K O x hT (6) (8) (2)
                          try rw [show (8) + (2) + 1 + (6) = 17 by lib_nat] at h
                          try rw [show (8) + (2) + 1 = 11 by lib_nat] at h
                          try rw [show (8) + (6) = 14 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                          have h := A2.mk K O x hT (4) (10) (2)
                          try rw [show (10) + (2) + 1 + (4) = 17 by lib_nat] at h
                          try rw [show (10) + (2) + 1 = 13 by lib_nat] at h
                          try rw [show (10) + (4) = 14 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (3) (12) (1)
                          try rw [show (12) + (1) + 1 + (3) = 17 by lib_nat] at h
                          try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                          try rw [show (12) + (3) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (15))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (4) (4) (9)
                            try rw [show (4) + (9) + 1 + (4) = 18 by lib_nat] at h
                            try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                            try rw [show (4) + (4) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (4) (6) (7)
                            try rw [show (6) + (7) + 1 + (4) = 18 by lib_nat] at h
                            try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                            try rw [show (6) + (4) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (15)))))) := by
                            have h := A2.mk K O x hT (6) (8) (3)
                            try rw [show (8) + (3) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (8) + (3) + 1 = 12 by lib_nat] at h
                            try rw [show (8) + (6) = 14 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15)))))) := by
                            have h := A2.mk K O x hT (4) (10) (3)
                            try rw [show (10) + (3) + 1 + (4) = 18 by lib_nat] at h
                            try rw [show (10) + (3) + 1 = 14 by lib_nat] at h
                            try rw [show (10) + (4) = 14 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (4) (12) (1)
                            try rw [show (12) + (1) + 1 + (4) = 18 by lib_nat] at h
                            try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                            try rw [show (12) + (4) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (15))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (5) (4) (9)
                              try rw [show (4) + (9) + 1 + (5) = 19 by lib_nat] at h
                              try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                              try rw [show (4) + (5) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12)))))) := by
                              have h := A2.mk K O x hT (5) (6) (7)
                              try rw [show (6) + (7) + 1 + (5) = 19 by lib_nat] at h
                              try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                              try rw [show (6) + (5) = 11 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                              have h := A2.mk K O x hT (6) (8) (4)
                              try rw [show (8) + (4) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (8) + (4) + 1 = 13 by lib_nat] at h
                              try rw [show (8) + (6) = 14 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16)))))) := by
                              have h := A2.mk K O x hT (5) (10) (3)
                              try rw [show (10) + (3) + 1 + (5) = 19 by lib_nat] at h
                              try rw [show (10) + (3) + 1 = 14 by lib_nat] at h
                              try rw [show (10) + (5) = 15 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (5) (12) (1)
                              try rw [show (12) + (1) + 1 + (5) = 19 by lib_nat] at h
                              try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                              try rw [show (12) + (5) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (15))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (6) (4) (9)
                                try rw [show (4) + (9) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                try rw [show (4) + (6) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (6) (6) (7)
                                try rw [show (6) + (7) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                try rw [show (6) + (6) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15)))))) := by
                                have h := A2.mk K O x hT (6) (8) (5)
                                try rw [show (8) + (5) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (8) + (5) + 1 = 14 by lib_nat] at h
                                try rw [show (8) + (6) = 14 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (17)))))) := by
                                have h := A2.mk K O x hT (6) (10) (3)
                                try rw [show (10) + (3) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (10) + (3) + 1 = 14 by lib_nat] at h
                                try rw [show (10) + (6) = 16 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (6) (12) (1)
                                try rw [show (12) + (1) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                                try rw [show (12) + (6) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (15))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (7) (4) (9)
                                  try rw [show (4) + (9) + 1 + (7) = 21 by lib_nat] at h
                                  try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                  try rw [show (4) + (7) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (7) (6) (7)
                                  try rw [show (6) + (7) + 1 + (7) = 21 by lib_nat] at h
                                  try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                  try rw [show (6) + (7) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16)))))) := by
                                  have h := A2.mk K O x hT (7) (8) (5)
                                  try rw [show (8) + (5) + 1 + (7) = 21 by lib_nat] at h
                                  try rw [show (8) + (5) + 1 = 14 by lib_nat] at h
                                  try rw [show (8) + (7) = 15 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (18)))))) := by
                                  have h := A2.mk K O x hT (7) (10) (3)
                                  try rw [show (10) + (3) + 1 + (7) = 21 by lib_nat] at h
                                  try rw [show (10) + (3) + 1 = 14 by lib_nat] at h
                                  try rw [show (10) + (7) = 17 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (7) (12) (1)
                                  try rw [show (12) + (1) + 1 + (7) = 21 by lib_nat] at h
                                  try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                                  try rw [show (12) + (7) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (15))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (8)
                                    try rw [show (5) + (8) + 1 + (7) = 21 by lib_nat] at h
                                    try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (10)
                                    try rw [show (5) + (10) + 1 + (7) = 23 by lib_nat] at h
                                    try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (6))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (23))))) := A1.Dn K O x hD (5) (17) (5) (6) (7) (22) (23) (24) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (15)))))) := by
                                    have h := A2.mk K O x hT (6) (8) (7)
                                    try rw [show (8) + (7) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                    try rw [show (8) + (6) = 14 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (15)))))) := by
                                    have h := A2.mk K O x hT (4) (10) (7)
                                    try rw [show (10) + (7) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                    try rw [show (10) + (4) = 14 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15)))))) := by
                                    have h := A2.mk K O x hT (2) (12) (1)
                                    try rw [show (12) + (1) + 1 + (2) = 16 by lib_nat] at h
                                    try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                                    try rw [show (12) + (2) = 14 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (23))) (K.neg (K.mul (Zs K x (21)) (Zs K x (15)))))) := by
                                    have h := A2.mk K O x hT (2) (12) (7)
                                    try rw [show (12) + (7) + 1 + (2) = 22 by lib_nat] at h
                                    try rw [show (12) + (7) + 1 = 20 by lib_nat] at h
                                    try rw [show (12) + (2) = 14 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (15))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (7)))))) := by
                                      have h := A2.mk K O x hT (2) (4) (16)
                                      try rw [show (4) + (16) + 1 + (2) = 23 by lib_nat] at h
                                      try rw [show (4) + (16) + 1 = 21 by lib_nat] at h
                                      try rw [show (4) + (2) = 6 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (7) (6) (7)
                                      try rw [show (6) + (7) + 1 + (7) = 21 by lib_nat] at h
                                      try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                      try rw [show (6) + (7) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (7) (6) (9)
                                      try rw [show (6) + (9) + 1 + (7) = 23 by lib_nat] at h
                                      try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                      try rw [show (6) + (7) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (16)))))) := by
                                      have h := A2.mk K O x hT (7) (8) (7)
                                      try rw [show (8) + (7) + 1 + (7) = 23 by lib_nat] at h
                                      try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                      try rw [show (8) + (7) = 15 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (15)))))) := by
                                      have h := A2.mk K O x hT (4) (10) (8)
                                      try rw [show (10) + (8) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (10) + (8) + 1 = 19 by lib_nat] at h
                                      try rw [show (10) + (4) = 14 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (15)))))) := by
                                      have h := A2.mk K O x hT (2) (12) (8)
                                      try rw [show (12) + (8) + 1 + (2) = 23 by lib_nat] at h
                                      try rw [show (12) + (8) + 1 = 21 by lib_nat] at h
                                      try rw [show (12) + (2) = 14 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (17))))) := A1.Dn K O x hD (14) (2) (14) (15) (16) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (15))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (25))) (K.neg (K.mul (Zs K x (22)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (3) (4) (16)
                                        try rw [show (4) + (16) + 1 + (3) = 24 by lib_nat] at h
                                        try rw [show (4) + (16) + 1 = 21 by lib_nat] at h
                                        try rw [show (4) + (3) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (1) (6) (16)
                                        try rw [show (6) + (16) + 1 + (1) = 24 by lib_nat] at h
                                        try rw [show (6) + (16) + 1 = 23 by lib_nat] at h
                                        try rw [show (6) + (1) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (7) (7) (6)
                                        try rw [show (7) + (6) + 1 + (7) = 21 by lib_nat] at h
                                        try rw [show (7) + (6) + 1 = 14 by lib_nat] at h
                                        try rw [show (7) + (7) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (7) (7) (8)
                                        try rw [show (7) + (8) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                                        try rw [show (7) + (7) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (6) (8) (9)
                                        try rw [show (8) + (9) + 1 + (6) = 24 by lib_nat] at h
                                        try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                        try rw [show (8) + (6) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (25))) (K.neg (K.mul (Zs K x (21)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (4) (10) (9)
                                        try rw [show (10) + (9) + 1 + (4) = 24 by lib_nat] at h
                                        try rw [show (10) + (9) + 1 = 20 by lib_nat] at h
                                        try rw [show (10) + (4) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (2) (12) (9)
                                        try rw [show (12) + (9) + 1 + (2) = 24 by lib_nat] at h
                                        try rw [show (12) + (9) + 1 = 22 by lib_nat] at h
                                        try rw [show (12) + (2) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (15))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (26))) (K.neg (K.mul (Zs K x (23)) (Zs K x (8)))))) := by
                                          have h := A2.mk K O x hT (3) (4) (17)
                                          try rw [show (4) + (17) + 1 + (3) = 25 by lib_nat] at h
                                          try rw [show (4) + (17) + 1 = 22 by lib_nat] at h
                                          try rw [show (4) + (3) = 7 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (8)))))) := by
                                          have h := A2.mk K O x hT (1) (6) (17)
                                          try rw [show (6) + (17) + 1 + (1) = 25 by lib_nat] at h
                                          try rw [show (6) + (17) + 1 = 24 by lib_nat] at h
                                          try rw [show (6) + (1) = 7 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15)))))) := by
                                          have h := A2.mk K O x hT (7) (7) (7)
                                          try rw [show (7) + (7) + 1 + (7) = 22 by lib_nat] at h
                                          try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                          try rw [show (7) + (7) = 14 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (15)))))) := by
                                          have h := A2.mk K O x hT (7) (7) (9)
                                          try rw [show (7) + (9) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                          try rw [show (7) + (7) = 14 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (26))) (K.neg (K.mul (Zs K x (20)) (Zs K x (15)))))) := by
                                          have h := A2.mk K O x hT (6) (8) (10)
                                          try rw [show (8) + (10) + 1 + (6) = 25 by lib_nat] at h
                                          try rw [show (8) + (10) + 1 = 19 by lib_nat] at h
                                          try rw [show (8) + (6) = 14 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (22)) (Zs K x (15)))))) := by
                                          have h := A2.mk K O x hT (4) (10) (10)
                                          try rw [show (10) + (10) + 1 + (4) = 25 by lib_nat] at h
                                          try rw [show (10) + (10) + 1 = 21 by lib_nat] at h
                                          try rw [show (10) + (4) = 14 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (15)))))) := by
                                          have h := A2.mk K O x hT (2) (12) (10)
                                          try rw [show (12) + (10) + 1 + (2) = 25 by lib_nat] at h
                                          try rw [show (12) + (10) + 1 = 23 by lib_nat] at h
                                          try rw [show (12) + (2) = 14 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (27))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (15))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (27))) (K.neg (K.mul (Zs K x (24)) (Zs K x (8)))))) := by
                                            have h := A2.mk K O x hT (3) (4) (18)
                                            try rw [show (4) + (18) + 1 + (3) = 26 by lib_nat] at h
                                            try rw [show (4) + (18) + 1 = 23 by lib_nat] at h
                                            try rw [show (4) + (3) = 7 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (15)))))) := by
                                            have h := A2.mk K O x hT (7) (7) (8)
                                            try rw [show (7) + (8) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                                            try rw [show (7) + (7) = 14 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (15)))))) := by
                                            have h := A2.mk K O x hT (7) (7) (10)
                                            try rw [show (7) + (10) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (7) + (10) + 1 = 18 by lib_nat] at h
                                            try rw [show (7) + (7) = 14 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (15)))))) := by
                                            have h := A2.mk K O x hT (7) (7) (12)
                                            try rw [show (7) + (12) + 1 + (7) = 27 by lib_nat] at h
                                            try rw [show (7) + (12) + 1 = 20 by lib_nat] at h
                                            try rw [show (7) + (7) = 14 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (27))))) := A1.Dn K O x hD (7) (19) (7) (8) (9) (26) (27) (28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (27))) (K.neg (K.mul (Zs K x (23)) (Zs K x (15)))))) := by
                                            have h := A2.mk K O x hT (4) (10) (11)
                                            try rw [show (10) + (11) + 1 + (4) = 26 by lib_nat] at h
                                            try rw [show (10) + (11) + 1 = 22 by lib_nat] at h
                                            try rw [show (10) + (4) = 14 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (15)))))) := by
                                            have h := A2.mk K O x hT (2) (12) (11)
                                            try rw [show (12) + (11) + 1 + (2) = 26 by lib_nat] at h
                                            try rw [show (12) + (11) + 1 = 24 by lib_nat] at h
                                            try rw [show (12) + (2) = 14 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (28))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (15))))))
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
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (7) (7) (11)
                                              try rw [show (7) + (11) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (7) + (11) + 1 = 19 by lib_nat] at h
                                              try rw [show (7) + (7) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (7) (7) (13)
                                              try rw [show (7) + (13) + 1 + (7) = 28 by lib_nat] at h
                                              try rw [show (7) + (13) + 1 = 21 by lib_nat] at h
                                              try rw [show (7) + (7) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (27)) (Zs K x (29))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (28))))) := A1.Dn K O x hD (7) (20) (7) (8) (9) (27) (28) (29) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (28))) (K.neg (K.mul (Zs K x (24)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (4) (10) (12)
                                              try rw [show (10) + (12) + 1 + (4) = 27 by lib_nat] at h
                                              try rw [show (10) + (12) + 1 = 23 by lib_nat] at h
                                              try rw [show (10) + (4) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (2) (12) (12)
                                              try rw [show (12) + (12) + 1 + (2) = 27 by lib_nat] at h
                                              try rw [show (12) + (12) + 1 = 25 by lib_nat] at h
                                              try rw [show (12) + (2) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (29))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (15))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (29))) (K.neg (K.mul (Zs K x (26)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (3) (4) (20)
                                                try rw [show (4) + (20) + 1 + (3) = 28 by lib_nat] at h
                                                try rw [show (4) + (20) + 1 = 25 by lib_nat] at h
                                                try rw [show (4) + (3) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (8)))))) := by
                                                have h := A2.mk K O x hT (1) (6) (20)
                                                try rw [show (6) + (20) + 1 + (1) = 28 by lib_nat] at h
                                                try rw [show (6) + (20) + 1 = 27 by lib_nat] at h
                                                try rw [show (6) + (1) = 7 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (7) (7) (10)
                                                try rw [show (7) + (10) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (7) + (10) + 1 = 18 by lib_nat] at h
                                                try rw [show (7) + (7) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (7) (7) (12)
                                                try rw [show (7) + (12) + 1 + (7) = 27 by lib_nat] at h
                                                try rw [show (7) + (12) + 1 = 20 by lib_nat] at h
                                                try rw [show (7) + (7) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (29))) (K.neg (K.mul (Zs K x (23)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (6) (8) (13)
                                                try rw [show (8) + (13) + 1 + (6) = 28 by lib_nat] at h
                                                try rw [show (8) + (13) + 1 = 22 by lib_nat] at h
                                                try rw [show (8) + (6) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (29))) (K.neg (K.mul (Zs K x (25)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (4) (10) (13)
                                                try rw [show (10) + (13) + 1 + (4) = 28 by lib_nat] at h
                                                try rw [show (10) + (13) + 1 = 24 by lib_nat] at h
                                                try rw [show (10) + (4) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (29))) (K.neg (K.mul (Zs K x (27)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (2) (12) (13)
                                                try rw [show (12) + (13) + 1 + (2) = 28 by lib_nat] at h
                                                try rw [show (12) + (13) + 1 = 26 by lib_nat] at h
                                                try rw [show (12) + (2) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                            | succ w =>
                                              rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (w + 30))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 20)) (Zs K x (w + 22))) (Zs K x (w + 24))) (Zs K x (w + 26))) (Zs K x (w + 28))) (Zs K x (15))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (5)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (15)) (Zs K x (w + 20)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (4) (9)
                                                try rw [show (4) + (9) + 1 + (w + 15) = w + 29 by lib_nat] at h
                                                try rw [show (4) + (9) + 1 = 14 by lib_nat] at h
                                                try rw [show (4) + (w + 15) = w + 19 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (15)) (Zs K x (w + 22)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (6) (7)
                                                try rw [show (6) + (7) + 1 + (w + 15) = w + 29 by lib_nat] at h
                                                try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                                                try rw [show (6) + (w + 15) = w + 21 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (15)) (Zs K x (w + 24)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (8) (5)
                                                try rw [show (8) + (5) + 1 + (w + 15) = w + 29 by lib_nat] at h
                                                try rw [show (8) + (5) + 1 = 14 by lib_nat] at h
                                                try rw [show (8) + (w + 15) = w + 23 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (15)) (Zs K x (w + 26)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (10) (3)
                                                try rw [show (10) + (3) + 1 + (w + 15) = w + 29 by lib_nat] at h
                                                try rw [show (10) + (3) + 1 = 14 by lib_nat] at h
                                                try rw [show (10) + (w + 15) = w + 25 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (15)) (Zs K x (w + 28)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (12) (1)
                                                try rw [show (12) + (1) + 1 + (w + 15) = w + 29 by lib_nat] at h
                                                try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                                                try rw [show (12) + (w + 15) = w + 27 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                | succ i =>
                  cases i with
                  | zero =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (17))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (16))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                        have h := A2.mk K O x hT (2) (6) (8)
                        try rw [show (6) + (8) + 1 + (2) = 17 by lib_nat] at h
                        try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                        try rw [show (6) + (2) = 8 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (17))))) := A1.Dn K O x hD (6) (10) (6) (7) (8) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (16)))))) := by
                        have h := A2.mk K O x hT (6) (9) (0)
                        try rw [show (9) + (0) + 1 + (6) = 16 by lib_nat] at h
                        try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                        try rw [show (9) + (6) = 15 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16)))))) := by
                        have h := A2.mk K O x hT (3) (12) (1)
                        try rw [show (12) + (1) + 1 + (3) = 17 by lib_nat] at h
                        try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                        try rw [show (12) + (3) = 15 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (17))))) := A1.Dn K O x hD (12) (4) (12) (13) (14) (16) (17) (18) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (18))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (16))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (2) (5) (9)
                          try rw [show (5) + (9) + 1 + (2) = 17 by lib_nat] at h
                          try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                          try rw [show (5) + (2) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                          have h := A2.mk K O x hT (2) (7) (7)
                          try rw [show (7) + (7) + 1 + (2) = 17 by lib_nat] at h
                          try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                          try rw [show (7) + (2) = 9 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (6) (9) (1)
                          try rw [show (9) + (1) + 1 + (6) = 17 by lib_nat] at h
                          try rw [show (9) + (1) + 1 = 11 by lib_nat] at h
                          try rw [show (9) + (6) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (4) (11) (1)
                          try rw [show (11) + (1) + 1 + (4) = 17 by lib_nat] at h
                          try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                          try rw [show (11) + (4) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (2) (13) (1)
                          try rw [show (13) + (1) + 1 + (2) = 17 by lib_nat] at h
                          try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                          try rw [show (13) + (2) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (16))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (3) (5) (9)
                            try rw [show (5) + (9) + 1 + (3) = 18 by lib_nat] at h
                            try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                            try rw [show (5) + (3) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (3) (7) (7)
                            try rw [show (7) + (7) + 1 + (3) = 18 by lib_nat] at h
                            try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                            try rw [show (7) + (3) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (16)))))) := by
                            have h := A2.mk K O x hT (6) (9) (2)
                            try rw [show (9) + (2) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (9) + (2) + 1 = 12 by lib_nat] at h
                            try rw [show (9) + (6) = 15 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16)))))) := by
                            have h := A2.mk K O x hT (4) (11) (2)
                            try rw [show (11) + (2) + 1 + (4) = 18 by lib_nat] at h
                            try rw [show (11) + (2) + 1 = 14 by lib_nat] at h
                            try rw [show (11) + (4) = 15 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (3) (13) (1)
                            try rw [show (13) + (1) + 1 + (3) = 18 by lib_nat] at h
                            try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                            try rw [show (13) + (3) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (16))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (4) (5) (9)
                              try rw [show (5) + (9) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                              try rw [show (5) + (4) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                              have h := A2.mk K O x hT (4) (7) (7)
                              try rw [show (7) + (7) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                              try rw [show (7) + (4) = 11 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (16)))))) := by
                              have h := A2.mk K O x hT (6) (9) (3)
                              try rw [show (9) + (3) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (9) + (3) + 1 = 13 by lib_nat] at h
                              try rw [show (9) + (6) = 15 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16)))))) := by
                              have h := A2.mk K O x hT (4) (11) (3)
                              try rw [show (11) + (3) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (11) + (3) + 1 = 15 by lib_nat] at h
                              try rw [show (11) + (4) = 15 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (4) (13) (1)
                              try rw [show (13) + (1) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                              try rw [show (13) + (4) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (16))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (5) (5) (9)
                                try rw [show (5) + (9) + 1 + (5) = 20 by lib_nat] at h
                                try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                try rw [show (5) + (5) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (5) (7) (7)
                                try rw [show (7) + (7) + 1 + (5) = 20 by lib_nat] at h
                                try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                try rw [show (7) + (5) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16)))))) := by
                                have h := A2.mk K O x hT (6) (9) (4)
                                try rw [show (9) + (4) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (9) + (4) + 1 = 14 by lib_nat] at h
                                try rw [show (9) + (6) = 15 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17)))))) := by
                                have h := A2.mk K O x hT (5) (11) (3)
                                try rw [show (11) + (3) + 1 + (5) = 20 by lib_nat] at h
                                try rw [show (11) + (3) + 1 = 15 by lib_nat] at h
                                try rw [show (11) + (5) = 16 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (5) (13) (1)
                                try rw [show (13) + (1) + 1 + (5) = 20 by lib_nat] at h
                                try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                                try rw [show (13) + (5) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (16))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (6) (5) (9)
                                  try rw [show (5) + (9) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                  try rw [show (5) + (6) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (6) (7) (7)
                                  try rw [show (7) + (7) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                  try rw [show (7) + (6) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16)))))) := by
                                  have h := A2.mk K O x hT (6) (9) (5)
                                  try rw [show (9) + (5) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (9) + (5) + 1 = 15 by lib_nat] at h
                                  try rw [show (9) + (6) = 15 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (18)))))) := by
                                  have h := A2.mk K O x hT (6) (11) (3)
                                  try rw [show (11) + (3) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (11) + (3) + 1 = 15 by lib_nat] at h
                                  try rw [show (11) + (6) = 17 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (6) (13) (1)
                                  try rw [show (13) + (1) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                                  try rw [show (13) + (6) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (16))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (7) (5) (9)
                                    try rw [show (5) + (9) + 1 + (7) = 22 by lib_nat] at h
                                    try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                    try rw [show (5) + (7) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15)))))) := by
                                    have h := A2.mk K O x hT (7) (7) (7)
                                    try rw [show (7) + (7) + 1 + (7) = 22 by lib_nat] at h
                                    try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                    try rw [show (7) + (7) = 14 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17)))))) := by
                                    have h := A2.mk K O x hT (7) (9) (5)
                                    try rw [show (9) + (5) + 1 + (7) = 22 by lib_nat] at h
                                    try rw [show (9) + (5) + 1 = 15 by lib_nat] at h
                                    try rw [show (9) + (7) = 16 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (19)))))) := by
                                    have h := A2.mk K O x hT (7) (11) (3)
                                    try rw [show (11) + (3) + 1 + (7) = 22 by lib_nat] at h
                                    try rw [show (11) + (3) + 1 = 15 by lib_nat] at h
                                    try rw [show (11) + (7) = 18 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (21)))))) := by
                                    have h := A2.mk K O x hT (7) (13) (1)
                                    try rw [show (13) + (1) + 1 + (7) = 22 by lib_nat] at h
                                    try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                                    try rw [show (13) + (7) = 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (16))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (7) (6) (8)
                                      try rw [show (6) + (8) + 1 + (7) = 22 by lib_nat] at h
                                      try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                                      try rw [show (6) + (7) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (7) (6) (10)
                                      try rw [show (6) + (10) + 1 + (7) = 24 by lib_nat] at h
                                      try rw [show (6) + (10) + 1 = 17 by lib_nat] at h
                                      try rw [show (6) + (7) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (7))) (K.neg (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (24))))) := A1.Dn K O x hD (6) (17) (6) (7) (8) (23) (24) (25) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (16)))))) := by
                                      have h := A2.mk K O x hT (6) (9) (7)
                                      try rw [show (9) + (7) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                      try rw [show (9) + (6) = 15 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (16)))))) := by
                                      have h := A2.mk K O x hT (4) (11) (7)
                                      try rw [show (11) + (7) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                      try rw [show (11) + (4) = 15 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16)))))) := by
                                      have h := A2.mk K O x hT (2) (13) (1)
                                      try rw [show (13) + (1) + 1 + (2) = 17 by lib_nat] at h
                                      try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                                      try rw [show (13) + (2) = 15 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (24))) (K.neg (K.mul (Zs K x (22)) (Zs K x (16)))))) := by
                                      have h := A2.mk K O x hT (2) (13) (7)
                                      try rw [show (13) + (7) + 1 + (2) = 23 by lib_nat] at h
                                      try rw [show (13) + (7) + 1 = 21 by lib_nat] at h
                                      try rw [show (13) + (2) = 15 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (16))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (8)))))) := by
                                        have h := A2.mk K O x hT (2) (5) (16)
                                        try rw [show (5) + (16) + 1 + (2) = 24 by lib_nat] at h
                                        try rw [show (5) + (16) + 1 = 22 by lib_nat] at h
                                        try rw [show (5) + (2) = 7 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (7) (7) (7)
                                        try rw [show (7) + (7) + 1 + (7) = 22 by lib_nat] at h
                                        try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                        try rw [show (7) + (7) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (7) (7) (9)
                                        try rw [show (7) + (9) + 1 + (7) = 24 by lib_nat] at h
                                        try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                        try rw [show (7) + (7) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (17)))))) := by
                                        have h := A2.mk K O x hT (7) (9) (7)
                                        try rw [show (9) + (7) + 1 + (7) = 24 by lib_nat] at h
                                        try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                        try rw [show (9) + (7) = 16 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (25))) (K.neg (K.mul (Zs K x (21)) (Zs K x (16)))))) := by
                                        have h := A2.mk K O x hT (4) (11) (8)
                                        try rw [show (11) + (8) + 1 + (4) = 24 by lib_nat] at h
                                        try rw [show (11) + (8) + 1 = 20 by lib_nat] at h
                                        try rw [show (11) + (4) = 15 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (16)))))) := by
                                        have h := A2.mk K O x hT (2) (13) (8)
                                        try rw [show (13) + (8) + 1 + (2) = 24 by lib_nat] at h
                                        try rw [show (13) + (8) + 1 = 22 by lib_nat] at h
                                        try rw [show (13) + (2) = 15 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (18))))) := A1.Dn K O x hD (15) (2) (15) (16) (17) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (16))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (26))) (K.neg (K.mul (Zs K x (23)) (Zs K x (9)))))) := by
                                          have h := A2.mk K O x hT (3) (5) (16)
                                          try rw [show (5) + (16) + 1 + (3) = 25 by lib_nat] at h
                                          try rw [show (5) + (16) + 1 = 22 by lib_nat] at h
                                          try rw [show (5) + (3) = 8 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (9)))))) := by
                                          have h := A2.mk K O x hT (1) (7) (16)
                                          try rw [show (7) + (16) + 1 + (1) = 25 by lib_nat] at h
                                          try rw [show (7) + (16) + 1 = 24 by lib_nat] at h
                                          try rw [show (7) + (1) = 8 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (7) (8) (6)
                                          try rw [show (8) + (6) + 1 + (7) = 22 by lib_nat] at h
                                          try rw [show (8) + (6) + 1 = 15 by lib_nat] at h
                                          try rw [show (8) + (7) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (7) (8) (8)
                                          try rw [show (8) + (8) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (8) + (8) + 1 = 17 by lib_nat] at h
                                          try rw [show (8) + (7) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (26))) (K.neg (K.mul (Zs K x (20)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (6) (9) (9)
                                          try rw [show (9) + (9) + 1 + (6) = 25 by lib_nat] at h
                                          try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                          try rw [show (9) + (6) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (26))) (K.neg (K.mul (Zs K x (22)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (4) (11) (9)
                                          try rw [show (11) + (9) + 1 + (4) = 25 by lib_nat] at h
                                          try rw [show (11) + (9) + 1 = 21 by lib_nat] at h
                                          try rw [show (11) + (4) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (2) (13) (9)
                                          try rw [show (13) + (9) + 1 + (2) = 25 by lib_nat] at h
                                          try rw [show (13) + (9) + 1 = 23 by lib_nat] at h
                                          try rw [show (13) + (2) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (27))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (16))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (27))) (K.neg (K.mul (Zs K x (24)) (Zs K x (9)))))) := by
                                            have h := A2.mk K O x hT (3) (5) (17)
                                            try rw [show (5) + (17) + 1 + (3) = 26 by lib_nat] at h
                                            try rw [show (5) + (17) + 1 = 23 by lib_nat] at h
                                            try rw [show (5) + (3) = 8 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (9)))))) := by
                                            have h := A2.mk K O x hT (1) (7) (17)
                                            try rw [show (7) + (17) + 1 + (1) = 26 by lib_nat] at h
                                            try rw [show (7) + (17) + 1 = 25 by lib_nat] at h
                                            try rw [show (7) + (1) = 8 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (16)))))) := by
                                            have h := A2.mk K O x hT (7) (8) (7)
                                            try rw [show (8) + (7) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                            try rw [show (8) + (7) = 15 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (16)))))) := by
                                            have h := A2.mk K O x hT (7) (8) (9)
                                            try rw [show (8) + (9) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                            try rw [show (8) + (7) = 15 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (27))) (K.neg (K.mul (Zs K x (21)) (Zs K x (16)))))) := by
                                            have h := A2.mk K O x hT (6) (9) (10)
                                            try rw [show (9) + (10) + 1 + (6) = 26 by lib_nat] at h
                                            try rw [show (9) + (10) + 1 = 20 by lib_nat] at h
                                            try rw [show (9) + (6) = 15 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (23)) (Zs K x (16)))))) := by
                                            have h := A2.mk K O x hT (4) (11) (10)
                                            try rw [show (11) + (10) + 1 + (4) = 26 by lib_nat] at h
                                            try rw [show (11) + (10) + 1 = 22 by lib_nat] at h
                                            try rw [show (11) + (4) = 15 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (16)))))) := by
                                            have h := A2.mk K O x hT (2) (13) (10)
                                            try rw [show (13) + (10) + 1 + (2) = 26 by lib_nat] at h
                                            try rw [show (13) + (10) + 1 = 24 by lib_nat] at h
                                            try rw [show (13) + (2) = 15 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (28))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (16))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (28))) (K.neg (K.mul (Zs K x (25)) (Zs K x (9)))))) := by
                                              have h := A2.mk K O x hT (3) (5) (18)
                                              try rw [show (5) + (18) + 1 + (3) = 27 by lib_nat] at h
                                              try rw [show (5) + (18) + 1 = 24 by lib_nat] at h
                                              try rw [show (5) + (3) = 8 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (16)))))) := by
                                              have h := A2.mk K O x hT (7) (8) (8)
                                              try rw [show (8) + (8) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (8) + (8) + 1 = 17 by lib_nat] at h
                                              try rw [show (8) + (7) = 15 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (16)))))) := by
                                              have h := A2.mk K O x hT (7) (8) (10)
                                              try rw [show (8) + (10) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (8) + (10) + 1 = 19 by lib_nat] at h
                                              try rw [show (8) + (7) = 15 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (16)))))) := by
                                              have h := A2.mk K O x hT (7) (8) (12)
                                              try rw [show (8) + (12) + 1 + (7) = 28 by lib_nat] at h
                                              try rw [show (8) + (12) + 1 = 21 by lib_nat] at h
                                              try rw [show (8) + (7) = 15 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (27)) (Zs K x (29))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (28))))) := A1.Dn K O x hD (8) (19) (8) (9) (10) (27) (28) (29) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (28))) (K.neg (K.mul (Zs K x (24)) (Zs K x (16)))))) := by
                                              have h := A2.mk K O x hT (4) (11) (11)
                                              try rw [show (11) + (11) + 1 + (4) = 27 by lib_nat] at h
                                              try rw [show (11) + (11) + 1 = 23 by lib_nat] at h
                                              try rw [show (11) + (4) = 15 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (16)))))) := by
                                              have h := A2.mk K O x hT (2) (13) (11)
                                              try rw [show (13) + (11) + 1 + (2) = 27 by lib_nat] at h
                                              try rw [show (13) + (11) + 1 = 25 by lib_nat] at h
                                              try rw [show (13) + (2) = 15 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (29))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (16))))))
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
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (7) (8) (11)
                                                try rw [show (8) + (11) + 1 + (7) = 27 by lib_nat] at h
                                                try rw [show (8) + (11) + 1 = 20 by lib_nat] at h
                                                try rw [show (8) + (7) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (7) (8) (13)
                                                try rw [show (8) + (13) + 1 + (7) = 29 by lib_nat] at h
                                                try rw [show (8) + (13) + 1 = 22 by lib_nat] at h
                                                try rw [show (8) + (7) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (28)) (Zs K x (30))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (29))))) := A1.Dn K O x hD (8) (20) (8) (9) (10) (28) (29) (30) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (29))) (K.neg (K.mul (Zs K x (25)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (4) (11) (12)
                                                try rw [show (11) + (12) + 1 + (4) = 28 by lib_nat] at h
                                                try rw [show (11) + (12) + 1 = 24 by lib_nat] at h
                                                try rw [show (11) + (4) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (29))) (K.neg (K.mul (Zs K x (27)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (2) (13) (12)
                                                try rw [show (13) + (12) + 1 + (2) = 28 by lib_nat] at h
                                                try rw [show (13) + (12) + 1 = 26 by lib_nat] at h
                                                try rw [show (13) + (2) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (30))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (16))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (30))) (K.neg (K.mul (Zs K x (27)) (Zs K x (9)))))) := by
                                                  have h := A2.mk K O x hT (3) (5) (20)
                                                  try rw [show (5) + (20) + 1 + (3) = 29 by lib_nat] at h
                                                  try rw [show (5) + (20) + 1 = 26 by lib_nat] at h
                                                  try rw [show (5) + (3) = 8 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (9)))))) := by
                                                  have h := A2.mk K O x hT (1) (7) (20)
                                                  try rw [show (7) + (20) + 1 + (1) = 29 by lib_nat] at h
                                                  try rw [show (7) + (20) + 1 = 28 by lib_nat] at h
                                                  try rw [show (7) + (1) = 8 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (7) (8) (10)
                                                  try rw [show (8) + (10) + 1 + (7) = 26 by lib_nat] at h
                                                  try rw [show (8) + (10) + 1 = 19 by lib_nat] at h
                                                  try rw [show (8) + (7) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (7) (8) (12)
                                                  try rw [show (8) + (12) + 1 + (7) = 28 by lib_nat] at h
                                                  try rw [show (8) + (12) + 1 = 21 by lib_nat] at h
                                                  try rw [show (8) + (7) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (30))) (K.neg (K.mul (Zs K x (24)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (6) (9) (13)
                                                  try rw [show (9) + (13) + 1 + (6) = 29 by lib_nat] at h
                                                  try rw [show (9) + (13) + 1 = 23 by lib_nat] at h
                                                  try rw [show (9) + (6) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (30))) (K.neg (K.mul (Zs K x (26)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (4) (11) (13)
                                                  try rw [show (11) + (13) + 1 + (4) = 29 by lib_nat] at h
                                                  try rw [show (11) + (13) + 1 = 25 by lib_nat] at h
                                                  try rw [show (11) + (4) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (30))) (K.neg (K.mul (Zs K x (28)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (2) (13) (13)
                                                  try rw [show (13) + (13) + 1 + (2) = 29 by lib_nat] at h
                                                  try rw [show (13) + (13) + 1 = 27 by lib_nat] at h
                                                  try rw [show (13) + (2) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                              | succ w =>
                                                rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (w + 31))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 21)) (Zs K x (w + 23))) (Zs K x (w + 25))) (Zs K x (w + 27))) (Zs K x (w + 29))) (Zs K x (16))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (16)) (Zs K x (w + 21)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (5) (9)
                                                  try rw [show (5) + (9) + 1 + (w + 15) = w + 30 by lib_nat] at h
                                                  try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                                                  try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (16)) (Zs K x (w + 23)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (7) (7)
                                                  try rw [show (7) + (7) + 1 + (w + 15) = w + 30 by lib_nat] at h
                                                  try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                                                  try rw [show (7) + (w + 15) = w + 22 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (16)) (Zs K x (w + 25)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (9) (5)
                                                  try rw [show (9) + (5) + 1 + (w + 15) = w + 30 by lib_nat] at h
                                                  try rw [show (9) + (5) + 1 = 15 by lib_nat] at h
                                                  try rw [show (9) + (w + 15) = w + 24 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (16)) (Zs K x (w + 27)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (11) (3)
                                                  try rw [show (11) + (3) + 1 + (w + 15) = w + 30 by lib_nat] at h
                                                  try rw [show (11) + (3) + 1 = 15 by lib_nat] at h
                                                  try rw [show (11) + (w + 15) = w + 26 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (16)) (Zs K x (w + 29)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (13) (1)
                                                  try rw [show (13) + (1) + 1 + (w + 15) = w + 30 by lib_nat] at h
                                                  try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                                                  try rw [show (13) + (w + 15) = w + 28 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                  | succ i =>
                    cases i with
                    | zero =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (18))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (17))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                          have h := A2.mk K O x hT (2) (7) (8)
                          try rw [show (7) + (8) + 1 + (2) = 18 by lib_nat] at h
                          try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                          try rw [show (7) + (2) = 9 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (18))))) := A1.Dn K O x hD (7) (10) (7) (8) (9) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (17)))))) := by
                          have h := A2.mk K O x hT (6) (10) (0)
                          try rw [show (10) + (0) + 1 + (6) = 17 by lib_nat] at h
                          try rw [show (10) + (0) + 1 = 11 by lib_nat] at h
                          try rw [show (10) + (6) = 16 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17)))))) := by
                          have h := A2.mk K O x hT (3) (13) (1)
                          try rw [show (13) + (1) + 1 + (3) = 18 by lib_nat] at h
                          try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                          try rw [show (13) + (3) = 16 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (14))) (K.neg (K.mul (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (18))))) := A1.Dn K O x hD (13) (4) (13) (14) (15) (17) (18) (19) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (17))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (2) (6) (9)
                            try rw [show (6) + (9) + 1 + (2) = 18 by lib_nat] at h
                            try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                            try rw [show (6) + (2) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (2) (8) (7)
                            try rw [show (8) + (7) + 1 + (2) = 18 by lib_nat] at h
                            try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                            try rw [show (8) + (2) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (6) (10) (1)
                            try rw [show (10) + (1) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (10) + (1) + 1 = 12 by lib_nat] at h
                            try rw [show (10) + (6) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (4) (12) (1)
                            try rw [show (12) + (1) + 1 + (4) = 18 by lib_nat] at h
                            try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                            try rw [show (12) + (4) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (2) (14) (1)
                            try rw [show (14) + (1) + 1 + (2) = 18 by lib_nat] at h
                            try rw [show (14) + (1) + 1 = 16 by lib_nat] at h
                            try rw [show (14) + (2) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (17))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (3) (6) (9)
                              try rw [show (6) + (9) + 1 + (3) = 19 by lib_nat] at h
                              try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                              try rw [show (6) + (3) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                              have h := A2.mk K O x hT (3) (8) (7)
                              try rw [show (8) + (7) + 1 + (3) = 19 by lib_nat] at h
                              try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                              try rw [show (8) + (3) = 11 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (17)))))) := by
                              have h := A2.mk K O x hT (6) (10) (2)
                              try rw [show (10) + (2) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (10) + (2) + 1 = 13 by lib_nat] at h
                              try rw [show (10) + (6) = 16 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17)))))) := by
                              have h := A2.mk K O x hT (4) (12) (2)
                              try rw [show (12) + (2) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (12) + (2) + 1 = 15 by lib_nat] at h
                              try rw [show (12) + (4) = 16 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (3) (14) (1)
                              try rw [show (14) + (1) + 1 + (3) = 19 by lib_nat] at h
                              try rw [show (14) + (1) + 1 = 16 by lib_nat] at h
                              try rw [show (14) + (3) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (17))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (4) (6) (9)
                                try rw [show (6) + (9) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                try rw [show (6) + (4) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (4) (8) (7)
                                try rw [show (8) + (7) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                try rw [show (8) + (4) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (17)))))) := by
                                have h := A2.mk K O x hT (6) (10) (3)
                                try rw [show (10) + (3) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (10) + (3) + 1 = 14 by lib_nat] at h
                                try rw [show (10) + (6) = 16 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17)))))) := by
                                have h := A2.mk K O x hT (4) (12) (3)
                                try rw [show (12) + (3) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (12) + (3) + 1 = 16 by lib_nat] at h
                                try rw [show (12) + (4) = 16 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (4) (14) (1)
                                try rw [show (14) + (1) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (14) + (1) + 1 = 16 by lib_nat] at h
                                try rw [show (14) + (4) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (17))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (5) (6) (9)
                                  try rw [show (6) + (9) + 1 + (5) = 21 by lib_nat] at h
                                  try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                  try rw [show (6) + (5) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (5) (8) (7)
                                  try rw [show (8) + (7) + 1 + (5) = 21 by lib_nat] at h
                                  try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                  try rw [show (8) + (5) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17)))))) := by
                                  have h := A2.mk K O x hT (6) (10) (4)
                                  try rw [show (10) + (4) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (10) + (4) + 1 = 15 by lib_nat] at h
                                  try rw [show (10) + (6) = 16 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (18)))))) := by
                                  have h := A2.mk K O x hT (5) (12) (3)
                                  try rw [show (12) + (3) + 1 + (5) = 21 by lib_nat] at h
                                  try rw [show (12) + (3) + 1 = 16 by lib_nat] at h
                                  try rw [show (12) + (5) = 17 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (5) (14) (1)
                                  try rw [show (14) + (1) + 1 + (5) = 21 by lib_nat] at h
                                  try rw [show (14) + (1) + 1 = 16 by lib_nat] at h
                                  try rw [show (14) + (5) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (17))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (6) (6) (9)
                                    try rw [show (6) + (9) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                    try rw [show (6) + (6) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (15)))))) := by
                                    have h := A2.mk K O x hT (6) (8) (7)
                                    try rw [show (8) + (7) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                    try rw [show (8) + (6) = 14 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17)))))) := by
                                    have h := A2.mk K O x hT (6) (10) (5)
                                    try rw [show (10) + (5) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (10) + (5) + 1 = 16 by lib_nat] at h
                                    try rw [show (10) + (6) = 16 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (19)))))) := by
                                    have h := A2.mk K O x hT (6) (12) (3)
                                    try rw [show (12) + (3) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (12) + (3) + 1 = 16 by lib_nat] at h
                                    try rw [show (12) + (6) = 18 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (21)))))) := by
                                    have h := A2.mk K O x hT (6) (14) (1)
                                    try rw [show (14) + (1) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (14) + (1) + 1 = 16 by lib_nat] at h
                                    try rw [show (14) + (6) = 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (17))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (7) (6) (9)
                                      try rw [show (6) + (9) + 1 + (7) = 23 by lib_nat] at h
                                      try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                      try rw [show (6) + (7) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (16)))))) := by
                                      have h := A2.mk K O x hT (7) (8) (7)
                                      try rw [show (8) + (7) + 1 + (7) = 23 by lib_nat] at h
                                      try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                      try rw [show (8) + (7) = 15 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (18)))))) := by
                                      have h := A2.mk K O x hT (7) (10) (5)
                                      try rw [show (10) + (5) + 1 + (7) = 23 by lib_nat] at h
                                      try rw [show (10) + (5) + 1 = 16 by lib_nat] at h
                                      try rw [show (10) + (7) = 17 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (20)))))) := by
                                      have h := A2.mk K O x hT (7) (12) (3)
                                      try rw [show (12) + (3) + 1 + (7) = 23 by lib_nat] at h
                                      try rw [show (12) + (3) + 1 = 16 by lib_nat] at h
                                      try rw [show (12) + (7) = 19 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (22)))))) := by
                                      have h := A2.mk K O x hT (7) (14) (1)
                                      try rw [show (14) + (1) + 1 + (7) = 23 by lib_nat] at h
                                      try rw [show (14) + (1) + 1 = 16 by lib_nat] at h
                                      try rw [show (14) + (7) = 21 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (17))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (7) (7) (8)
                                        try rw [show (7) + (8) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                                        try rw [show (7) + (7) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (7) (7) (10)
                                        try rw [show (7) + (10) + 1 + (7) = 25 by lib_nat] at h
                                        try rw [show (7) + (10) + 1 = 18 by lib_nat] at h
                                        try rw [show (7) + (7) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (8))) (K.neg (K.mul (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (25))))) := A1.Dn K O x hD (7) (17) (7) (8) (9) (24) (25) (26) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (17)))))) := by
                                        have h := A2.mk K O x hT (6) (10) (7)
                                        try rw [show (10) + (7) + 1 + (6) = 24 by lib_nat] at h
                                        try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                        try rw [show (10) + (6) = 16 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (25))) (K.neg (K.mul (Zs K x (21)) (Zs K x (17)))))) := by
                                        have h := A2.mk K O x hT (4) (12) (7)
                                        try rw [show (12) + (7) + 1 + (4) = 24 by lib_nat] at h
                                        try rw [show (12) + (7) + 1 = 20 by lib_nat] at h
                                        try rw [show (12) + (4) = 16 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17)))))) := by
                                        have h := A2.mk K O x hT (2) (14) (1)
                                        try rw [show (14) + (1) + 1 + (2) = 18 by lib_nat] at h
                                        try rw [show (14) + (1) + 1 = 16 by lib_nat] at h
                                        try rw [show (14) + (2) = 16 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (25))) (K.neg (K.mul (Zs K x (23)) (Zs K x (17)))))) := by
                                        have h := A2.mk K O x hT (2) (14) (7)
                                        try rw [show (14) + (7) + 1 + (2) = 24 by lib_nat] at h
                                        try rw [show (14) + (7) + 1 = 22 by lib_nat] at h
                                        try rw [show (14) + (2) = 16 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (17))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (9)))))) := by
                                          have h := A2.mk K O x hT (2) (6) (16)
                                          try rw [show (6) + (16) + 1 + (2) = 25 by lib_nat] at h
                                          try rw [show (6) + (16) + 1 = 23 by lib_nat] at h
                                          try rw [show (6) + (2) = 8 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (7) (8) (7)
                                          try rw [show (8) + (7) + 1 + (7) = 23 by lib_nat] at h
                                          try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                          try rw [show (8) + (7) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (7) (8) (9)
                                          try rw [show (8) + (9) + 1 + (7) = 25 by lib_nat] at h
                                          try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                          try rw [show (8) + (7) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (18)))))) := by
                                          have h := A2.mk K O x hT (7) (10) (7)
                                          try rw [show (10) + (7) + 1 + (7) = 25 by lib_nat] at h
                                          try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                          try rw [show (10) + (7) = 17 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (26))) (K.neg (K.mul (Zs K x (22)) (Zs K x (17)))))) := by
                                          have h := A2.mk K O x hT (4) (12) (8)
                                          try rw [show (12) + (8) + 1 + (4) = 25 by lib_nat] at h
                                          try rw [show (12) + (8) + 1 = 21 by lib_nat] at h
                                          try rw [show (12) + (4) = 16 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (17)))))) := by
                                          have h := A2.mk K O x hT (2) (14) (8)
                                          try rw [show (14) + (8) + 1 + (2) = 25 by lib_nat] at h
                                          try rw [show (14) + (8) + 1 = 23 by lib_nat] at h
                                          try rw [show (14) + (2) = 16 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (19))))) := A1.Dn K O x hD (16) (2) (16) (17) (18) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (27))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (17))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (27))) (K.neg (K.mul (Zs K x (24)) (Zs K x (10)))))) := by
                                            have h := A2.mk K O x hT (3) (6) (16)
                                            try rw [show (6) + (16) + 1 + (3) = 26 by lib_nat] at h
                                            try rw [show (6) + (16) + 1 = 23 by lib_nat] at h
                                            try rw [show (6) + (3) = 9 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (10)))))) := by
                                            have h := A2.mk K O x hT (1) (8) (16)
                                            try rw [show (8) + (16) + 1 + (1) = 26 by lib_nat] at h
                                            try rw [show (8) + (16) + 1 = 25 by lib_nat] at h
                                            try rw [show (8) + (1) = 9 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (7) (9) (6)
                                            try rw [show (9) + (6) + 1 + (7) = 23 by lib_nat] at h
                                            try rw [show (9) + (6) + 1 = 16 by lib_nat] at h
                                            try rw [show (9) + (7) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (7) (9) (8)
                                            try rw [show (9) + (8) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (9) + (8) + 1 = 18 by lib_nat] at h
                                            try rw [show (9) + (7) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (27))) (K.neg (K.mul (Zs K x (21)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (6) (10) (9)
                                            try rw [show (10) + (9) + 1 + (6) = 26 by lib_nat] at h
                                            try rw [show (10) + (9) + 1 = 20 by lib_nat] at h
                                            try rw [show (10) + (6) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (27))) (K.neg (K.mul (Zs K x (23)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (4) (12) (9)
                                            try rw [show (12) + (9) + 1 + (4) = 26 by lib_nat] at h
                                            try rw [show (12) + (9) + 1 = 22 by lib_nat] at h
                                            try rw [show (12) + (4) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (2) (14) (9)
                                            try rw [show (14) + (9) + 1 + (2) = 26 by lib_nat] at h
                                            try rw [show (14) + (9) + 1 = 24 by lib_nat] at h
                                            try rw [show (14) + (2) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (28))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (17))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (28))) (K.neg (K.mul (Zs K x (25)) (Zs K x (10)))))) := by
                                              have h := A2.mk K O x hT (3) (6) (17)
                                              try rw [show (6) + (17) + 1 + (3) = 27 by lib_nat] at h
                                              try rw [show (6) + (17) + 1 = 24 by lib_nat] at h
                                              try rw [show (6) + (3) = 9 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (10)))))) := by
                                              have h := A2.mk K O x hT (1) (8) (17)
                                              try rw [show (8) + (17) + 1 + (1) = 27 by lib_nat] at h
                                              try rw [show (8) + (17) + 1 = 26 by lib_nat] at h
                                              try rw [show (8) + (1) = 9 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (17)))))) := by
                                              have h := A2.mk K O x hT (7) (9) (7)
                                              try rw [show (9) + (7) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                              try rw [show (9) + (7) = 16 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (17)))))) := by
                                              have h := A2.mk K O x hT (7) (9) (9)
                                              try rw [show (9) + (9) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                              try rw [show (9) + (7) = 16 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (28))) (K.neg (K.mul (Zs K x (22)) (Zs K x (17)))))) := by
                                              have h := A2.mk K O x hT (6) (10) (10)
                                              try rw [show (10) + (10) + 1 + (6) = 27 by lib_nat] at h
                                              try rw [show (10) + (10) + 1 = 21 by lib_nat] at h
                                              try rw [show (10) + (6) = 16 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (28))) (K.neg (K.mul (Zs K x (24)) (Zs K x (17)))))) := by
                                              have h := A2.mk K O x hT (4) (12) (10)
                                              try rw [show (12) + (10) + 1 + (4) = 27 by lib_nat] at h
                                              try rw [show (12) + (10) + 1 = 23 by lib_nat] at h
                                              try rw [show (12) + (4) = 16 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (17)))))) := by
                                              have h := A2.mk K O x hT (2) (14) (10)
                                              try rw [show (14) + (10) + 1 + (2) = 27 by lib_nat] at h
                                              try rw [show (14) + (10) + 1 = 25 by lib_nat] at h
                                              try rw [show (14) + (2) = 16 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (29))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (17))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (29))) (K.neg (K.mul (Zs K x (26)) (Zs K x (10)))))) := by
                                                have h := A2.mk K O x hT (3) (6) (18)
                                                try rw [show (6) + (18) + 1 + (3) = 28 by lib_nat] at h
                                                try rw [show (6) + (18) + 1 = 25 by lib_nat] at h
                                                try rw [show (6) + (3) = 9 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (17)))))) := by
                                                have h := A2.mk K O x hT (7) (9) (8)
                                                try rw [show (9) + (8) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (9) + (8) + 1 = 18 by lib_nat] at h
                                                try rw [show (9) + (7) = 16 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (17)))))) := by
                                                have h := A2.mk K O x hT (7) (9) (10)
                                                try rw [show (9) + (10) + 1 + (7) = 27 by lib_nat] at h
                                                try rw [show (9) + (10) + 1 = 20 by lib_nat] at h
                                                try rw [show (9) + (7) = 16 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (17)))))) := by
                                                have h := A2.mk K O x hT (7) (9) (12)
                                                try rw [show (9) + (12) + 1 + (7) = 29 by lib_nat] at h
                                                try rw [show (9) + (12) + 1 = 22 by lib_nat] at h
                                                try rw [show (9) + (7) = 16 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (28)) (Zs K x (30))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (29))))) := A1.Dn K O x hD (9) (19) (9) (10) (11) (28) (29) (30) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (29))) (K.neg (K.mul (Zs K x (25)) (Zs K x (17)))))) := by
                                                have h := A2.mk K O x hT (4) (12) (11)
                                                try rw [show (12) + (11) + 1 + (4) = 28 by lib_nat] at h
                                                try rw [show (12) + (11) + 1 = 24 by lib_nat] at h
                                                try rw [show (12) + (4) = 16 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (29))) (K.neg (K.mul (Zs K x (27)) (Zs K x (17)))))) := by
                                                have h := A2.mk K O x hT (2) (14) (11)
                                                try rw [show (14) + (11) + 1 + (2) = 28 by lib_nat] at h
                                                try rw [show (14) + (11) + 1 = 26 by lib_nat] at h
                                                try rw [show (14) + (2) = 16 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (30))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (17))))))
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
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (7) (9) (11)
                                                  try rw [show (9) + (11) + 1 + (7) = 28 by lib_nat] at h
                                                  try rw [show (9) + (11) + 1 = 21 by lib_nat] at h
                                                  try rw [show (9) + (7) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (31))) (K.neg (K.mul (Zs K x (24)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (7) (9) (13)
                                                  try rw [show (9) + (13) + 1 + (7) = 30 by lib_nat] at h
                                                  try rw [show (9) + (13) + 1 = 23 by lib_nat] at h
                                                  try rw [show (9) + (7) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (29)) (Zs K x (31))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (30))))) := A1.Dn K O x hD (9) (20) (9) (10) (11) (29) (30) (31) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (30))) (K.neg (K.mul (Zs K x (26)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (4) (12) (12)
                                                  try rw [show (12) + (12) + 1 + (4) = 29 by lib_nat] at h
                                                  try rw [show (12) + (12) + 1 = 25 by lib_nat] at h
                                                  try rw [show (12) + (4) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (30))) (K.neg (K.mul (Zs K x (28)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (2) (14) (12)
                                                  try rw [show (14) + (12) + 1 + (2) = 29 by lib_nat] at h
                                                  try rw [show (14) + (12) + 1 = 27 by lib_nat] at h
                                                  try rw [show (14) + (2) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (31))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29))) (Zs K x (17))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (31))) (K.neg (K.mul (Zs K x (28)) (Zs K x (10)))))) := by
                                                    have h := A2.mk K O x hT (3) (6) (20)
                                                    try rw [show (6) + (20) + 1 + (3) = 30 by lib_nat] at h
                                                    try rw [show (6) + (20) + 1 = 27 by lib_nat] at h
                                                    try rw [show (6) + (3) = 9 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (31))) (K.neg (K.mul (Zs K x (30)) (Zs K x (10)))))) := by
                                                    have h := A2.mk K O x hT (1) (8) (20)
                                                    try rw [show (8) + (20) + 1 + (1) = 30 by lib_nat] at h
                                                    try rw [show (8) + (20) + 1 = 29 by lib_nat] at h
                                                    try rw [show (8) + (1) = 9 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (7) (9) (10)
                                                    try rw [show (9) + (10) + 1 + (7) = 27 by lib_nat] at h
                                                    try rw [show (9) + (10) + 1 = 20 by lib_nat] at h
                                                    try rw [show (9) + (7) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (7) (9) (12)
                                                    try rw [show (9) + (12) + 1 + (7) = 29 by lib_nat] at h
                                                    try rw [show (9) + (12) + 1 = 22 by lib_nat] at h
                                                    try rw [show (9) + (7) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (31))) (K.neg (K.mul (Zs K x (25)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (6) (10) (13)
                                                    try rw [show (10) + (13) + 1 + (6) = 30 by lib_nat] at h
                                                    try rw [show (10) + (13) + 1 = 24 by lib_nat] at h
                                                    try rw [show (10) + (6) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (31))) (K.neg (K.mul (Zs K x (27)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (4) (12) (13)
                                                    try rw [show (12) + (13) + 1 + (4) = 30 by lib_nat] at h
                                                    try rw [show (12) + (13) + 1 = 26 by lib_nat] at h
                                                    try rw [show (12) + (4) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (31))) (K.neg (K.mul (Zs K x (29)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (2) (14) (13)
                                                    try rw [show (14) + (13) + 1 + (2) = 30 by lib_nat] at h
                                                    try rw [show (14) + (13) + 1 = 28 by lib_nat] at h
                                                    try rw [show (14) + (2) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                | succ w =>
                                                  rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (7)) (Zs K x (9))) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (w + 32))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 22)) (Zs K x (w + 24))) (Zs K x (w + 26))) (Zs K x (w + 28))) (Zs K x (w + 30))) (Zs K x (17))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (17)) (Zs K x (w + 22)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (6) (9)
                                                    try rw [show (6) + (9) + 1 + (w + 15) = w + 31 by lib_nat] at h
                                                    try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                                                    try rw [show (6) + (w + 15) = w + 21 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (17)) (Zs K x (w + 24)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (8) (7)
                                                    try rw [show (8) + (7) + 1 + (w + 15) = w + 31 by lib_nat] at h
                                                    try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                                                    try rw [show (8) + (w + 15) = w + 23 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (17)) (Zs K x (w + 26)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (10) (5)
                                                    try rw [show (10) + (5) + 1 + (w + 15) = w + 31 by lib_nat] at h
                                                    try rw [show (10) + (5) + 1 = 16 by lib_nat] at h
                                                    try rw [show (10) + (w + 15) = w + 25 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (17)) (Zs K x (w + 28)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (12) (3)
                                                    try rw [show (12) + (3) + 1 + (w + 15) = w + 31 by lib_nat] at h
                                                    try rw [show (12) + (3) + 1 = 16 by lib_nat] at h
                                                    try rw [show (12) + (w + 15) = w + 27 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (17)) (Zs K x (w + 30)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (14) (1)
                                                    try rw [show (14) + (1) + 1 + (w + 15) = w + 31 by lib_nat] at h
                                                    try rw [show (14) + (1) + 1 = 16 by lib_nat] at h
                                                    try rw [show (14) + (w + 15) = w + 29 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                    | succ i =>
                      cases i with
                      | zero =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (19))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (18))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                            have h := A2.mk K O x hT (2) (8) (8)
                            try rw [show (8) + (8) + 1 + (2) = 19 by lib_nat] at h
                            try rw [show (8) + (8) + 1 = 17 by lib_nat] at h
                            try rw [show (8) + (2) = 10 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (19))))) := A1.Dn K O x hD (8) (10) (8) (9) (10) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (18)))))) := by
                            have h := A2.mk K O x hT (6) (11) (0)
                            try rw [show (11) + (0) + 1 + (6) = 18 by lib_nat] at h
                            try rw [show (11) + (0) + 1 = 12 by lib_nat] at h
                            try rw [show (11) + (6) = 17 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (18)))))) := by
                            have h := A2.mk K O x hT (3) (14) (1)
                            try rw [show (14) + (1) + 1 + (3) = 19 by lib_nat] at h
                            try rw [show (14) + (1) + 1 = 16 by lib_nat] at h
                            try rw [show (14) + (3) = 17 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (15))) (K.neg (K.mul (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (19))))) := A1.Dn K O x hD (14) (4) (14) (15) (16) (18) (19) (20) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (18))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (2) (7) (9)
                              try rw [show (7) + (9) + 1 + (2) = 19 by lib_nat] at h
                              try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                              try rw [show (7) + (2) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                              have h := A2.mk K O x hT (2) (9) (7)
                              try rw [show (9) + (7) + 1 + (2) = 19 by lib_nat] at h
                              try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                              try rw [show (9) + (2) = 11 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (6) (11) (1)
                              try rw [show (11) + (1) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (11) + (1) + 1 = 13 by lib_nat] at h
                              try rw [show (11) + (6) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (4) (13) (1)
                              try rw [show (13) + (1) + 1 + (4) = 19 by lib_nat] at h
                              try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                              try rw [show (13) + (4) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (2) (15) (1)
                              try rw [show (15) + (1) + 1 + (2) = 19 by lib_nat] at h
                              try rw [show (15) + (1) + 1 = 17 by lib_nat] at h
                              try rw [show (15) + (2) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (18))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (3) (7) (9)
                                try rw [show (7) + (9) + 1 + (3) = 20 by lib_nat] at h
                                try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                try rw [show (7) + (3) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (3) (9) (7)
                                try rw [show (9) + (7) + 1 + (3) = 20 by lib_nat] at h
                                try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                try rw [show (9) + (3) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (18)))))) := by
                                have h := A2.mk K O x hT (6) (11) (2)
                                try rw [show (11) + (2) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (11) + (2) + 1 = 14 by lib_nat] at h
                                try rw [show (11) + (6) = 17 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (18)))))) := by
                                have h := A2.mk K O x hT (4) (13) (2)
                                try rw [show (13) + (2) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (13) + (2) + 1 = 16 by lib_nat] at h
                                try rw [show (13) + (4) = 17 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (3) (15) (1)
                                try rw [show (15) + (1) + 1 + (3) = 20 by lib_nat] at h
                                try rw [show (15) + (1) + 1 = 17 by lib_nat] at h
                                try rw [show (15) + (3) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (18))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (4) (7) (9)
                                  try rw [show (7) + (9) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                  try rw [show (7) + (4) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (4) (9) (7)
                                  try rw [show (9) + (7) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                  try rw [show (9) + (4) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (18)))))) := by
                                  have h := A2.mk K O x hT (6) (11) (3)
                                  try rw [show (11) + (3) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (11) + (3) + 1 = 15 by lib_nat] at h
                                  try rw [show (11) + (6) = 17 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18)))))) := by
                                  have h := A2.mk K O x hT (4) (13) (3)
                                  try rw [show (13) + (3) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (13) + (3) + 1 = 17 by lib_nat] at h
                                  try rw [show (13) + (4) = 17 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (4) (15) (1)
                                  try rw [show (15) + (1) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (15) + (1) + 1 = 17 by lib_nat] at h
                                  try rw [show (15) + (4) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (18))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (5) (7) (9)
                                    try rw [show (7) + (9) + 1 + (5) = 22 by lib_nat] at h
                                    try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                    try rw [show (7) + (5) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (15)))))) := by
                                    have h := A2.mk K O x hT (5) (9) (7)
                                    try rw [show (9) + (7) + 1 + (5) = 22 by lib_nat] at h
                                    try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                    try rw [show (9) + (5) = 14 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (18)))))) := by
                                    have h := A2.mk K O x hT (6) (11) (4)
                                    try rw [show (11) + (4) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (11) + (4) + 1 = 16 by lib_nat] at h
                                    try rw [show (11) + (6) = 17 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (19)))))) := by
                                    have h := A2.mk K O x hT (5) (13) (3)
                                    try rw [show (13) + (3) + 1 + (5) = 22 by lib_nat] at h
                                    try rw [show (13) + (3) + 1 = 17 by lib_nat] at h
                                    try rw [show (13) + (5) = 18 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (21)))))) := by
                                    have h := A2.mk K O x hT (5) (15) (1)
                                    try rw [show (15) + (1) + 1 + (5) = 22 by lib_nat] at h
                                    try rw [show (15) + (1) + 1 = 17 by lib_nat] at h
                                    try rw [show (15) + (5) = 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (18))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (6) (7) (9)
                                      try rw [show (7) + (9) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                      try rw [show (7) + (6) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (16)))))) := by
                                      have h := A2.mk K O x hT (6) (9) (7)
                                      try rw [show (9) + (7) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                      try rw [show (9) + (6) = 15 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18)))))) := by
                                      have h := A2.mk K O x hT (6) (11) (5)
                                      try rw [show (11) + (5) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (11) + (5) + 1 = 17 by lib_nat] at h
                                      try rw [show (11) + (6) = 17 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (20)))))) := by
                                      have h := A2.mk K O x hT (6) (13) (3)
                                      try rw [show (13) + (3) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (13) + (3) + 1 = 17 by lib_nat] at h
                                      try rw [show (13) + (6) = 19 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (22)))))) := by
                                      have h := A2.mk K O x hT (6) (15) (1)
                                      try rw [show (15) + (1) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (15) + (1) + 1 = 17 by lib_nat] at h
                                      try rw [show (15) + (6) = 21 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (18))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (7) (7) (9)
                                        try rw [show (7) + (9) + 1 + (7) = 24 by lib_nat] at h
                                        try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                        try rw [show (7) + (7) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (17)))))) := by
                                        have h := A2.mk K O x hT (7) (9) (7)
                                        try rw [show (9) + (7) + 1 + (7) = 24 by lib_nat] at h
                                        try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                        try rw [show (9) + (7) = 16 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (19)))))) := by
                                        have h := A2.mk K O x hT (7) (11) (5)
                                        try rw [show (11) + (5) + 1 + (7) = 24 by lib_nat] at h
                                        try rw [show (11) + (5) + 1 = 17 by lib_nat] at h
                                        try rw [show (11) + (7) = 18 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (21)))))) := by
                                        have h := A2.mk K O x hT (7) (13) (3)
                                        try rw [show (13) + (3) + 1 + (7) = 24 by lib_nat] at h
                                        try rw [show (13) + (3) + 1 = 17 by lib_nat] at h
                                        try rw [show (13) + (7) = 20 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (23)))))) := by
                                        have h := A2.mk K O x hT (7) (15) (1)
                                        try rw [show (15) + (1) + 1 + (7) = 24 by lib_nat] at h
                                        try rw [show (15) + (1) + 1 = 17 by lib_nat] at h
                                        try rw [show (15) + (7) = 22 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (18))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (7) (8) (8)
                                          try rw [show (8) + (8) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (8) + (8) + 1 = 17 by lib_nat] at h
                                          try rw [show (8) + (7) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (7) (8) (10)
                                          try rw [show (8) + (10) + 1 + (7) = 26 by lib_nat] at h
                                          try rw [show (8) + (10) + 1 = 19 by lib_nat] at h
                                          try rw [show (8) + (7) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (25)) (Zs K x (27))) (Zs K x (9))) (K.neg (K.mul (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (26))))) := A1.Dn K O x hD (8) (17) (8) (9) (10) (25) (26) (27) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (26))) (K.neg (K.mul (Zs K x (20)) (Zs K x (18)))))) := by
                                          have h := A2.mk K O x hT (6) (11) (7)
                                          try rw [show (11) + (7) + 1 + (6) = 25 by lib_nat] at h
                                          try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                          try rw [show (11) + (6) = 17 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (26))) (K.neg (K.mul (Zs K x (22)) (Zs K x (18)))))) := by
                                          have h := A2.mk K O x hT (4) (13) (7)
                                          try rw [show (13) + (7) + 1 + (4) = 25 by lib_nat] at h
                                          try rw [show (13) + (7) + 1 = 21 by lib_nat] at h
                                          try rw [show (13) + (4) = 17 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18)))))) := by
                                          have h := A2.mk K O x hT (2) (15) (1)
                                          try rw [show (15) + (1) + 1 + (2) = 19 by lib_nat] at h
                                          try rw [show (15) + (1) + 1 = 17 by lib_nat] at h
                                          try rw [show (15) + (2) = 17 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (26))) (K.neg (K.mul (Zs K x (24)) (Zs K x (18)))))) := by
                                          have h := A2.mk K O x hT (2) (15) (7)
                                          try rw [show (15) + (7) + 1 + (2) = 25 by lib_nat] at h
                                          try rw [show (15) + (7) + 1 = 23 by lib_nat] at h
                                          try rw [show (15) + (2) = 17 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (27))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (18))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (10)))))) := by
                                            have h := A2.mk K O x hT (2) (7) (16)
                                            try rw [show (7) + (16) + 1 + (2) = 26 by lib_nat] at h
                                            try rw [show (7) + (16) + 1 = 24 by lib_nat] at h
                                            try rw [show (7) + (2) = 9 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (7) (9) (7)
                                            try rw [show (9) + (7) + 1 + (7) = 24 by lib_nat] at h
                                            try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                            try rw [show (9) + (7) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (7) (9) (9)
                                            try rw [show (9) + (9) + 1 + (7) = 26 by lib_nat] at h
                                            try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                            try rw [show (9) + (7) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (19)))))) := by
                                            have h := A2.mk K O x hT (7) (11) (7)
                                            try rw [show (11) + (7) + 1 + (7) = 26 by lib_nat] at h
                                            try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                            try rw [show (11) + (7) = 18 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (27))) (K.neg (K.mul (Zs K x (23)) (Zs K x (18)))))) := by
                                            have h := A2.mk K O x hT (4) (13) (8)
                                            try rw [show (13) + (8) + 1 + (4) = 26 by lib_nat] at h
                                            try rw [show (13) + (8) + 1 = 22 by lib_nat] at h
                                            try rw [show (13) + (4) = 17 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (18)))))) := by
                                            have h := A2.mk K O x hT (2) (15) (8)
                                            try rw [show (15) + (8) + 1 + (2) = 26 by lib_nat] at h
                                            try rw [show (15) + (8) + 1 = 24 by lib_nat] at h
                                            try rw [show (15) + (2) = 17 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (18))) (K.neg (K.mul (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (20))))) := A1.Dn K O x hD (17) (2) (17) (18) (19) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (28))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (18))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (28))) (K.neg (K.mul (Zs K x (25)) (Zs K x (11)))))) := by
                                              have h := A2.mk K O x hT (3) (7) (16)
                                              try rw [show (7) + (16) + 1 + (3) = 27 by lib_nat] at h
                                              try rw [show (7) + (16) + 1 = 24 by lib_nat] at h
                                              try rw [show (7) + (3) = 10 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (11)))))) := by
                                              have h := A2.mk K O x hT (1) (9) (16)
                                              try rw [show (9) + (16) + 1 + (1) = 27 by lib_nat] at h
                                              try rw [show (9) + (16) + 1 = 26 by lib_nat] at h
                                              try rw [show (9) + (1) = 10 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18)))))) := by
                                              have h := A2.mk K O x hT (7) (10) (6)
                                              try rw [show (10) + (6) + 1 + (7) = 24 by lib_nat] at h
                                              try rw [show (10) + (6) + 1 = 17 by lib_nat] at h
                                              try rw [show (10) + (7) = 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (18)))))) := by
                                              have h := A2.mk K O x hT (7) (10) (8)
                                              try rw [show (10) + (8) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (10) + (8) + 1 = 19 by lib_nat] at h
                                              try rw [show (10) + (7) = 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (28))) (K.neg (K.mul (Zs K x (22)) (Zs K x (18)))))) := by
                                              have h := A2.mk K O x hT (6) (11) (9)
                                              try rw [show (11) + (9) + 1 + (6) = 27 by lib_nat] at h
                                              try rw [show (11) + (9) + 1 = 21 by lib_nat] at h
                                              try rw [show (11) + (6) = 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (28))) (K.neg (K.mul (Zs K x (24)) (Zs K x (18)))))) := by
                                              have h := A2.mk K O x hT (4) (13) (9)
                                              try rw [show (13) + (9) + 1 + (4) = 27 by lib_nat] at h
                                              try rw [show (13) + (9) + 1 = 23 by lib_nat] at h
                                              try rw [show (13) + (4) = 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (18)))))) := by
                                              have h := A2.mk K O x hT (2) (15) (9)
                                              try rw [show (15) + (9) + 1 + (2) = 27 by lib_nat] at h
                                              try rw [show (15) + (9) + 1 = 25 by lib_nat] at h
                                              try rw [show (15) + (2) = 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (29))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (18))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (29))) (K.neg (K.mul (Zs K x (26)) (Zs K x (11)))))) := by
                                                have h := A2.mk K O x hT (3) (7) (17)
                                                try rw [show (7) + (17) + 1 + (3) = 28 by lib_nat] at h
                                                try rw [show (7) + (17) + 1 = 25 by lib_nat] at h
                                                try rw [show (7) + (3) = 10 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (11)))))) := by
                                                have h := A2.mk K O x hT (1) (9) (17)
                                                try rw [show (9) + (17) + 1 + (1) = 28 by lib_nat] at h
                                                try rw [show (9) + (17) + 1 = 27 by lib_nat] at h
                                                try rw [show (9) + (1) = 10 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (18)))))) := by
                                                have h := A2.mk K O x hT (7) (10) (7)
                                                try rw [show (10) + (7) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                                try rw [show (10) + (7) = 17 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (18)))))) := by
                                                have h := A2.mk K O x hT (7) (10) (9)
                                                try rw [show (10) + (9) + 1 + (7) = 27 by lib_nat] at h
                                                try rw [show (10) + (9) + 1 = 20 by lib_nat] at h
                                                try rw [show (10) + (7) = 17 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (29))) (K.neg (K.mul (Zs K x (23)) (Zs K x (18)))))) := by
                                                have h := A2.mk K O x hT (6) (11) (10)
                                                try rw [show (11) + (10) + 1 + (6) = 28 by lib_nat] at h
                                                try rw [show (11) + (10) + 1 = 22 by lib_nat] at h
                                                try rw [show (11) + (6) = 17 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (29))) (K.neg (K.mul (Zs K x (25)) (Zs K x (18)))))) := by
                                                have h := A2.mk K O x hT (4) (13) (10)
                                                try rw [show (13) + (10) + 1 + (4) = 28 by lib_nat] at h
                                                try rw [show (13) + (10) + 1 = 24 by lib_nat] at h
                                                try rw [show (13) + (4) = 17 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (29))) (K.neg (K.mul (Zs K x (27)) (Zs K x (18)))))) := by
                                                have h := A2.mk K O x hT (2) (15) (10)
                                                try rw [show (15) + (10) + 1 + (2) = 28 by lib_nat] at h
                                                try rw [show (15) + (10) + 1 = 26 by lib_nat] at h
                                                try rw [show (15) + (2) = 17 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (30))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (18))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (30))) (K.neg (K.mul (Zs K x (27)) (Zs K x (11)))))) := by
                                                  have h := A2.mk K O x hT (3) (7) (18)
                                                  try rw [show (7) + (18) + 1 + (3) = 29 by lib_nat] at h
                                                  try rw [show (7) + (18) + 1 = 26 by lib_nat] at h
                                                  try rw [show (7) + (3) = 10 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (18)))))) := by
                                                  have h := A2.mk K O x hT (7) (10) (8)
                                                  try rw [show (10) + (8) + 1 + (7) = 26 by lib_nat] at h
                                                  try rw [show (10) + (8) + 1 = 19 by lib_nat] at h
                                                  try rw [show (10) + (7) = 17 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (18)))))) := by
                                                  have h := A2.mk K O x hT (7) (10) (10)
                                                  try rw [show (10) + (10) + 1 + (7) = 28 by lib_nat] at h
                                                  try rw [show (10) + (10) + 1 = 21 by lib_nat] at h
                                                  try rw [show (10) + (7) = 17 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (31))) (K.neg (K.mul (Zs K x (24)) (Zs K x (18)))))) := by
                                                  have h := A2.mk K O x hT (7) (10) (12)
                                                  try rw [show (10) + (12) + 1 + (7) = 30 by lib_nat] at h
                                                  try rw [show (10) + (12) + 1 = 23 by lib_nat] at h
                                                  try rw [show (10) + (7) = 17 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (29)) (Zs K x (31))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (30))))) := A1.Dn K O x hD (10) (19) (10) (11) (12) (29) (30) (31) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (30))) (K.neg (K.mul (Zs K x (26)) (Zs K x (18)))))) := by
                                                  have h := A2.mk K O x hT (4) (13) (11)
                                                  try rw [show (13) + (11) + 1 + (4) = 29 by lib_nat] at h
                                                  try rw [show (13) + (11) + 1 = 25 by lib_nat] at h
                                                  try rw [show (13) + (4) = 17 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (30))) (K.neg (K.mul (Zs K x (28)) (Zs K x (18)))))) := by
                                                  have h := A2.mk K O x hT (2) (15) (11)
                                                  try rw [show (15) + (11) + 1 + (2) = 29 by lib_nat] at h
                                                  try rw [show (15) + (11) + 1 = 27 by lib_nat] at h
                                                  try rw [show (15) + (2) = 17 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (31))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29))) (Zs K x (18))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (31))) (K.neg (K.mul (Zs K x (28)) (Zs K x (11)))))) := by
                                                    have h := A2.mk K O x hT (3) (7) (19)
                                                    try rw [show (7) + (19) + 1 + (3) = 30 by lib_nat] at h
                                                    try rw [show (7) + (19) + 1 = 27 by lib_nat] at h
                                                    try rw [show (7) + (3) = 10 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (7) (10) (9)
                                                    try rw [show (10) + (9) + 1 + (7) = 27 by lib_nat] at h
                                                    try rw [show (10) + (9) + 1 = 20 by lib_nat] at h
                                                    try rw [show (10) + (7) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (7) (10) (11)
                                                    try rw [show (10) + (11) + 1 + (7) = 29 by lib_nat] at h
                                                    try rw [show (10) + (11) + 1 = 22 by lib_nat] at h
                                                    try rw [show (10) + (7) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (32))) (K.neg (K.mul (Zs K x (25)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (7) (10) (13)
                                                    try rw [show (10) + (13) + 1 + (7) = 31 by lib_nat] at h
                                                    try rw [show (10) + (13) + 1 = 24 by lib_nat] at h
                                                    try rw [show (10) + (7) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (30)) (Zs K x (32))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (31))))) := A1.Dn K O x hD (10) (20) (10) (11) (12) (30) (31) (32) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (31))) (K.neg (K.mul (Zs K x (27)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (4) (13) (12)
                                                    try rw [show (13) + (12) + 1 + (4) = 30 by lib_nat] at h
                                                    try rw [show (13) + (12) + 1 = 26 by lib_nat] at h
                                                    try rw [show (13) + (4) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (31))) (K.neg (K.mul (Zs K x (29)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (2) (15) (12)
                                                    try rw [show (15) + (12) + 1 + (2) = 30 by lib_nat] at h
                                                    try rw [show (15) + (12) + 1 = 28 by lib_nat] at h
                                                    try rw [show (15) + (2) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (32))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (30))) (Zs K x (18))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (32))) (K.neg (K.mul (Zs K x (29)) (Zs K x (11)))))) := by
                                                      have h := A2.mk K O x hT (3) (7) (20)
                                                      try rw [show (7) + (20) + 1 + (3) = 31 by lib_nat] at h
                                                      try rw [show (7) + (20) + 1 = 28 by lib_nat] at h
                                                      try rw [show (7) + (3) = 10 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (32))) (K.neg (K.mul (Zs K x (31)) (Zs K x (11)))))) := by
                                                      have h := A2.mk K O x hT (1) (9) (20)
                                                      try rw [show (9) + (20) + 1 + (1) = 31 by lib_nat] at h
                                                      try rw [show (9) + (20) + 1 = 30 by lib_nat] at h
                                                      try rw [show (9) + (1) = 10 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (7) (10) (10)
                                                      try rw [show (10) + (10) + 1 + (7) = 28 by lib_nat] at h
                                                      try rw [show (10) + (10) + 1 = 21 by lib_nat] at h
                                                      try rw [show (10) + (7) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (31))) (K.neg (K.mul (Zs K x (24)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (7) (10) (12)
                                                      try rw [show (10) + (12) + 1 + (7) = 30 by lib_nat] at h
                                                      try rw [show (10) + (12) + 1 = 23 by lib_nat] at h
                                                      try rw [show (10) + (7) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (32))) (K.neg (K.mul (Zs K x (26)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (6) (11) (13)
                                                      try rw [show (11) + (13) + 1 + (6) = 31 by lib_nat] at h
                                                      try rw [show (11) + (13) + 1 = 25 by lib_nat] at h
                                                      try rw [show (11) + (6) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (32))) (K.neg (K.mul (Zs K x (28)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (4) (13) (13)
                                                      try rw [show (13) + (13) + 1 + (4) = 31 by lib_nat] at h
                                                      try rw [show (13) + (13) + 1 = 27 by lib_nat] at h
                                                      try rw [show (13) + (4) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (32))) (K.neg (K.mul (Zs K x (30)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (2) (15) (13)
                                                      try rw [show (15) + (13) + 1 + (2) = 31 by lib_nat] at h
                                                      try rw [show (15) + (13) + 1 = 29 by lib_nat] at h
                                                      try rw [show (15) + (2) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                  | succ w =>
                                                    rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (8)) (Zs K x (10))) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (w + 33))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 23)) (Zs K x (w + 25))) (Zs K x (w + 27))) (Zs K x (w + 29))) (Zs K x (w + 31))) (Zs K x (18))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (w + 33))) (K.neg (K.mul (Zs K x (18)) (Zs K x (w + 23)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (7) (9)
                                                      try rw [show (7) + (9) + 1 + (w + 15) = w + 32 by lib_nat] at h
                                                      try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                                                      try rw [show (7) + (w + 15) = w + 22 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (w + 33))) (K.neg (K.mul (Zs K x (18)) (Zs K x (w + 25)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (9) (7)
                                                      try rw [show (9) + (7) + 1 + (w + 15) = w + 32 by lib_nat] at h
                                                      try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                                                      try rw [show (9) + (w + 15) = w + 24 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (w + 33))) (K.neg (K.mul (Zs K x (18)) (Zs K x (w + 27)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (11) (5)
                                                      try rw [show (11) + (5) + 1 + (w + 15) = w + 32 by lib_nat] at h
                                                      try rw [show (11) + (5) + 1 = 17 by lib_nat] at h
                                                      try rw [show (11) + (w + 15) = w + 26 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (w + 33))) (K.neg (K.mul (Zs K x (18)) (Zs K x (w + 29)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (13) (3)
                                                      try rw [show (13) + (3) + 1 + (w + 15) = w + 32 by lib_nat] at h
                                                      try rw [show (13) + (3) + 1 = 17 by lib_nat] at h
                                                      try rw [show (13) + (w + 15) = w + 28 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (w + 33))) (K.neg (K.mul (Zs K x (18)) (Zs K x (w + 31)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (15) (1)
                                                      try rw [show (15) + (1) + 1 + (w + 15) = w + 32 by lib_nat] at h
                                                      try rw [show (15) + (1) + 1 = 17 by lib_nat] at h
                                                      try rw [show (15) + (w + 15) = w + 30 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                      | succ i =>
                        cases i with
                        | zero =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (20))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (19))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                              have h := A2.mk K O x hT (2) (9) (8)
                              try rw [show (9) + (8) + 1 + (2) = 20 by lib_nat] at h
                              try rw [show (9) + (8) + 1 = 18 by lib_nat] at h
                              try rw [show (9) + (2) = 11 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (20))))) := A1.Dn K O x hD (9) (10) (9) (10) (11) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (19)))))) := by
                              have h := A2.mk K O x hT (6) (12) (0)
                              try rw [show (12) + (0) + 1 + (6) = 19 by lib_nat] at h
                              try rw [show (12) + (0) + 1 = 13 by lib_nat] at h
                              try rw [show (12) + (6) = 18 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (19)))))) := by
                              have h := A2.mk K O x hT (3) (15) (1)
                              try rw [show (15) + (1) + 1 + (3) = 20 by lib_nat] at h
                              try rw [show (15) + (1) + 1 = 17 by lib_nat] at h
                              try rw [show (15) + (3) = 18 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (16))) (K.neg (K.mul (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (20))))) := A1.Dn K O x hD (15) (4) (15) (16) (17) (19) (20) (21) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (19))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (2) (8) (9)
                                try rw [show (8) + (9) + 1 + (2) = 20 by lib_nat] at h
                                try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                try rw [show (8) + (2) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (2) (10) (7)
                                try rw [show (10) + (7) + 1 + (2) = 20 by lib_nat] at h
                                try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                try rw [show (10) + (2) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (6) (12) (1)
                                try rw [show (12) + (1) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (12) + (1) + 1 = 14 by lib_nat] at h
                                try rw [show (12) + (6) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (4) (14) (1)
                                try rw [show (14) + (1) + 1 + (4) = 20 by lib_nat] at h
                                try rw [show (14) + (1) + 1 = 16 by lib_nat] at h
                                try rw [show (14) + (4) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (2) (16) (1)
                                try rw [show (16) + (1) + 1 + (2) = 20 by lib_nat] at h
                                try rw [show (16) + (1) + 1 = 18 by lib_nat] at h
                                try rw [show (16) + (2) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (19))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (3) (8) (9)
                                  try rw [show (8) + (9) + 1 + (3) = 21 by lib_nat] at h
                                  try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                  try rw [show (8) + (3) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (3) (10) (7)
                                  try rw [show (10) + (7) + 1 + (3) = 21 by lib_nat] at h
                                  try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                  try rw [show (10) + (3) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (19)))))) := by
                                  have h := A2.mk K O x hT (6) (12) (2)
                                  try rw [show (12) + (2) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (12) + (2) + 1 = 15 by lib_nat] at h
                                  try rw [show (12) + (6) = 18 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (19)))))) := by
                                  have h := A2.mk K O x hT (4) (14) (2)
                                  try rw [show (14) + (2) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (14) + (2) + 1 = 17 by lib_nat] at h
                                  try rw [show (14) + (4) = 18 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (3) (16) (1)
                                  try rw [show (16) + (1) + 1 + (3) = 21 by lib_nat] at h
                                  try rw [show (16) + (1) + 1 = 18 by lib_nat] at h
                                  try rw [show (16) + (3) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (19))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (4) (8) (9)
                                    try rw [show (8) + (9) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                    try rw [show (8) + (4) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (15)))))) := by
                                    have h := A2.mk K O x hT (4) (10) (7)
                                    try rw [show (10) + (7) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                    try rw [show (10) + (4) = 14 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (19)))))) := by
                                    have h := A2.mk K O x hT (6) (12) (3)
                                    try rw [show (12) + (3) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (12) + (3) + 1 = 16 by lib_nat] at h
                                    try rw [show (12) + (6) = 18 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (19)))))) := by
                                    have h := A2.mk K O x hT (4) (14) (3)
                                    try rw [show (14) + (3) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (14) + (3) + 1 = 18 by lib_nat] at h
                                    try rw [show (14) + (4) = 18 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (21)))))) := by
                                    have h := A2.mk K O x hT (4) (16) (1)
                                    try rw [show (16) + (1) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (16) + (1) + 1 = 18 by lib_nat] at h
                                    try rw [show (16) + (4) = 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (19))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (19)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (5) (8) (9)
                                      try rw [show (8) + (9) + 1 + (5) = 23 by lib_nat] at h
                                      try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                      try rw [show (8) + (5) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (24))) (K.neg (K.mul (Zs K x (19)) (Zs K x (16)))))) := by
                                      have h := A2.mk K O x hT (5) (10) (7)
                                      try rw [show (10) + (7) + 1 + (5) = 23 by lib_nat] at h
                                      try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                      try rw [show (10) + (5) = 15 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (19)))))) := by
                                      have h := A2.mk K O x hT (6) (12) (4)
                                      try rw [show (12) + (4) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (12) + (4) + 1 = 17 by lib_nat] at h
                                      try rw [show (12) + (6) = 18 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (24))) (K.neg (K.mul (Zs K x (19)) (Zs K x (20)))))) := by
                                      have h := A2.mk K O x hT (5) (14) (3)
                                      try rw [show (14) + (3) + 1 + (5) = 23 by lib_nat] at h
                                      try rw [show (14) + (3) + 1 = 18 by lib_nat] at h
                                      try rw [show (14) + (5) = 19 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (24))) (K.neg (K.mul (Zs K x (19)) (Zs K x (22)))))) := by
                                      have h := A2.mk K O x hT (5) (16) (1)
                                      try rw [show (16) + (1) + 1 + (5) = 23 by lib_nat] at h
                                      try rw [show (16) + (1) + 1 = 18 by lib_nat] at h
                                      try rw [show (16) + (5) = 21 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (19))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (6) (8) (9)
                                        try rw [show (8) + (9) + 1 + (6) = 24 by lib_nat] at h
                                        try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                        try rw [show (8) + (6) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (17)))))) := by
                                        have h := A2.mk K O x hT (6) (10) (7)
                                        try rw [show (10) + (7) + 1 + (6) = 24 by lib_nat] at h
                                        try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                        try rw [show (10) + (6) = 16 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (19)))))) := by
                                        have h := A2.mk K O x hT (6) (12) (5)
                                        try rw [show (12) + (5) + 1 + (6) = 24 by lib_nat] at h
                                        try rw [show (12) + (5) + 1 = 18 by lib_nat] at h
                                        try rw [show (12) + (6) = 18 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (21)))))) := by
                                        have h := A2.mk K O x hT (6) (14) (3)
                                        try rw [show (14) + (3) + 1 + (6) = 24 by lib_nat] at h
                                        try rw [show (14) + (3) + 1 = 18 by lib_nat] at h
                                        try rw [show (14) + (6) = 20 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (23)))))) := by
                                        have h := A2.mk K O x hT (6) (16) (1)
                                        try rw [show (16) + (1) + 1 + (6) = 24 by lib_nat] at h
                                        try rw [show (16) + (1) + 1 = 18 by lib_nat] at h
                                        try rw [show (16) + (6) = 22 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (19))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (7) (8) (9)
                                          try rw [show (8) + (9) + 1 + (7) = 25 by lib_nat] at h
                                          try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                          try rw [show (8) + (7) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (18)))))) := by
                                          have h := A2.mk K O x hT (7) (10) (7)
                                          try rw [show (10) + (7) + 1 + (7) = 25 by lib_nat] at h
                                          try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                          try rw [show (10) + (7) = 17 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (20)))))) := by
                                          have h := A2.mk K O x hT (7) (12) (5)
                                          try rw [show (12) + (5) + 1 + (7) = 25 by lib_nat] at h
                                          try rw [show (12) + (5) + 1 = 18 by lib_nat] at h
                                          try rw [show (12) + (7) = 19 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (22)))))) := by
                                          have h := A2.mk K O x hT (7) (14) (3)
                                          try rw [show (14) + (3) + 1 + (7) = 25 by lib_nat] at h
                                          try rw [show (14) + (3) + 1 = 18 by lib_nat] at h
                                          try rw [show (14) + (7) = 21 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (24)))))) := by
                                          have h := A2.mk K O x hT (7) (16) (1)
                                          try rw [show (16) + (1) + 1 + (7) = 25 by lib_nat] at h
                                          try rw [show (16) + (1) + 1 = 18 by lib_nat] at h
                                          try rw [show (16) + (7) = 23 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (27))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (19))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (7) (9) (8)
                                            try rw [show (9) + (8) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (9) + (8) + 1 = 18 by lib_nat] at h
                                            try rw [show (9) + (7) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (7) (9) (10)
                                            try rw [show (9) + (10) + 1 + (7) = 27 by lib_nat] at h
                                            try rw [show (9) + (10) + 1 = 20 by lib_nat] at h
                                            try rw [show (9) + (7) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (26)) (Zs K x (28))) (Zs K x (10))) (K.neg (K.mul (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (27))))) := A1.Dn K O x hD (9) (17) (9) (10) (11) (26) (27) (28) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (27))) (K.neg (K.mul (Zs K x (21)) (Zs K x (19)))))) := by
                                            have h := A2.mk K O x hT (6) (12) (7)
                                            try rw [show (12) + (7) + 1 + (6) = 26 by lib_nat] at h
                                            try rw [show (12) + (7) + 1 = 20 by lib_nat] at h
                                            try rw [show (12) + (6) = 18 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (27))) (K.neg (K.mul (Zs K x (23)) (Zs K x (19)))))) := by
                                            have h := A2.mk K O x hT (4) (14) (7)
                                            try rw [show (14) + (7) + 1 + (4) = 26 by lib_nat] at h
                                            try rw [show (14) + (7) + 1 = 22 by lib_nat] at h
                                            try rw [show (14) + (4) = 18 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (19)))))) := by
                                            have h := A2.mk K O x hT (2) (16) (1)
                                            try rw [show (16) + (1) + 1 + (2) = 20 by lib_nat] at h
                                            try rw [show (16) + (1) + 1 = 18 by lib_nat] at h
                                            try rw [show (16) + (2) = 18 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (27))) (K.neg (K.mul (Zs K x (25)) (Zs K x (19)))))) := by
                                            have h := A2.mk K O x hT (2) (16) (7)
                                            try rw [show (16) + (7) + 1 + (2) = 26 by lib_nat] at h
                                            try rw [show (16) + (7) + 1 = 24 by lib_nat] at h
                                            try rw [show (16) + (2) = 18 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (28))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (19))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (11)))))) := by
                                              have h := A2.mk K O x hT (2) (8) (16)
                                              try rw [show (8) + (16) + 1 + (2) = 27 by lib_nat] at h
                                              try rw [show (8) + (16) + 1 = 25 by lib_nat] at h
                                              try rw [show (8) + (2) = 10 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (18)))))) := by
                                              have h := A2.mk K O x hT (7) (10) (7)
                                              try rw [show (10) + (7) + 1 + (7) = 25 by lib_nat] at h
                                              try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                              try rw [show (10) + (7) = 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (18)))))) := by
                                              have h := A2.mk K O x hT (7) (10) (9)
                                              try rw [show (10) + (9) + 1 + (7) = 27 by lib_nat] at h
                                              try rw [show (10) + (9) + 1 = 20 by lib_nat] at h
                                              try rw [show (10) + (7) = 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (20)))))) := by
                                              have h := A2.mk K O x hT (7) (12) (7)
                                              try rw [show (12) + (7) + 1 + (7) = 27 by lib_nat] at h
                                              try rw [show (12) + (7) + 1 = 20 by lib_nat] at h
                                              try rw [show (12) + (7) = 19 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (28))) (K.neg (K.mul (Zs K x (24)) (Zs K x (19)))))) := by
                                              have h := A2.mk K O x hT (4) (14) (8)
                                              try rw [show (14) + (8) + 1 + (4) = 27 by lib_nat] at h
                                              try rw [show (14) + (8) + 1 = 23 by lib_nat] at h
                                              try rw [show (14) + (4) = 18 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (19)))))) := by
                                              have h := A2.mk K O x hT (2) (16) (8)
                                              try rw [show (16) + (8) + 1 + (2) = 27 by lib_nat] at h
                                              try rw [show (16) + (8) + 1 = 25 by lib_nat] at h
                                              try rw [show (16) + (2) = 18 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (19))) (K.neg (K.mul (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (21))))) := A1.Dn K O x hD (18) (2) (18) (19) (20) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (29))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (19))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (29))) (K.neg (K.mul (Zs K x (26)) (Zs K x (12)))))) := by
                                                have h := A2.mk K O x hT (3) (8) (16)
                                                try rw [show (8) + (16) + 1 + (3) = 28 by lib_nat] at h
                                                try rw [show (8) + (16) + 1 = 25 by lib_nat] at h
                                                try rw [show (8) + (3) = 11 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (12)))))) := by
                                                have h := A2.mk K O x hT (1) (10) (16)
                                                try rw [show (10) + (16) + 1 + (1) = 28 by lib_nat] at h
                                                try rw [show (10) + (16) + 1 = 27 by lib_nat] at h
                                                try rw [show (10) + (1) = 11 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (19)))))) := by
                                                have h := A2.mk K O x hT (7) (11) (6)
                                                try rw [show (11) + (6) + 1 + (7) = 25 by lib_nat] at h
                                                try rw [show (11) + (6) + 1 = 18 by lib_nat] at h
                                                try rw [show (11) + (7) = 18 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (19)))))) := by
                                                have h := A2.mk K O x hT (7) (11) (8)
                                                try rw [show (11) + (8) + 1 + (7) = 27 by lib_nat] at h
                                                try rw [show (11) + (8) + 1 = 20 by lib_nat] at h
                                                try rw [show (11) + (7) = 18 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (29))) (K.neg (K.mul (Zs K x (23)) (Zs K x (19)))))) := by
                                                have h := A2.mk K O x hT (6) (12) (9)
                                                try rw [show (12) + (9) + 1 + (6) = 28 by lib_nat] at h
                                                try rw [show (12) + (9) + 1 = 22 by lib_nat] at h
                                                try rw [show (12) + (6) = 18 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (29))) (K.neg (K.mul (Zs K x (25)) (Zs K x (19)))))) := by
                                                have h := A2.mk K O x hT (4) (14) (9)
                                                try rw [show (14) + (9) + 1 + (4) = 28 by lib_nat] at h
                                                try rw [show (14) + (9) + 1 = 24 by lib_nat] at h
                                                try rw [show (14) + (4) = 18 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (29))) (K.neg (K.mul (Zs K x (27)) (Zs K x (19)))))) := by
                                                have h := A2.mk K O x hT (2) (16) (9)
                                                try rw [show (16) + (9) + 1 + (2) = 28 by lib_nat] at h
                                                try rw [show (16) + (9) + 1 = 26 by lib_nat] at h
                                                try rw [show (16) + (2) = 18 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (30))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (19))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (30))) (K.neg (K.mul (Zs K x (27)) (Zs K x (12)))))) := by
                                                  have h := A2.mk K O x hT (3) (8) (17)
                                                  try rw [show (8) + (17) + 1 + (3) = 29 by lib_nat] at h
                                                  try rw [show (8) + (17) + 1 = 26 by lib_nat] at h
                                                  try rw [show (8) + (3) = 11 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (12)))))) := by
                                                  have h := A2.mk K O x hT (1) (10) (17)
                                                  try rw [show (10) + (17) + 1 + (1) = 29 by lib_nat] at h
                                                  try rw [show (10) + (17) + 1 = 28 by lib_nat] at h
                                                  try rw [show (10) + (1) = 11 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (19)))))) := by
                                                  have h := A2.mk K O x hT (7) (11) (7)
                                                  try rw [show (11) + (7) + 1 + (7) = 26 by lib_nat] at h
                                                  try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                                  try rw [show (11) + (7) = 18 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (19)))))) := by
                                                  have h := A2.mk K O x hT (7) (11) (9)
                                                  try rw [show (11) + (9) + 1 + (7) = 28 by lib_nat] at h
                                                  try rw [show (11) + (9) + 1 = 21 by lib_nat] at h
                                                  try rw [show (11) + (7) = 18 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (30))) (K.neg (K.mul (Zs K x (24)) (Zs K x (19)))))) := by
                                                  have h := A2.mk K O x hT (6) (12) (10)
                                                  try rw [show (12) + (10) + 1 + (6) = 29 by lib_nat] at h
                                                  try rw [show (12) + (10) + 1 = 23 by lib_nat] at h
                                                  try rw [show (12) + (6) = 18 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (30))) (K.neg (K.mul (Zs K x (26)) (Zs K x (19)))))) := by
                                                  have h := A2.mk K O x hT (4) (14) (10)
                                                  try rw [show (14) + (10) + 1 + (4) = 29 by lib_nat] at h
                                                  try rw [show (14) + (10) + 1 = 25 by lib_nat] at h
                                                  try rw [show (14) + (4) = 18 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (30))) (K.neg (K.mul (Zs K x (28)) (Zs K x (19)))))) := by
                                                  have h := A2.mk K O x hT (2) (16) (10)
                                                  try rw [show (16) + (10) + 1 + (2) = 29 by lib_nat] at h
                                                  try rw [show (16) + (10) + 1 = 27 by lib_nat] at h
                                                  try rw [show (16) + (2) = 18 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (31))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29))) (Zs K x (19))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (31))) (K.neg (K.mul (Zs K x (28)) (Zs K x (12)))))) := by
                                                    have h := A2.mk K O x hT (3) (8) (18)
                                                    try rw [show (8) + (18) + 1 + (3) = 30 by lib_nat] at h
                                                    try rw [show (8) + (18) + 1 = 27 by lib_nat] at h
                                                    try rw [show (8) + (3) = 11 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (19)))))) := by
                                                    have h := A2.mk K O x hT (7) (11) (8)
                                                    try rw [show (11) + (8) + 1 + (7) = 27 by lib_nat] at h
                                                    try rw [show (11) + (8) + 1 = 20 by lib_nat] at h
                                                    try rw [show (11) + (7) = 18 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (19)))))) := by
                                                    have h := A2.mk K O x hT (7) (11) (10)
                                                    try rw [show (11) + (10) + 1 + (7) = 29 by lib_nat] at h
                                                    try rw [show (11) + (10) + 1 = 22 by lib_nat] at h
                                                    try rw [show (11) + (7) = 18 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (32))) (K.neg (K.mul (Zs K x (25)) (Zs K x (19)))))) := by
                                                    have h := A2.mk K O x hT (7) (11) (12)
                                                    try rw [show (11) + (12) + 1 + (7) = 31 by lib_nat] at h
                                                    try rw [show (11) + (12) + 1 = 24 by lib_nat] at h
                                                    try rw [show (11) + (7) = 18 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (30)) (Zs K x (32))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (31))))) := A1.Dn K O x hD (11) (19) (11) (12) (13) (30) (31) (32) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (31))) (K.neg (K.mul (Zs K x (27)) (Zs K x (19)))))) := by
                                                    have h := A2.mk K O x hT (4) (14) (11)
                                                    try rw [show (14) + (11) + 1 + (4) = 30 by lib_nat] at h
                                                    try rw [show (14) + (11) + 1 = 26 by lib_nat] at h
                                                    try rw [show (14) + (4) = 18 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (31))) (K.neg (K.mul (Zs K x (29)) (Zs K x (19)))))) := by
                                                    have h := A2.mk K O x hT (2) (16) (11)
                                                    try rw [show (16) + (11) + 1 + (2) = 30 by lib_nat] at h
                                                    try rw [show (16) + (11) + 1 = 28 by lib_nat] at h
                                                    try rw [show (16) + (2) = 18 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (32))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (30))) (Zs K x (19))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (32))) (K.neg (K.mul (Zs K x (29)) (Zs K x (12)))))) := by
                                                      have h := A2.mk K O x hT (3) (8) (19)
                                                      try rw [show (8) + (19) + 1 + (3) = 31 by lib_nat] at h
                                                      try rw [show (8) + (19) + 1 = 28 by lib_nat] at h
                                                      try rw [show (8) + (3) = 11 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (19)))))) := by
                                                      have h := A2.mk K O x hT (7) (11) (9)
                                                      try rw [show (11) + (9) + 1 + (7) = 28 by lib_nat] at h
                                                      try rw [show (11) + (9) + 1 = 21 by lib_nat] at h
                                                      try rw [show (11) + (7) = 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (31))) (K.neg (K.mul (Zs K x (24)) (Zs K x (19)))))) := by
                                                      have h := A2.mk K O x hT (7) (11) (11)
                                                      try rw [show (11) + (11) + 1 + (7) = 30 by lib_nat] at h
                                                      try rw [show (11) + (11) + 1 = 23 by lib_nat] at h
                                                      try rw [show (11) + (7) = 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (33))) (K.neg (K.mul (Zs K x (26)) (Zs K x (19)))))) := by
                                                      have h := A2.mk K O x hT (7) (11) (13)
                                                      try rw [show (11) + (13) + 1 + (7) = 32 by lib_nat] at h
                                                      try rw [show (11) + (13) + 1 = 25 by lib_nat] at h
                                                      try rw [show (11) + (7) = 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (31)) (Zs K x (33))) (Zs K x (12))) (K.neg (K.mul (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (32))))) := A1.Dn K O x hD (11) (20) (11) (12) (13) (31) (32) (33) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (32))) (K.neg (K.mul (Zs K x (28)) (Zs K x (19)))))) := by
                                                      have h := A2.mk K O x hT (4) (14) (12)
                                                      try rw [show (14) + (12) + 1 + (4) = 31 by lib_nat] at h
                                                      try rw [show (14) + (12) + 1 = 27 by lib_nat] at h
                                                      try rw [show (14) + (4) = 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (32))) (K.neg (K.mul (Zs K x (30)) (Zs K x (19)))))) := by
                                                      have h := A2.mk K O x hT (2) (16) (12)
                                                      try rw [show (16) + (12) + 1 + (2) = 31 by lib_nat] at h
                                                      try rw [show (16) + (12) + 1 = 29 by lib_nat] at h
                                                      try rw [show (16) + (2) = 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (33))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (27))) (Zs K x (29))) (Zs K x (31))) (Zs K x (19))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (33))) (K.neg (K.mul (Zs K x (30)) (Zs K x (12)))))) := by
                                                        have h := A2.mk K O x hT (3) (8) (20)
                                                        try rw [show (8) + (20) + 1 + (3) = 32 by lib_nat] at h
                                                        try rw [show (8) + (20) + 1 = 29 by lib_nat] at h
                                                        try rw [show (8) + (3) = 11 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (33))) (K.neg (K.mul (Zs K x (32)) (Zs K x (12)))))) := by
                                                        have h := A2.mk K O x hT (1) (10) (20)
                                                        try rw [show (10) + (20) + 1 + (1) = 32 by lib_nat] at h
                                                        try rw [show (10) + (20) + 1 = 31 by lib_nat] at h
                                                        try rw [show (10) + (1) = 11 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (19)))))) := by
                                                        have h := A2.mk K O x hT (7) (11) (10)
                                                        try rw [show (11) + (10) + 1 + (7) = 29 by lib_nat] at h
                                                        try rw [show (11) + (10) + 1 = 22 by lib_nat] at h
                                                        try rw [show (11) + (7) = 18 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (32))) (K.neg (K.mul (Zs K x (25)) (Zs K x (19)))))) := by
                                                        have h := A2.mk K O x hT (7) (11) (12)
                                                        try rw [show (11) + (12) + 1 + (7) = 31 by lib_nat] at h
                                                        try rw [show (11) + (12) + 1 = 24 by lib_nat] at h
                                                        try rw [show (11) + (7) = 18 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (33))) (K.neg (K.mul (Zs K x (27)) (Zs K x (19)))))) := by
                                                        have h := A2.mk K O x hT (6) (12) (13)
                                                        try rw [show (12) + (13) + 1 + (6) = 32 by lib_nat] at h
                                                        try rw [show (12) + (13) + 1 = 26 by lib_nat] at h
                                                        try rw [show (12) + (6) = 18 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (33))) (K.neg (K.mul (Zs K x (29)) (Zs K x (19)))))) := by
                                                        have h := A2.mk K O x hT (4) (14) (13)
                                                        try rw [show (14) + (13) + 1 + (4) = 32 by lib_nat] at h
                                                        try rw [show (14) + (13) + 1 = 28 by lib_nat] at h
                                                        try rw [show (14) + (4) = 18 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (33))) (K.neg (K.mul (Zs K x (31)) (Zs K x (19)))))) := by
                                                        have h := A2.mk K O x hT (2) (16) (13)
                                                        try rw [show (16) + (13) + 1 + (2) = 32 by lib_nat] at h
                                                        try rw [show (16) + (13) + 1 = 30 by lib_nat] at h
                                                        try rw [show (16) + (2) = 18 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                    | succ w =>
                                                      rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (9)) (Zs K x (11))) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (w + 34))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 24)) (Zs K x (w + 26))) (Zs K x (w + 28))) (Zs K x (w + 30))) (Zs K x (w + 32))) (Zs K x (19))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (w + 34))) (K.neg (K.mul (Zs K x (19)) (Zs K x (w + 24)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (8) (9)
                                                        try rw [show (8) + (9) + 1 + (w + 15) = w + 33 by lib_nat] at h
                                                        try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                                        try rw [show (8) + (w + 15) = w + 23 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (w + 34))) (K.neg (K.mul (Zs K x (19)) (Zs K x (w + 26)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (10) (7)
                                                        try rw [show (10) + (7) + 1 + (w + 15) = w + 33 by lib_nat] at h
                                                        try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                                        try rw [show (10) + (w + 15) = w + 25 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (w + 34))) (K.neg (K.mul (Zs K x (19)) (Zs K x (w + 28)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (12) (5)
                                                        try rw [show (12) + (5) + 1 + (w + 15) = w + 33 by lib_nat] at h
                                                        try rw [show (12) + (5) + 1 = 18 by lib_nat] at h
                                                        try rw [show (12) + (w + 15) = w + 27 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (w + 34))) (K.neg (K.mul (Zs K x (19)) (Zs K x (w + 30)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (14) (3)
                                                        try rw [show (14) + (3) + 1 + (w + 15) = w + 33 by lib_nat] at h
                                                        try rw [show (14) + (3) + 1 = 18 by lib_nat] at h
                                                        try rw [show (14) + (w + 15) = w + 29 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (w + 34))) (K.neg (K.mul (Zs K x (19)) (Zs K x (w + 32)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (16) (1)
                                                        try rw [show (16) + (1) + 1 + (w + 15) = w + 33 by lib_nat] at h
                                                        try rw [show (16) + (1) + 1 = 18 by lib_nat] at h
                                                        try rw [show (16) + (w + 15) = w + 31 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                        | succ i =>
                          cases i with
                          | zero =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (21))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (11)) (Zs K x (13))) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (20))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                have h := A2.mk K O x hT (2) (10) (8)
                                try rw [show (10) + (8) + 1 + (2) = 21 by lib_nat] at h
                                try rw [show (10) + (8) + 1 = 19 by lib_nat] at h
                                try rw [show (10) + (2) = 12 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (21))))) := A1.Dn K O x hD (10) (10) (10) (11) (12) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (20)))))) := by
                                have h := A2.mk K O x hT (6) (13) (0)
                                try rw [show (13) + (0) + 1 + (6) = 20 by lib_nat] at h
                                try rw [show (13) + (0) + 1 = 14 by lib_nat] at h
                                try rw [show (13) + (6) = 19 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (20)))))) := by
                                have h := A2.mk K O x hT (3) (16) (1)
                                try rw [show (16) + (1) + 1 + (3) = 21 by lib_nat] at h
                                try rw [show (16) + (1) + 1 = 18 by lib_nat] at h
                                try rw [show (16) + (3) = 19 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (17))) (K.neg (K.mul (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (21))))) := A1.Dn K O x hD (16) (4) (16) (17) (18) (20) (21) (22) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (20))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (2) (9) (9)
                                  try rw [show (9) + (9) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                  try rw [show (9) + (2) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (14)))))) := by
                                  have h := A2.mk K O x hT (2) (11) (7)
                                  try rw [show (11) + (7) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                  try rw [show (11) + (2) = 13 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (6) (13) (1)
                                  try rw [show (13) + (1) + 1 + (6) = 21 by lib_nat] at h
                                  try rw [show (13) + (1) + 1 = 15 by lib_nat] at h
                                  try rw [show (13) + (6) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (4) (15) (1)
                                  try rw [show (15) + (1) + 1 + (4) = 21 by lib_nat] at h
                                  try rw [show (15) + (1) + 1 = 17 by lib_nat] at h
                                  try rw [show (15) + (4) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (2) (17) (1)
                                  try rw [show (17) + (1) + 1 + (2) = 21 by lib_nat] at h
                                  try rw [show (17) + (1) + 1 = 19 by lib_nat] at h
                                  try rw [show (17) + (2) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (13)) (Zs K x (15))) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (20))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (23))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (3) (9) (9)
                                    try rw [show (9) + (9) + 1 + (3) = 22 by lib_nat] at h
                                    try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                    try rw [show (9) + (3) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (23))) (K.neg (K.mul (Zs K x (20)) (Zs K x (15)))))) := by
                                    have h := A2.mk K O x hT (3) (11) (7)
                                    try rw [show (11) + (7) + 1 + (3) = 22 by lib_nat] at h
                                    try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                    try rw [show (11) + (3) = 14 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (20)))))) := by
                                    have h := A2.mk K O x hT (6) (13) (2)
                                    try rw [show (13) + (2) + 1 + (6) = 22 by lib_nat] at h
                                    try rw [show (13) + (2) + 1 = 16 by lib_nat] at h
                                    try rw [show (13) + (6) = 19 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (20)))))) := by
                                    have h := A2.mk K O x hT (4) (15) (2)
                                    try rw [show (15) + (2) + 1 + (4) = 22 by lib_nat] at h
                                    try rw [show (15) + (2) + 1 = 18 by lib_nat] at h
                                    try rw [show (15) + (4) = 19 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (23))) (K.neg (K.mul (Zs K x (20)) (Zs K x (21)))))) := by
                                    have h := A2.mk K O x hT (3) (17) (1)
                                    try rw [show (17) + (1) + 1 + (3) = 22 by lib_nat] at h
                                    try rw [show (17) + (1) + 1 = 19 by lib_nat] at h
                                    try rw [show (17) + (3) = 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (14)) (Zs K x (16))) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (20))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (4) (9) (9)
                                      try rw [show (9) + (9) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                      try rw [show (9) + (4) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (16)))))) := by
                                      have h := A2.mk K O x hT (4) (11) (7)
                                      try rw [show (11) + (7) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                      try rw [show (11) + (4) = 15 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (20)))))) := by
                                      have h := A2.mk K O x hT (6) (13) (3)
                                      try rw [show (13) + (3) + 1 + (6) = 23 by lib_nat] at h
                                      try rw [show (13) + (3) + 1 = 17 by lib_nat] at h
                                      try rw [show (13) + (6) = 19 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (20)))))) := by
                                      have h := A2.mk K O x hT (4) (15) (3)
                                      try rw [show (15) + (3) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (15) + (3) + 1 = 19 by lib_nat] at h
                                      try rw [show (15) + (4) = 19 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (24))) (K.neg (K.mul (Zs K x (20)) (Zs K x (22)))))) := by
                                      have h := A2.mk K O x hT (4) (17) (1)
                                      try rw [show (17) + (1) + 1 + (4) = 23 by lib_nat] at h
                                      try rw [show (17) + (1) + 1 = 19 by lib_nat] at h
                                      try rw [show (17) + (4) = 21 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (15)) (Zs K x (17))) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (20))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (20)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (5) (9) (9)
                                        try rw [show (9) + (9) + 1 + (5) = 24 by lib_nat] at h
                                        try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                        try rw [show (9) + (5) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (25))) (K.neg (K.mul (Zs K x (20)) (Zs K x (17)))))) := by
                                        have h := A2.mk K O x hT (5) (11) (7)
                                        try rw [show (11) + (7) + 1 + (5) = 24 by lib_nat] at h
                                        try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                        try rw [show (11) + (5) = 16 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (20)))))) := by
                                        have h := A2.mk K O x hT (6) (13) (4)
                                        try rw [show (13) + (4) + 1 + (6) = 24 by lib_nat] at h
                                        try rw [show (13) + (4) + 1 = 18 by lib_nat] at h
                                        try rw [show (13) + (6) = 19 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (25))) (K.neg (K.mul (Zs K x (20)) (Zs K x (21)))))) := by
                                        have h := A2.mk K O x hT (5) (15) (3)
                                        try rw [show (15) + (3) + 1 + (5) = 24 by lib_nat] at h
                                        try rw [show (15) + (3) + 1 = 19 by lib_nat] at h
                                        try rw [show (15) + (5) = 20 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (25))) (K.neg (K.mul (Zs K x (20)) (Zs K x (23)))))) := by
                                        have h := A2.mk K O x hT (5) (17) (1)
                                        try rw [show (17) + (1) + 1 + (5) = 24 by lib_nat] at h
                                        try rw [show (17) + (1) + 1 = 19 by lib_nat] at h
                                        try rw [show (17) + (5) = 22 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (16)) (Zs K x (18))) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (20))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (26))) (K.neg (K.mul (Zs K x (20)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (6) (9) (9)
                                          try rw [show (9) + (9) + 1 + (6) = 25 by lib_nat] at h
                                          try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                          try rw [show (9) + (6) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (26))) (K.neg (K.mul (Zs K x (20)) (Zs K x (18)))))) := by
                                          have h := A2.mk K O x hT (6) (11) (7)
                                          try rw [show (11) + (7) + 1 + (6) = 25 by lib_nat] at h
                                          try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                          try rw [show (11) + (6) = 17 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (26))) (K.neg (K.mul (Zs K x (20)) (Zs K x (20)))))) := by
                                          have h := A2.mk K O x hT (6) (13) (5)
                                          try rw [show (13) + (5) + 1 + (6) = 25 by lib_nat] at h
                                          try rw [show (13) + (5) + 1 = 19 by lib_nat] at h
                                          try rw [show (13) + (6) = 19 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (26))) (K.neg (K.mul (Zs K x (20)) (Zs K x (22)))))) := by
                                          have h := A2.mk K O x hT (6) (15) (3)
                                          try rw [show (15) + (3) + 1 + (6) = 25 by lib_nat] at h
                                          try rw [show (15) + (3) + 1 = 19 by lib_nat] at h
                                          try rw [show (15) + (6) = 21 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (26))) (K.neg (K.mul (Zs K x (20)) (Zs K x (24)))))) := by
                                          have h := A2.mk K O x hT (6) (17) (1)
                                          try rw [show (17) + (1) + 1 + (6) = 25 by lib_nat] at h
                                          try rw [show (17) + (1) + 1 = 19 by lib_nat] at h
                                          try rw [show (17) + (6) = 23 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (27))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (17)) (Zs K x (19))) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (20))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (7) (9) (9)
                                            try rw [show (9) + (9) + 1 + (7) = 26 by lib_nat] at h
                                            try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                            try rw [show (9) + (7) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (19)))))) := by
                                            have h := A2.mk K O x hT (7) (11) (7)
                                            try rw [show (11) + (7) + 1 + (7) = 26 by lib_nat] at h
                                            try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                            try rw [show (11) + (7) = 18 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (21)))))) := by
                                            have h := A2.mk K O x hT (7) (13) (5)
                                            try rw [show (13) + (5) + 1 + (7) = 26 by lib_nat] at h
                                            try rw [show (13) + (5) + 1 = 19 by lib_nat] at h
                                            try rw [show (13) + (7) = 20 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (23)))))) := by
                                            have h := A2.mk K O x hT (7) (15) (3)
                                            try rw [show (15) + (3) + 1 + (7) = 26 by lib_nat] at h
                                            try rw [show (15) + (3) + 1 = 19 by lib_nat] at h
                                            try rw [show (15) + (7) = 22 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (25)))))) := by
                                            have h := A2.mk K O x hT (7) (17) (1)
                                            try rw [show (17) + (1) + 1 + (7) = 26 by lib_nat] at h
                                            try rw [show (17) + (1) + 1 = 19 by lib_nat] at h
                                            try rw [show (17) + (7) = 24 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (28))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (18)) (Zs K x (20))) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (20))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (18)))))) := by
                                              have h := A2.mk K O x hT (7) (10) (8)
                                              try rw [show (10) + (8) + 1 + (7) = 26 by lib_nat] at h
                                              try rw [show (10) + (8) + 1 = 19 by lib_nat] at h
                                              try rw [show (10) + (7) = 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (18)))))) := by
                                              have h := A2.mk K O x hT (7) (10) (10)
                                              try rw [show (10) + (10) + 1 + (7) = 28 by lib_nat] at h
                                              try rw [show (10) + (10) + 1 = 21 by lib_nat] at h
                                              try rw [show (10) + (7) = 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (27)) (Zs K x (29))) (Zs K x (11))) (K.neg (K.mul (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (28))))) := A1.Dn K O x hD (10) (17) (10) (11) (12) (27) (28) (29) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (28))) (K.neg (K.mul (Zs K x (22)) (Zs K x (20)))))) := by
                                              have h := A2.mk K O x hT (6) (13) (7)
                                              try rw [show (13) + (7) + 1 + (6) = 27 by lib_nat] at h
                                              try rw [show (13) + (7) + 1 = 21 by lib_nat] at h
                                              try rw [show (13) + (6) = 19 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (28))) (K.neg (K.mul (Zs K x (24)) (Zs K x (20)))))) := by
                                              have h := A2.mk K O x hT (4) (15) (7)
                                              try rw [show (15) + (7) + 1 + (4) = 27 by lib_nat] at h
                                              try rw [show (15) + (7) + 1 = 23 by lib_nat] at h
                                              try rw [show (15) + (4) = 19 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (22))) (K.neg (K.mul (Zs K x (20)) (Zs K x (20)))))) := by
                                              have h := A2.mk K O x hT (2) (17) (1)
                                              try rw [show (17) + (1) + 1 + (2) = 21 by lib_nat] at h
                                              try rw [show (17) + (1) + 1 = 19 by lib_nat] at h
                                              try rw [show (17) + (2) = 19 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (28))) (K.neg (K.mul (Zs K x (26)) (Zs K x (20)))))) := by
                                              have h := A2.mk K O x hT (2) (17) (7)
                                              try rw [show (17) + (7) + 1 + (2) = 27 by lib_nat] at h
                                              try rw [show (17) + (7) + 1 = 25 by lib_nat] at h
                                              try rw [show (17) + (2) = 19 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (29))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (20))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (29))) (K.neg (K.mul (Zs K x (27)) (Zs K x (12)))))) := by
                                                have h := A2.mk K O x hT (2) (9) (16)
                                                try rw [show (9) + (16) + 1 + (2) = 28 by lib_nat] at h
                                                try rw [show (9) + (16) + 1 = 26 by lib_nat] at h
                                                try rw [show (9) + (2) = 11 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (19)))))) := by
                                                have h := A2.mk K O x hT (7) (11) (7)
                                                try rw [show (11) + (7) + 1 + (7) = 26 by lib_nat] at h
                                                try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                                try rw [show (11) + (7) = 18 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (19)))))) := by
                                                have h := A2.mk K O x hT (7) (11) (9)
                                                try rw [show (11) + (9) + 1 + (7) = 28 by lib_nat] at h
                                                try rw [show (11) + (9) + 1 = 21 by lib_nat] at h
                                                try rw [show (11) + (7) = 18 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (21)))))) := by
                                                have h := A2.mk K O x hT (7) (13) (7)
                                                try rw [show (13) + (7) + 1 + (7) = 28 by lib_nat] at h
                                                try rw [show (13) + (7) + 1 = 21 by lib_nat] at h
                                                try rw [show (13) + (7) = 20 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (29))) (K.neg (K.mul (Zs K x (25)) (Zs K x (20)))))) := by
                                                have h := A2.mk K O x hT (4) (15) (8)
                                                try rw [show (15) + (8) + 1 + (4) = 28 by lib_nat] at h
                                                try rw [show (15) + (8) + 1 = 24 by lib_nat] at h
                                                try rw [show (15) + (4) = 19 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (29))) (K.neg (K.mul (Zs K x (27)) (Zs K x (20)))))) := by
                                                have h := A2.mk K O x hT (2) (17) (8)
                                                try rw [show (17) + (8) + 1 + (2) = 28 by lib_nat] at h
                                                try rw [show (17) + (8) + 1 = 26 by lib_nat] at h
                                                try rw [show (17) + (2) = 19 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t6 : O.le K.zero (K.add (K.mul (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (20))) (K.neg (K.mul (K.add (Zs K x (19)) (Zs K x (21))) (Zs K x (22))))) := A1.Dn K O x hD (19) (2) (19) (20) (21) (21) (22) (23) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (30))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (20)) (Zs K x (22))) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (20))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (30))) (K.neg (K.mul (Zs K x (27)) (Zs K x (13)))))) := by
                                                  have h := A2.mk K O x hT (3) (9) (16)
                                                  try rw [show (9) + (16) + 1 + (3) = 29 by lib_nat] at h
                                                  try rw [show (9) + (16) + 1 = 26 by lib_nat] at h
                                                  try rw [show (9) + (3) = 12 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (13)))))) := by
                                                  have h := A2.mk K O x hT (1) (11) (16)
                                                  try rw [show (11) + (16) + 1 + (1) = 29 by lib_nat] at h
                                                  try rw [show (11) + (16) + 1 = 28 by lib_nat] at h
                                                  try rw [show (11) + (1) = 12 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (27))) (K.neg (K.mul (Zs K x (20)) (Zs K x (20)))))) := by
                                                  have h := A2.mk K O x hT (7) (12) (6)
                                                  try rw [show (12) + (6) + 1 + (7) = 26 by lib_nat] at h
                                                  try rw [show (12) + (6) + 1 = 19 by lib_nat] at h
                                                  try rw [show (12) + (7) = 19 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (20)))))) := by
                                                  have h := A2.mk K O x hT (7) (12) (8)
                                                  try rw [show (12) + (8) + 1 + (7) = 28 by lib_nat] at h
                                                  try rw [show (12) + (8) + 1 = 21 by lib_nat] at h
                                                  try rw [show (12) + (7) = 19 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (30))) (K.neg (K.mul (Zs K x (24)) (Zs K x (20)))))) := by
                                                  have h := A2.mk K O x hT (6) (13) (9)
                                                  try rw [show (13) + (9) + 1 + (6) = 29 by lib_nat] at h
                                                  try rw [show (13) + (9) + 1 = 23 by lib_nat] at h
                                                  try rw [show (13) + (6) = 19 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (30))) (K.neg (K.mul (Zs K x (26)) (Zs K x (20)))))) := by
                                                  have h := A2.mk K O x hT (4) (15) (9)
                                                  try rw [show (15) + (9) + 1 + (4) = 29 by lib_nat] at h
                                                  try rw [show (15) + (9) + 1 = 25 by lib_nat] at h
                                                  try rw [show (15) + (4) = 19 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (30))) (K.neg (K.mul (Zs K x (28)) (Zs K x (20)))))) := by
                                                  have h := A2.mk K O x hT (2) (17) (9)
                                                  try rw [show (17) + (9) + 1 + (2) = 29 by lib_nat] at h
                                                  try rw [show (17) + (9) + 1 = 27 by lib_nat] at h
                                                  try rw [show (17) + (2) = 19 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (31))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (21)) (Zs K x (23))) (Zs K x (25))) (Zs K x (27))) (Zs K x (29))) (Zs K x (20))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (31))) (K.neg (K.mul (Zs K x (28)) (Zs K x (13)))))) := by
                                                    have h := A2.mk K O x hT (3) (9) (17)
                                                    try rw [show (9) + (17) + 1 + (3) = 30 by lib_nat] at h
                                                    try rw [show (9) + (17) + 1 = 27 by lib_nat] at h
                                                    try rw [show (9) + (3) = 12 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (31))) (K.neg (K.mul (Zs K x (30)) (Zs K x (13)))))) := by
                                                    have h := A2.mk K O x hT (1) (11) (17)
                                                    try rw [show (11) + (17) + 1 + (1) = 30 by lib_nat] at h
                                                    try rw [show (11) + (17) + 1 = 29 by lib_nat] at h
                                                    try rw [show (11) + (1) = 12 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (28))) (K.neg (K.mul (Zs K x (21)) (Zs K x (20)))))) := by
                                                    have h := A2.mk K O x hT (7) (12) (7)
                                                    try rw [show (12) + (7) + 1 + (7) = 27 by lib_nat] at h
                                                    try rw [show (12) + (7) + 1 = 20 by lib_nat] at h
                                                    try rw [show (12) + (7) = 19 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (20)))))) := by
                                                    have h := A2.mk K O x hT (7) (12) (9)
                                                    try rw [show (12) + (9) + 1 + (7) = 29 by lib_nat] at h
                                                    try rw [show (12) + (9) + 1 = 22 by lib_nat] at h
                                                    try rw [show (12) + (7) = 19 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (31))) (K.neg (K.mul (Zs K x (25)) (Zs K x (20)))))) := by
                                                    have h := A2.mk K O x hT (6) (13) (10)
                                                    try rw [show (13) + (10) + 1 + (6) = 30 by lib_nat] at h
                                                    try rw [show (13) + (10) + 1 = 24 by lib_nat] at h
                                                    try rw [show (13) + (6) = 19 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (31))) (K.neg (K.mul (Zs K x (27)) (Zs K x (20)))))) := by
                                                    have h := A2.mk K O x hT (4) (15) (10)
                                                    try rw [show (15) + (10) + 1 + (4) = 30 by lib_nat] at h
                                                    try rw [show (15) + (10) + 1 = 26 by lib_nat] at h
                                                    try rw [show (15) + (4) = 19 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (31))) (K.neg (K.mul (Zs K x (29)) (Zs K x (20)))))) := by
                                                    have h := A2.mk K O x hT (2) (17) (10)
                                                    try rw [show (17) + (10) + 1 + (2) = 30 by lib_nat] at h
                                                    try rw [show (17) + (10) + 1 = 28 by lib_nat] at h
                                                    try rw [show (17) + (2) = 19 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (32))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (22)) (Zs K x (24))) (Zs K x (26))) (Zs K x (28))) (Zs K x (30))) (Zs K x (20))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (32))) (K.neg (K.mul (Zs K x (29)) (Zs K x (13)))))) := by
                                                      have h := A2.mk K O x hT (3) (9) (18)
                                                      try rw [show (9) + (18) + 1 + (3) = 31 by lib_nat] at h
                                                      try rw [show (9) + (18) + 1 = 28 by lib_nat] at h
                                                      try rw [show (9) + (3) = 12 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (29))) (K.neg (K.mul (Zs K x (22)) (Zs K x (20)))))) := by
                                                      have h := A2.mk K O x hT (7) (12) (8)
                                                      try rw [show (12) + (8) + 1 + (7) = 28 by lib_nat] at h
                                                      try rw [show (12) + (8) + 1 = 21 by lib_nat] at h
                                                      try rw [show (12) + (7) = 19 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (31))) (K.neg (K.mul (Zs K x (24)) (Zs K x (20)))))) := by
                                                      have h := A2.mk K O x hT (7) (12) (10)
                                                      try rw [show (12) + (10) + 1 + (7) = 30 by lib_nat] at h
                                                      try rw [show (12) + (10) + 1 = 23 by lib_nat] at h
                                                      try rw [show (12) + (7) = 19 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (33))) (K.neg (K.mul (Zs K x (26)) (Zs K x (20)))))) := by
                                                      have h := A2.mk K O x hT (7) (12) (12)
                                                      try rw [show (12) + (12) + 1 + (7) = 32 by lib_nat] at h
                                                      try rw [show (12) + (12) + 1 = 25 by lib_nat] at h
                                                      try rw [show (12) + (7) = 19 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (31)) (Zs K x (33))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (32))))) := A1.Dn K O x hD (12) (19) (12) (13) (14) (31) (32) (33) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                    have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (32))) (K.neg (K.mul (Zs K x (28)) (Zs K x (20)))))) := by
                                                      have h := A2.mk K O x hT (4) (15) (11)
                                                      try rw [show (15) + (11) + 1 + (4) = 31 by lib_nat] at h
                                                      try rw [show (15) + (11) + 1 = 27 by lib_nat] at h
                                                      try rw [show (15) + (4) = 19 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (32))) (K.neg (K.mul (Zs K x (30)) (Zs K x (20)))))) := by
                                                      have h := A2.mk K O x hT (2) (17) (11)
                                                      try rw [show (17) + (11) + 1 + (2) = 31 by lib_nat] at h
                                                      try rw [show (17) + (11) + 1 = 29 by lib_nat] at h
                                                      try rw [show (17) + (2) = 19 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (33))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (23)) (Zs K x (25))) (Zs K x (27))) (Zs K x (29))) (Zs K x (31))) (Zs K x (20))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (33))) (K.neg (K.mul (Zs K x (30)) (Zs K x (13)))))) := by
                                                        have h := A2.mk K O x hT (3) (9) (19)
                                                        try rw [show (9) + (19) + 1 + (3) = 32 by lib_nat] at h
                                                        try rw [show (9) + (19) + 1 = 29 by lib_nat] at h
                                                        try rw [show (9) + (3) = 12 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (30))) (K.neg (K.mul (Zs K x (23)) (Zs K x (20)))))) := by
                                                        have h := A2.mk K O x hT (7) (12) (9)
                                                        try rw [show (12) + (9) + 1 + (7) = 29 by lib_nat] at h
                                                        try rw [show (12) + (9) + 1 = 22 by lib_nat] at h
                                                        try rw [show (12) + (7) = 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (32))) (K.neg (K.mul (Zs K x (25)) (Zs K x (20)))))) := by
                                                        have h := A2.mk K O x hT (7) (12) (11)
                                                        try rw [show (12) + (11) + 1 + (7) = 31 by lib_nat] at h
                                                        try rw [show (12) + (11) + 1 = 24 by lib_nat] at h
                                                        try rw [show (12) + (7) = 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (34))) (K.neg (K.mul (Zs K x (27)) (Zs K x (20)))))) := by
                                                        have h := A2.mk K O x hT (7) (12) (13)
                                                        try rw [show (12) + (13) + 1 + (7) = 33 by lib_nat] at h
                                                        try rw [show (12) + (13) + 1 = 26 by lib_nat] at h
                                                        try rw [show (12) + (7) = 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (32)) (Zs K x (34))) (Zs K x (13))) (K.neg (K.mul (K.add (Zs K x (12)) (Zs K x (14))) (Zs K x (33))))) := A1.Dn K O x hD (12) (20) (12) (13) (14) (32) (33) (34) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                                                      have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (33))) (K.neg (K.mul (Zs K x (29)) (Zs K x (20)))))) := by
                                                        have h := A2.mk K O x hT (4) (15) (12)
                                                        try rw [show (15) + (12) + 1 + (4) = 32 by lib_nat] at h
                                                        try rw [show (15) + (12) + 1 = 28 by lib_nat] at h
                                                        try rw [show (15) + (4) = 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (33))) (K.neg (K.mul (Zs K x (31)) (Zs K x (20)))))) := by
                                                        have h := A2.mk K O x hT (2) (17) (12)
                                                        try rw [show (17) + (12) + 1 + (2) = 32 by lib_nat] at h
                                                        try rw [show (17) + (12) + 1 = 30 by lib_nat] at h
                                                        try rw [show (17) + (2) = 19 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (34))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (24)) (Zs K x (26))) (Zs K x (28))) (Zs K x (30))) (Zs K x (32))) (Zs K x (20))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (34))) (K.neg (K.mul (Zs K x (31)) (Zs K x (13)))))) := by
                                                          have h := A2.mk K O x hT (3) (9) (20)
                                                          try rw [show (9) + (20) + 1 + (3) = 33 by lib_nat] at h
                                                          try rw [show (9) + (20) + 1 = 30 by lib_nat] at h
                                                          try rw [show (9) + (3) = 12 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (34))) (K.neg (K.mul (Zs K x (33)) (Zs K x (13)))))) := by
                                                          have h := A2.mk K O x hT (1) (11) (20)
                                                          try rw [show (11) + (20) + 1 + (1) = 33 by lib_nat] at h
                                                          try rw [show (11) + (20) + 1 = 32 by lib_nat] at h
                                                          try rw [show (11) + (1) = 12 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (31))) (K.neg (K.mul (Zs K x (24)) (Zs K x (20)))))) := by
                                                          have h := A2.mk K O x hT (7) (12) (10)
                                                          try rw [show (12) + (10) + 1 + (7) = 30 by lib_nat] at h
                                                          try rw [show (12) + (10) + 1 = 23 by lib_nat] at h
                                                          try rw [show (12) + (7) = 19 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (33))) (K.neg (K.mul (Zs K x (26)) (Zs K x (20)))))) := by
                                                          have h := A2.mk K O x hT (7) (12) (12)
                                                          try rw [show (12) + (12) + 1 + (7) = 32 by lib_nat] at h
                                                          try rw [show (12) + (12) + 1 = 25 by lib_nat] at h
                                                          try rw [show (12) + (7) = 19 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (34))) (K.neg (K.mul (Zs K x (28)) (Zs K x (20)))))) := by
                                                          have h := A2.mk K O x hT (6) (13) (13)
                                                          try rw [show (13) + (13) + 1 + (6) = 33 by lib_nat] at h
                                                          try rw [show (13) + (13) + 1 = 27 by lib_nat] at h
                                                          try rw [show (13) + (6) = 19 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t5 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (34))) (K.neg (K.mul (Zs K x (30)) (Zs K x (20)))))) := by
                                                          have h := A2.mk K O x hT (4) (15) (13)
                                                          try rw [show (15) + (13) + 1 + (4) = 33 by lib_nat] at h
                                                          try rw [show (15) + (13) + 1 = 29 by lib_nat] at h
                                                          try rw [show (15) + (4) = 19 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t6 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (34))) (K.neg (K.mul (Zs K x (32)) (Zs K x (20)))))) := by
                                                          have h := A2.mk K O x hT (2) (17) (13)
                                                          try rw [show (17) + (13) + 1 + (2) = 33 by lib_nat] at h
                                                          try rw [show (17) + (13) + 1 = 31 by lib_nat] at h
                                                          try rw [show (17) + (2) = 19 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) t5) t6) (by lib_ring)
                                                      | succ w =>
                                                        rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (10)) (Zs K x (12))) (Zs K x (14))) (Zs K x (16))) (Zs K x (18))) (Zs K x (w + 35))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (w + 25)) (Zs K x (w + 27))) (Zs K x (w + 29))) (Zs K x (w + 31))) (Zs K x (w + 33))) (Zs K x (20))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (w + 35))) (K.neg (K.mul (Zs K x (20)) (Zs K x (w + 25)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (9) (9)
                                                          try rw [show (9) + (9) + 1 + (w + 15) = w + 34 by lib_nat] at h
                                                          try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                                          try rw [show (9) + (w + 15) = w + 24 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (w + 35))) (K.neg (K.mul (Zs K x (20)) (Zs K x (w + 27)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (11) (7)
                                                          try rw [show (11) + (7) + 1 + (w + 15) = w + 34 by lib_nat] at h
                                                          try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                                          try rw [show (11) + (w + 15) = w + 26 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (w + 35))) (K.neg (K.mul (Zs K x (20)) (Zs K x (w + 29)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (13) (5)
                                                          try rw [show (13) + (5) + 1 + (w + 15) = w + 34 by lib_nat] at h
                                                          try rw [show (13) + (5) + 1 = 19 by lib_nat] at h
                                                          try rw [show (13) + (w + 15) = w + 28 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (w + 35))) (K.neg (K.mul (Zs K x (20)) (Zs K x (w + 31)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (15) (3)
                                                          try rw [show (15) + (3) + 1 + (w + 15) = w + 34 by lib_nat] at h
                                                          try rw [show (15) + (3) + 1 = 19 by lib_nat] at h
                                                          try rw [show (15) + (w + 15) = w + 30 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (w + 35))) (K.neg (K.mul (Zs K x (20)) (Zs K x (w + 33)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (17) (1)
                                                          try rw [show (17) + (1) + 1 + (w + 15) = w + 34 by lib_nat] at h
                                                          try rw [show (17) + (1) + 1 = 19 by lib_nat] at h
                                                          try rw [show (17) + (w + 15) = w + 32 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                          | succ a =>
                            cases w with
                            | zero =>
                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0 + 1 = a + 14 by lib_nat]
                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 22))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 12)) (Zs K x (a + 14))) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20))) (Zs K x (a + 21))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 12)))))) := by
                                have h := A2.mk K O x hT (1) (a + 10) (9)
                                try rw [show (a + 10) + (9) + 1 + (1) = a + 21 by lib_nat] at h
                                try rw [show (a + 10) + (9) + 1 = a + 20 by lib_nat] at h
                                try rw [show (a + 10) + (1) = a + 11 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 21)))))) := by
                                have h := A2.mk K O x hT (8) (a + 12) (0)
                                try rw [show (a + 12) + (0) + 1 + (8) = a + 21 by lib_nat] at h
                                try rw [show (a + 12) + (0) + 1 = a + 13 by lib_nat] at h
                                try rw [show (a + 12) + (8) = a + 20 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 21)))))) := by
                                have h := A2.mk K O x hT (6) (a + 14) (0)
                                try rw [show (a + 14) + (0) + 1 + (6) = a + 21 by lib_nat] at h
                                try rw [show (a + 14) + (0) + 1 = a + 15 by lib_nat] at h
                                try rw [show (a + 14) + (6) = a + 20 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 21)))))) := by
                                have h := A2.mk K O x hT (4) (a + 16) (0)
                                try rw [show (a + 16) + (0) + 1 + (4) = a + 21 by lib_nat] at h
                                try rw [show (a + 16) + (0) + 1 = a + 17 by lib_nat] at h
                                try rw [show (a + 16) + (4) = a + 20 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 21)))))) := by
                                have h := A2.mk K O x hT (2) (a + 18) (0)
                                try rw [show (a + 18) + (0) + 1 + (2) = a + 21 by lib_nat] at h
                                try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                try rw [show (a + 18) + (2) = a + 20 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 23))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 13)) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 21))) (Zs K x (a + 21))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 13)) (Zs K x (a + 21)))))) := by
                                  have h := A2.mk K O x hT (10) (a + 10) (1)
                                  try rw [show (a + 10) + (1) + 1 + (10) = a + 22 by lib_nat] at h
                                  try rw [show (a + 10) + (1) + 1 = a + 12 by lib_nat] at h
                                  try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 15)) (Zs K x (a + 21)))))) := by
                                  have h := A2.mk K O x hT (8) (a + 12) (1)
                                  try rw [show (a + 12) + (1) + 1 + (8) = a + 22 by lib_nat] at h
                                  try rw [show (a + 12) + (1) + 1 = a + 14 by lib_nat] at h
                                  try rw [show (a + 12) + (8) = a + 20 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 17)) (Zs K x (a + 21)))))) := by
                                  have h := A2.mk K O x hT (6) (a + 14) (1)
                                  try rw [show (a + 14) + (1) + 1 + (6) = a + 22 by lib_nat] at h
                                  try rw [show (a + 14) + (1) + 1 = a + 16 by lib_nat] at h
                                  try rw [show (a + 14) + (6) = a + 20 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 19)) (Zs K x (a + 21)))))) := by
                                  have h := A2.mk K O x hT (4) (a + 16) (1)
                                  try rw [show (a + 16) + (1) + 1 + (4) = a + 22 by lib_nat] at h
                                  try rw [show (a + 16) + (1) + 1 = a + 18 by lib_nat] at h
                                  try rw [show (a + 16) + (4) = a + 20 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 21)))))) := by
                                  have h := A2.mk K O x hT (2) (a + 18) (1)
                                  try rw [show (a + 18) + (1) + 1 + (2) = a + 22 by lib_nat] at h
                                  try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                  try rw [show (a + 18) + (2) = a + 20 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 24))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 14)) (Zs K x (a + 16))) (Zs K x (a + 18))) (Zs K x (a + 20))) (Zs K x (a + 22))) (Zs K x (a + 21))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 14)) (Zs K x (a + 21)))))) := by
                                    have h := A2.mk K O x hT (10) (a + 10) (2)
                                    try rw [show (a + 10) + (2) + 1 + (10) = a + 23 by lib_nat] at h
                                    try rw [show (a + 10) + (2) + 1 = a + 13 by lib_nat] at h
                                    try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 21)))))) := by
                                    have h := A2.mk K O x hT (8) (a + 12) (2)
                                    try rw [show (a + 12) + (2) + 1 + (8) = a + 23 by lib_nat] at h
                                    try rw [show (a + 12) + (2) + 1 = a + 15 by lib_nat] at h
                                    try rw [show (a + 12) + (8) = a + 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 21)))))) := by
                                    have h := A2.mk K O x hT (6) (a + 14) (2)
                                    try rw [show (a + 14) + (2) + 1 + (6) = a + 23 by lib_nat] at h
                                    try rw [show (a + 14) + (2) + 1 = a + 17 by lib_nat] at h
                                    try rw [show (a + 14) + (6) = a + 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 21)))))) := by
                                    have h := A2.mk K O x hT (4) (a + 16) (2)
                                    try rw [show (a + 16) + (2) + 1 + (4) = a + 23 by lib_nat] at h
                                    try rw [show (a + 16) + (2) + 1 = a + 19 by lib_nat] at h
                                    try rw [show (a + 16) + (4) = a + 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 22)))))) := by
                                    have h := A2.mk K O x hT (3) (a + 18) (1)
                                    try rw [show (a + 18) + (1) + 1 + (3) = a + 23 by lib_nat] at h
                                    try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                    try rw [show (a + 18) + (3) = a + 21 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1) + 1 = a + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 25))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 15)) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 21))) (Zs K x (a + 23))) (Zs K x (a + 21))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 15)) (Zs K x (a + 21)))))) := by
                                      have h := A2.mk K O x hT (10) (a + 10) (3)
                                      try rw [show (a + 10) + (3) + 1 + (10) = a + 24 by lib_nat] at h
                                      try rw [show (a + 10) + (3) + 1 = a + 14 by lib_nat] at h
                                      try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 17)) (Zs K x (a + 21)))))) := by
                                      have h := A2.mk K O x hT (8) (a + 12) (3)
                                      try rw [show (a + 12) + (3) + 1 + (8) = a + 24 by lib_nat] at h
                                      try rw [show (a + 12) + (3) + 1 = a + 16 by lib_nat] at h
                                      try rw [show (a + 12) + (8) = a + 20 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 19)) (Zs K x (a + 21)))))) := by
                                      have h := A2.mk K O x hT (6) (a + 14) (3)
                                      try rw [show (a + 14) + (3) + 1 + (6) = a + 24 by lib_nat] at h
                                      try rw [show (a + 14) + (3) + 1 = a + 18 by lib_nat] at h
                                      try rw [show (a + 14) + (6) = a + 20 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 21)))))) := by
                                      have h := A2.mk K O x hT (4) (a + 16) (3)
                                      try rw [show (a + 16) + (3) + 1 + (4) = a + 24 by lib_nat] at h
                                      try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                      try rw [show (a + 16) + (4) = a + 20 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 23)))))) := by
                                      have h := A2.mk K O x hT (4) (a + 18) (1)
                                      try rw [show (a + 18) + (1) + 1 + (4) = a + 24 by lib_nat] at h
                                      try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                      try rw [show (a + 18) + (4) = a + 22 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1) + 1 = a + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 26))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 16)) (Zs K x (a + 18))) (Zs K x (a + 20))) (Zs K x (a + 22))) (Zs K x (a + 24))) (Zs K x (a + 21))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 16)) (Zs K x (a + 21)))))) := by
                                        have h := A2.mk K O x hT (10) (a + 10) (4)
                                        try rw [show (a + 10) + (4) + 1 + (10) = a + 25 by lib_nat] at h
                                        try rw [show (a + 10) + (4) + 1 = a + 15 by lib_nat] at h
                                        try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 21)))))) := by
                                        have h := A2.mk K O x hT (8) (a + 12) (4)
                                        try rw [show (a + 12) + (4) + 1 + (8) = a + 25 by lib_nat] at h
                                        try rw [show (a + 12) + (4) + 1 = a + 17 by lib_nat] at h
                                        try rw [show (a + 12) + (8) = a + 20 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 21)))))) := by
                                        have h := A2.mk K O x hT (6) (a + 14) (4)
                                        try rw [show (a + 14) + (4) + 1 + (6) = a + 25 by lib_nat] at h
                                        try rw [show (a + 14) + (4) + 1 = a + 19 by lib_nat] at h
                                        try rw [show (a + 14) + (6) = a + 20 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 22)))))) := by
                                        have h := A2.mk K O x hT (5) (a + 16) (3)
                                        try rw [show (a + 16) + (3) + 1 + (5) = a + 25 by lib_nat] at h
                                        try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                        try rw [show (a + 16) + (5) = a + 21 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 24)))))) := by
                                        have h := A2.mk K O x hT (5) (a + 18) (1)
                                        try rw [show (a + 18) + (1) + 1 + (5) = a + 25 by lib_nat] at h
                                        try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                        try rw [show (a + 18) + (5) = a + 23 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1) + 1 = a + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 27))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 17)) (Zs K x (a + 19))) (Zs K x (a + 21))) (Zs K x (a + 23))) (Zs K x (a + 25))) (Zs K x (a + 21))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 17)) (Zs K x (a + 21)))))) := by
                                          have h := A2.mk K O x hT (10) (a + 10) (5)
                                          try rw [show (a + 10) + (5) + 1 + (10) = a + 26 by lib_nat] at h
                                          try rw [show (a + 10) + (5) + 1 = a + 16 by lib_nat] at h
                                          try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 19)) (Zs K x (a + 21)))))) := by
                                          have h := A2.mk K O x hT (8) (a + 12) (5)
                                          try rw [show (a + 12) + (5) + 1 + (8) = a + 26 by lib_nat] at h
                                          try rw [show (a + 12) + (5) + 1 = a + 18 by lib_nat] at h
                                          try rw [show (a + 12) + (8) = a + 20 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 21)))))) := by
                                          have h := A2.mk K O x hT (6) (a + 14) (5)
                                          try rw [show (a + 14) + (5) + 1 + (6) = a + 26 by lib_nat] at h
                                          try rw [show (a + 14) + (5) + 1 = a + 20 by lib_nat] at h
                                          try rw [show (a + 14) + (6) = a + 20 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 23)))))) := by
                                          have h := A2.mk K O x hT (6) (a + 16) (3)
                                          try rw [show (a + 16) + (3) + 1 + (6) = a + 26 by lib_nat] at h
                                          try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                          try rw [show (a + 16) + (6) = a + 22 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 25)))))) := by
                                          have h := A2.mk K O x hT (6) (a + 18) (1)
                                          try rw [show (a + 18) + (1) + 1 + (6) = a + 26 by lib_nat] at h
                                          try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                          try rw [show (a + 18) + (6) = a + 24 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 28))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 18)) (Zs K x (a + 20))) (Zs K x (a + 22))) (Zs K x (a + 24))) (Zs K x (a + 26))) (Zs K x (a + 21))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 18)) (Zs K x (a + 21)))))) := by
                                            have h := A2.mk K O x hT (10) (a + 10) (6)
                                            try rw [show (a + 10) + (6) + 1 + (10) = a + 27 by lib_nat] at h
                                            try rw [show (a + 10) + (6) + 1 = a + 17 by lib_nat] at h
                                            try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 21)))))) := by
                                            have h := A2.mk K O x hT (8) (a + 12) (6)
                                            try rw [show (a + 12) + (6) + 1 + (8) = a + 27 by lib_nat] at h
                                            try rw [show (a + 12) + (6) + 1 = a + 19 by lib_nat] at h
                                            try rw [show (a + 12) + (8) = a + 20 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 22)))))) := by
                                            have h := A2.mk K O x hT (7) (a + 14) (5)
                                            try rw [show (a + 14) + (5) + 1 + (7) = a + 27 by lib_nat] at h
                                            try rw [show (a + 14) + (5) + 1 = a + 20 by lib_nat] at h
                                            try rw [show (a + 14) + (7) = a + 21 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 24)))))) := by
                                            have h := A2.mk K O x hT (7) (a + 16) (3)
                                            try rw [show (a + 16) + (3) + 1 + (7) = a + 27 by lib_nat] at h
                                            try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                            try rw [show (a + 16) + (7) = a + 23 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 26)))))) := by
                                            have h := A2.mk K O x hT (7) (a + 18) (1)
                                            try rw [show (a + 18) + (1) + 1 + (7) = a + 27 by lib_nat] at h
                                            try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                            try rw [show (a + 18) + (7) = a + 25 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 29))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 19)) (Zs K x (a + 21))) (Zs K x (a + 23))) (Zs K x (a + 25))) (Zs K x (a + 27))) (Zs K x (a + 21))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 19)) (Zs K x (a + 21)))))) := by
                                              have h := A2.mk K O x hT (10) (a + 10) (7)
                                              try rw [show (a + 10) + (7) + 1 + (10) = a + 28 by lib_nat] at h
                                              try rw [show (a + 10) + (7) + 1 = a + 18 by lib_nat] at h
                                              try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 21)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 12) (7)
                                              try rw [show (a + 12) + (7) + 1 + (8) = a + 28 by lib_nat] at h
                                              try rw [show (a + 12) + (7) + 1 = a + 20 by lib_nat] at h
                                              try rw [show (a + 12) + (8) = a + 20 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 23)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 14) (5)
                                              try rw [show (a + 14) + (5) + 1 + (8) = a + 28 by lib_nat] at h
                                              try rw [show (a + 14) + (5) + 1 = a + 20 by lib_nat] at h
                                              try rw [show (a + 14) + (8) = a + 22 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 25)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 16) (3)
                                              try rw [show (a + 16) + (3) + 1 + (8) = a + 28 by lib_nat] at h
                                              try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                              try rw [show (a + 16) + (8) = a + 24 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 27)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 18) (1)
                                              try rw [show (a + 18) + (1) + 1 + (8) = a + 28 by lib_nat] at h
                                              try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                              try rw [show (a + 18) + (8) = a + 26 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 30))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 20)) (Zs K x (a + 22))) (Zs K x (a + 24))) (Zs K x (a + 26))) (Zs K x (a + 28))) (Zs K x (a + 21))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 21)))))) := by
                                                have h := A2.mk K O x hT (10) (a + 10) (8)
                                                try rw [show (a + 10) + (8) + 1 + (10) = a + 29 by lib_nat] at h
                                                try rw [show (a + 10) + (8) + 1 = a + 19 by lib_nat] at h
                                                try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 22)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 12) (7)
                                                try rw [show (a + 12) + (7) + 1 + (9) = a + 29 by lib_nat] at h
                                                try rw [show (a + 12) + (7) + 1 = a + 20 by lib_nat] at h
                                                try rw [show (a + 12) + (9) = a + 21 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 24)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 14) (5)
                                                try rw [show (a + 14) + (5) + 1 + (9) = a + 29 by lib_nat] at h
                                                try rw [show (a + 14) + (5) + 1 = a + 20 by lib_nat] at h
                                                try rw [show (a + 14) + (9) = a + 23 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 26)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 16) (3)
                                                try rw [show (a + 16) + (3) + 1 + (9) = a + 29 by lib_nat] at h
                                                try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                                try rw [show (a + 16) + (9) = a + 25 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 28)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 18) (1)
                                                try rw [show (a + 18) + (1) + 1 + (9) = a + 29 by lib_nat] at h
                                                try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                                try rw [show (a + 18) + (9) = a + 27 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 31))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 21)) (Zs K x (a + 23))) (Zs K x (a + 25))) (Zs K x (a + 27))) (Zs K x (a + 29))) (Zs K x (a + 21))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 21)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 10) (9)
                                                  try rw [show (a + 10) + (9) + 1 + (10) = a + 30 by lib_nat] at h
                                                  try rw [show (a + 10) + (9) + 1 = a + 20 by lib_nat] at h
                                                  try rw [show (a + 10) + (10) = a + 20 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 23)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 12) (7)
                                                  try rw [show (a + 12) + (7) + 1 + (10) = a + 30 by lib_nat] at h
                                                  try rw [show (a + 12) + (7) + 1 = a + 20 by lib_nat] at h
                                                  try rw [show (a + 12) + (10) = a + 22 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 25)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 14) (5)
                                                  try rw [show (a + 14) + (5) + 1 + (10) = a + 30 by lib_nat] at h
                                                  try rw [show (a + 14) + (5) + 1 = a + 20 by lib_nat] at h
                                                  try rw [show (a + 14) + (10) = a + 24 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 27)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 16) (3)
                                                  try rw [show (a + 16) + (3) + 1 + (10) = a + 30 by lib_nat] at h
                                                  try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                                  try rw [show (a + 16) + (10) = a + 26 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 29)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 18) (1)
                                                  try rw [show (a + 18) + (1) + 1 + (10) = a + 30 by lib_nat] at h
                                                  try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                                  try rw [show (a + 18) + (10) = a + 28 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 32))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 22)) (Zs K x (a + 24))) (Zs K x (a + 26))) (Zs K x (a + 28))) (Zs K x (a + 30))) (Zs K x (a + 21))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 22)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 10) (9)
                                                    try rw [show (a + 10) + (9) + 1 + (11) = a + 31 by lib_nat] at h
                                                    try rw [show (a + 10) + (9) + 1 = a + 20 by lib_nat] at h
                                                    try rw [show (a + 10) + (11) = a + 21 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 24)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 12) (7)
                                                    try rw [show (a + 12) + (7) + 1 + (11) = a + 31 by lib_nat] at h
                                                    try rw [show (a + 12) + (7) + 1 = a + 20 by lib_nat] at h
                                                    try rw [show (a + 12) + (11) = a + 23 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 26)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 14) (5)
                                                    try rw [show (a + 14) + (5) + 1 + (11) = a + 31 by lib_nat] at h
                                                    try rw [show (a + 14) + (5) + 1 = a + 20 by lib_nat] at h
                                                    try rw [show (a + 14) + (11) = a + 25 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 28)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 16) (3)
                                                    try rw [show (a + 16) + (3) + 1 + (11) = a + 31 by lib_nat] at h
                                                    try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                                    try rw [show (a + 16) + (11) = a + 27 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 30)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 18) (1)
                                                    try rw [show (a + 18) + (1) + 1 + (11) = a + 31 by lib_nat] at h
                                                    try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                                    try rw [show (a + 18) + (11) = a + 29 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 33))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 23)) (Zs K x (a + 25))) (Zs K x (a + 27))) (Zs K x (a + 29))) (Zs K x (a + 31))) (Zs K x (a + 21))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 33))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 23)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 10) (9)
                                                      try rw [show (a + 10) + (9) + 1 + (12) = a + 32 by lib_nat] at h
                                                      try rw [show (a + 10) + (9) + 1 = a + 20 by lib_nat] at h
                                                      try rw [show (a + 10) + (12) = a + 22 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 33))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 25)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 12) (7)
                                                      try rw [show (a + 12) + (7) + 1 + (12) = a + 32 by lib_nat] at h
                                                      try rw [show (a + 12) + (7) + 1 = a + 20 by lib_nat] at h
                                                      try rw [show (a + 12) + (12) = a + 24 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 33))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 27)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 14) (5)
                                                      try rw [show (a + 14) + (5) + 1 + (12) = a + 32 by lib_nat] at h
                                                      try rw [show (a + 14) + (5) + 1 = a + 20 by lib_nat] at h
                                                      try rw [show (a + 14) + (12) = a + 26 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 33))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 29)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 16) (3)
                                                      try rw [show (a + 16) + (3) + 1 + (12) = a + 32 by lib_nat] at h
                                                      try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                                      try rw [show (a + 16) + (12) = a + 28 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 33))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 31)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 18) (1)
                                                      try rw [show (a + 18) + (1) + 1 + (12) = a + 32 by lib_nat] at h
                                                      try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                                      try rw [show (a + 18) + (12) = a + 30 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 34))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 24)) (Zs K x (a + 26))) (Zs K x (a + 28))) (Zs K x (a + 30))) (Zs K x (a + 32))) (Zs K x (a + 21))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 34))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 24)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 10) (9)
                                                        try rw [show (a + 10) + (9) + 1 + (13) = a + 33 by lib_nat] at h
                                                        try rw [show (a + 10) + (9) + 1 = a + 20 by lib_nat] at h
                                                        try rw [show (a + 10) + (13) = a + 23 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 34))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 26)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 12) (7)
                                                        try rw [show (a + 12) + (7) + 1 + (13) = a + 33 by lib_nat] at h
                                                        try rw [show (a + 12) + (7) + 1 = a + 20 by lib_nat] at h
                                                        try rw [show (a + 12) + (13) = a + 25 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 34))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 28)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 14) (5)
                                                        try rw [show (a + 14) + (5) + 1 + (13) = a + 33 by lib_nat] at h
                                                        try rw [show (a + 14) + (5) + 1 = a + 20 by lib_nat] at h
                                                        try rw [show (a + 14) + (13) = a + 27 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 34))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 30)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 16) (3)
                                                        try rw [show (a + 16) + (3) + 1 + (13) = a + 33 by lib_nat] at h
                                                        try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                                        try rw [show (a + 16) + (13) = a + 29 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 34))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 32)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 18) (1)
                                                        try rw [show (a + 18) + (1) + 1 + (13) = a + 33 by lib_nat] at h
                                                        try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                                        try rw [show (a + 18) + (13) = a + 31 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + 35))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 25)) (Zs K x (a + 27))) (Zs K x (a + 29))) (Zs K x (a + 31))) (Zs K x (a + 33))) (Zs K x (a + 21))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + 35))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 25)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 10) (9)
                                                          try rw [show (a + 10) + (9) + 1 + (14) = a + 34 by lib_nat] at h
                                                          try rw [show (a + 10) + (9) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 10) + (14) = a + 24 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + 35))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 27)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 12) (7)
                                                          try rw [show (a + 12) + (7) + 1 + (14) = a + 34 by lib_nat] at h
                                                          try rw [show (a + 12) + (7) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 12) + (14) = a + 26 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + 35))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 29)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 14) (5)
                                                          try rw [show (a + 14) + (5) + 1 + (14) = a + 34 by lib_nat] at h
                                                          try rw [show (a + 14) + (5) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 14) + (14) = a + 28 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + 35))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 31)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 16) (3)
                                                          try rw [show (a + 16) + (3) + 1 + (14) = a + 34 by lib_nat] at h
                                                          try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 16) + (14) = a + 30 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 35))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 33)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 18) (1)
                                                          try rw [show (a + 18) + (1) + 1 + (14) = a + 34 by lib_nat] at h
                                                          try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 18) + (14) = a + 32 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
                                                      | succ w =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + w + 28 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + 11)) (Zs K x (a + 13))) (Zs K x (a + 15))) (Zs K x (a + 17))) (Zs K x (a + 19))) (Zs K x (a + w + 36))) (K.neg (K.mul (K.add (K.add (K.add (K.add (Zs K x (a + w + 26)) (Zs K x (a + w + 28))) (Zs K x (a + w + 30))) (Zs K x (a + w + 32))) (Zs K x (a + w + 34))) (Zs K x (a + 21))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 11)) (Zs K x (a + w + 36))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + w + 26)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 10) (9)
                                                          try rw [show (a + 10) + (9) + 1 + (w + 15) = a + w + 35 by lib_nat] at h
                                                          try rw [show (a + 10) + (9) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 10) + (w + 15) = a + w + 25 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 13)) (Zs K x (a + w + 36))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + w + 28)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 12) (7)
                                                          try rw [show (a + 12) + (7) + 1 + (w + 15) = a + w + 35 by lib_nat] at h
                                                          try rw [show (a + 12) + (7) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 12) + (w + 15) = a + w + 27 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t2 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 15)) (Zs K x (a + w + 36))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + w + 30)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 14) (5)
                                                          try rw [show (a + 14) + (5) + 1 + (w + 15) = a + w + 35 by lib_nat] at h
                                                          try rw [show (a + 14) + (5) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 14) + (w + 15) = a + w + 29 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t3 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 17)) (Zs K x (a + w + 36))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + w + 32)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 16) (3)
                                                          try rw [show (a + 16) + (3) + 1 + (w + 15) = a + w + 35 by lib_nat] at h
                                                          try rw [show (a + 16) + (3) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 16) + (w + 15) = a + w + 31 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        have t4 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + w + 36))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + w + 34)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 18) (1)
                                                          try rw [show (a + 18) + (1) + 1 + (w + 15) = a + w + 35 by lib_nat] at h
                                                          try rw [show (a + 18) + (1) + 1 = a + 20 by lib_nat] at h
                                                          try rw [show (a + 18) + (w + 15) = a + w + 33 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)

end signs

end GenA7
