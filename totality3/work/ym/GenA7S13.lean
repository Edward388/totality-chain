/-
  ym/GenA7S13 — T45, G54: part of the generated proof of (A) (GenA7 split by cert/A/gen/split_gen.py).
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
theorem sg13 (i w : Nat) : O.le K.zero (K.neg (Lagrange.minor K (fun i => x (i + 5)) (fun i => x (i + 6)) i (i + w + 1))) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (8))) (K.neg (K.mul (Zs K x (7)) (Zs K x (7))))))
      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (8))) (K.neg (K.mul (Zs K x (7)) (Zs K x (7)))))) := by
        have h := A2.mk K O x hT (1) (5) (0)
        try rw [show (5) + (0) + 1 + (1) = 7 by lib_nat] at h
        try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
        try rw [show (5) + (1) = 6 by lib_nat] at h
        exact A2.nn_of_nonpos_neg K O _ h
      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (9))) (K.neg (K.mul (Zs K x (8)) (Zs K x (7))))))
        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (9))) (K.neg (K.mul (Zs K x (7)) (Zs K x (8)))))) := by
          have h := A2.mk K O x hT (2) (5) (0)
          try rw [show (5) + (0) + 1 + (2) = 8 by lib_nat] at h
          try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
          try rw [show (5) + (2) = 7 by lib_nat] at h
          exact A2.nn_of_nonpos_neg K O _ h
        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (10))) (K.neg (K.mul (Zs K x (9)) (Zs K x (7))))))
          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (10))) (K.neg (K.mul (Zs K x (7)) (Zs K x (9)))))) := by
            have h := A2.mk K O x hT (3) (5) (0)
            try rw [show (5) + (0) + 1 + (3) = 9 by lib_nat] at h
            try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
            try rw [show (5) + (3) = 8 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (11))) (K.neg (K.mul (Zs K x (10)) (Zs K x (7))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (11))) (K.neg (K.mul (Zs K x (7)) (Zs K x (10)))))) := by
              have h := A2.mk K O x hT (4) (5) (0)
              try rw [show (5) + (0) + 1 + (4) = 10 by lib_nat] at h
              try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
              try rw [show (5) + (4) = 9 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (7))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (12))) (K.neg (K.mul (Zs K x (7)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (5) (5) (0)
                try rw [show (5) + (0) + 1 + (5) = 11 by lib_nat] at h
                try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                try rw [show (5) + (5) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (7))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (13))) (K.neg (K.mul (Zs K x (7)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (6) (5) (0)
                  try rw [show (5) + (0) + 1 + (6) = 12 by lib_nat] at h
                  try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                  try rw [show (5) + (6) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (7))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (14))) (K.neg (K.mul (Zs K x (7)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (7) (5) (0)
                    try rw [show (5) + (0) + 1 + (7) = 13 by lib_nat] at h
                    try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                    try rw [show (5) + (7) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (7)))))) := by
                      have h := A2.mk K O x hT (1) (5) (7)
                      try rw [show (5) + (7) + 1 + (1) = 14 by lib_nat] at h
                      try rw [show (5) + (7) + 1 = 13 by lib_nat] at h
                      try rw [show (5) + (1) = 6 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (7))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (7)))))) := by
                        have h := A2.mk K O x hT (1) (5) (8)
                        try rw [show (5) + (8) + 1 + (1) = 15 by lib_nat] at h
                        try rw [show (5) + (8) + 1 = 14 by lib_nat] at h
                        try rw [show (5) + (1) = 6 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (7))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (7)))))) := by
                          have h := A2.mk K O x hT (1) (5) (9)
                          try rw [show (5) + (9) + 1 + (1) = 16 by lib_nat] at h
                          try rw [show (5) + (9) + 1 = 15 by lib_nat] at h
                          try rw [show (5) + (1) = 6 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (7))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (7)))))) := by
                            have h := A2.mk K O x hT (1) (5) (10)
                            try rw [show (5) + (10) + 1 + (1) = 17 by lib_nat] at h
                            try rw [show (5) + (10) + 1 = 16 by lib_nat] at h
                            try rw [show (5) + (1) = 6 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (7))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (7)))))) := by
                              have h := A2.mk K O x hT (1) (5) (11)
                              try rw [show (5) + (11) + 1 + (1) = 18 by lib_nat] at h
                              try rw [show (5) + (11) + 1 = 17 by lib_nat] at h
                              try rw [show (5) + (1) = 6 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (7))))))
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
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (7))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (7)))))) := by
                                  have h := A2.mk K O x hT (1) (5) (13)
                                  try rw [show (5) + (13) + 1 + (1) = 20 by lib_nat] at h
                                  try rw [show (5) + (13) + 1 = 19 by lib_nat] at h
                                  try rw [show (5) + (1) = 6 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                rw [show 0 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 22))) (K.neg (K.mul (Zs K x (w + 21)) (Zs K x (7))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (6)) (Zs K x (w + 22))) (K.neg (K.mul (Zs K x (7)) (Zs K x (w + 21)))))) := by
                                  have h := A2.mk K O x hT (w + 15) (5) (0)
                                  try rw [show (5) + (0) + 1 + (w + 15) = w + 21 by lib_nat] at h
                                  try rw [show (5) + (0) + 1 = 6 by lib_nat] at h
                                  try rw [show (5) + (w + 15) = w + 20 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (9))) (K.neg (K.mul (Zs K x (8)) (Zs K x (8))))))
        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (9))) (K.neg (K.mul (Zs K x (8)) (Zs K x (8)))))) := by
          have h := A2.mk K O x hT (1) (6) (0)
          try rw [show (6) + (0) + 1 + (1) = 8 by lib_nat] at h
          try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
          try rw [show (6) + (1) = 7 by lib_nat] at h
          exact A2.nn_of_nonpos_neg K O _ h
        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (10))) (K.neg (K.mul (Zs K x (9)) (Zs K x (8))))))
          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (10))) (K.neg (K.mul (Zs K x (8)) (Zs K x (9)))))) := by
            have h := A2.mk K O x hT (2) (6) (0)
            try rw [show (6) + (0) + 1 + (2) = 9 by lib_nat] at h
            try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
            try rw [show (6) + (2) = 8 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (11))) (K.neg (K.mul (Zs K x (10)) (Zs K x (8))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (11))) (K.neg (K.mul (Zs K x (8)) (Zs K x (10)))))) := by
              have h := A2.mk K O x hT (3) (6) (0)
              try rw [show (6) + (0) + 1 + (3) = 10 by lib_nat] at h
              try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
              try rw [show (6) + (3) = 9 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (8))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (12))) (K.neg (K.mul (Zs K x (8)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (4) (6) (0)
                try rw [show (6) + (0) + 1 + (4) = 11 by lib_nat] at h
                try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                try rw [show (6) + (4) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (8))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (13))) (K.neg (K.mul (Zs K x (8)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (5) (6) (0)
                  try rw [show (6) + (0) + 1 + (5) = 12 by lib_nat] at h
                  try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                  try rw [show (6) + (5) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (8))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (14))) (K.neg (K.mul (Zs K x (8)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (6) (6) (0)
                    try rw [show (6) + (0) + 1 + (6) = 13 by lib_nat] at h
                    try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                    try rw [show (6) + (6) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (8))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (15))) (K.neg (K.mul (Zs K x (8)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (7) (6) (0)
                      try rw [show (6) + (0) + 1 + (7) = 14 by lib_nat] at h
                      try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                      try rw [show (6) + (7) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (8)))))) := by
                        have h := A2.mk K O x hT (1) (6) (7)
                        try rw [show (6) + (7) + 1 + (1) = 15 by lib_nat] at h
                        try rw [show (6) + (7) + 1 = 14 by lib_nat] at h
                        try rw [show (6) + (1) = 7 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (8)))))) := by
                          have h := A2.mk K O x hT (1) (6) (8)
                          try rw [show (6) + (8) + 1 + (1) = 16 by lib_nat] at h
                          try rw [show (6) + (8) + 1 = 15 by lib_nat] at h
                          try rw [show (6) + (1) = 7 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (8)))))) := by
                            have h := A2.mk K O x hT (1) (6) (9)
                            try rw [show (6) + (9) + 1 + (1) = 17 by lib_nat] at h
                            try rw [show (6) + (9) + 1 = 16 by lib_nat] at h
                            try rw [show (6) + (1) = 7 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (8))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (8)))))) := by
                              have h := A2.mk K O x hT (1) (6) (10)
                              try rw [show (6) + (10) + 1 + (1) = 18 by lib_nat] at h
                              try rw [show (6) + (10) + 1 = 17 by lib_nat] at h
                              try rw [show (6) + (1) = 7 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (8))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (8)))))) := by
                                have h := A2.mk K O x hT (1) (6) (11)
                                try rw [show (6) + (11) + 1 + (1) = 19 by lib_nat] at h
                                try rw [show (6) + (11) + 1 = 18 by lib_nat] at h
                                try rw [show (6) + (1) = 7 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (8))))))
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
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (8))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (8)))))) := by
                                    have h := A2.mk K O x hT (1) (6) (13)
                                    try rw [show (6) + (13) + 1 + (1) = 21 by lib_nat] at h
                                    try rw [show (6) + (13) + 1 = 20 by lib_nat] at h
                                    try rw [show (6) + (1) = 7 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  rw [show 0 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 23))) (K.neg (K.mul (Zs K x (w + 22)) (Zs K x (8))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (7)) (Zs K x (w + 23))) (K.neg (K.mul (Zs K x (8)) (Zs K x (w + 22)))))) := by
                                    have h := A2.mk K O x hT (w + 15) (6) (0)
                                    try rw [show (6) + (0) + 1 + (w + 15) = w + 22 by lib_nat] at h
                                    try rw [show (6) + (0) + 1 = 7 by lib_nat] at h
                                    try rw [show (6) + (w + 15) = w + 21 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (10))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9))))))
          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (10))) (K.neg (K.mul (Zs K x (9)) (Zs K x (9)))))) := by
            have h := A2.mk K O x hT (1) (7) (0)
            try rw [show (7) + (0) + 1 + (1) = 9 by lib_nat] at h
            try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
            try rw [show (7) + (1) = 8 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (11))) (K.neg (K.mul (Zs K x (10)) (Zs K x (9))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (11))) (K.neg (K.mul (Zs K x (9)) (Zs K x (10)))))) := by
              have h := A2.mk K O x hT (2) (7) (0)
              try rw [show (7) + (0) + 1 + (2) = 10 by lib_nat] at h
              try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
              try rw [show (7) + (2) = 9 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (9))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (12))) (K.neg (K.mul (Zs K x (9)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (3) (7) (0)
                try rw [show (7) + (0) + 1 + (3) = 11 by lib_nat] at h
                try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                try rw [show (7) + (3) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (9))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (13))) (K.neg (K.mul (Zs K x (9)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (4) (7) (0)
                  try rw [show (7) + (0) + 1 + (4) = 12 by lib_nat] at h
                  try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                  try rw [show (7) + (4) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (9))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (14))) (K.neg (K.mul (Zs K x (9)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (5) (7) (0)
                    try rw [show (7) + (0) + 1 + (5) = 13 by lib_nat] at h
                    try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                    try rw [show (7) + (5) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (9))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (15))) (K.neg (K.mul (Zs K x (9)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (6) (7) (0)
                      try rw [show (7) + (0) + 1 + (6) = 14 by lib_nat] at h
                      try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                      try rw [show (7) + (6) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (9))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (16))) (K.neg (K.mul (Zs K x (9)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (7) (7) (0)
                        try rw [show (7) + (0) + 1 + (7) = 15 by lib_nat] at h
                        try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                        try rw [show (7) + (7) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (9)))))) := by
                          have h := A2.mk K O x hT (1) (7) (7)
                          try rw [show (7) + (7) + 1 + (1) = 16 by lib_nat] at h
                          try rw [show (7) + (7) + 1 = 15 by lib_nat] at h
                          try rw [show (7) + (1) = 8 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (9)))))) := by
                            have h := A2.mk K O x hT (1) (7) (8)
                            try rw [show (7) + (8) + 1 + (1) = 17 by lib_nat] at h
                            try rw [show (7) + (8) + 1 = 16 by lib_nat] at h
                            try rw [show (7) + (1) = 8 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (9))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (9)))))) := by
                              have h := A2.mk K O x hT (1) (7) (9)
                              try rw [show (7) + (9) + 1 + (1) = 18 by lib_nat] at h
                              try rw [show (7) + (9) + 1 = 17 by lib_nat] at h
                              try rw [show (7) + (1) = 8 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (9))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (9)))))) := by
                                have h := A2.mk K O x hT (1) (7) (10)
                                try rw [show (7) + (10) + 1 + (1) = 19 by lib_nat] at h
                                try rw [show (7) + (10) + 1 = 18 by lib_nat] at h
                                try rw [show (7) + (1) = 8 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (9))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (9)))))) := by
                                  have h := A2.mk K O x hT (1) (7) (11)
                                  try rw [show (7) + (11) + 1 + (1) = 20 by lib_nat] at h
                                  try rw [show (7) + (11) + 1 = 19 by lib_nat] at h
                                  try rw [show (7) + (1) = 8 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (9))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (9)))))) := by
                                    have h := A2.mk K O x hT (1) (7) (12)
                                    try rw [show (7) + (12) + 1 + (1) = 21 by lib_nat] at h
                                    try rw [show (7) + (12) + 1 = 20 by lib_nat] at h
                                    try rw [show (7) + (1) = 8 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (9))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (9)))))) := by
                                      have h := A2.mk K O x hT (1) (7) (13)
                                      try rw [show (7) + (13) + 1 + (1) = 22 by lib_nat] at h
                                      try rw [show (7) + (13) + 1 = 21 by lib_nat] at h
                                      try rw [show (7) + (1) = 8 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    rw [show 0 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (w + 24))) (K.neg (K.mul (Zs K x (w + 23)) (Zs K x (9))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (8)) (Zs K x (w + 24))) (K.neg (K.mul (Zs K x (9)) (Zs K x (w + 23)))))) := by
                                      have h := A2.mk K O x hT (w + 15) (7) (0)
                                      try rw [show (7) + (0) + 1 + (w + 15) = w + 23 by lib_nat] at h
                                      try rw [show (7) + (0) + 1 = 8 by lib_nat] at h
                                      try rw [show (7) + (w + 15) = w + 22 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (11))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (11))) (K.neg (K.mul (Zs K x (10)) (Zs K x (10)))))) := by
              have h := A2.mk K O x hT (1) (8) (0)
              try rw [show (8) + (0) + 1 + (1) = 10 by lib_nat] at h
              try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
              try rw [show (8) + (1) = 9 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (10))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (12))) (K.neg (K.mul (Zs K x (10)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (2) (8) (0)
                try rw [show (8) + (0) + 1 + (2) = 11 by lib_nat] at h
                try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                try rw [show (8) + (2) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (10))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (13))) (K.neg (K.mul (Zs K x (10)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (3) (8) (0)
                  try rw [show (8) + (0) + 1 + (3) = 12 by lib_nat] at h
                  try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                  try rw [show (8) + (3) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (10))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (14))) (K.neg (K.mul (Zs K x (10)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (4) (8) (0)
                    try rw [show (8) + (0) + 1 + (4) = 13 by lib_nat] at h
                    try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                    try rw [show (8) + (4) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (10))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (15))) (K.neg (K.mul (Zs K x (10)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (5) (8) (0)
                      try rw [show (8) + (0) + 1 + (5) = 14 by lib_nat] at h
                      try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                      try rw [show (8) + (5) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (10))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (16))) (K.neg (K.mul (Zs K x (10)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (6) (8) (0)
                        try rw [show (8) + (0) + 1 + (6) = 15 by lib_nat] at h
                        try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                        try rw [show (8) + (6) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (10))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (17))) (K.neg (K.mul (Zs K x (10)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (7) (8) (0)
                          try rw [show (8) + (0) + 1 + (7) = 16 by lib_nat] at h
                          try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                          try rw [show (8) + (7) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (10)))))) := by
                            have h := A2.mk K O x hT (1) (8) (7)
                            try rw [show (8) + (7) + 1 + (1) = 17 by lib_nat] at h
                            try rw [show (8) + (7) + 1 = 16 by lib_nat] at h
                            try rw [show (8) + (1) = 9 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (10)))))) := by
                              have h := A2.mk K O x hT (1) (8) (8)
                              try rw [show (8) + (8) + 1 + (1) = 18 by lib_nat] at h
                              try rw [show (8) + (8) + 1 = 17 by lib_nat] at h
                              try rw [show (8) + (1) = 9 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (10)))))) := by
                                have h := A2.mk K O x hT (1) (8) (9)
                                try rw [show (8) + (9) + 1 + (1) = 19 by lib_nat] at h
                                try rw [show (8) + (9) + 1 = 18 by lib_nat] at h
                                try rw [show (8) + (1) = 9 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (10))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (10)))))) := by
                                  have h := A2.mk K O x hT (1) (8) (10)
                                  try rw [show (8) + (10) + 1 + (1) = 20 by lib_nat] at h
                                  try rw [show (8) + (10) + 1 = 19 by lib_nat] at h
                                  try rw [show (8) + (1) = 9 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (10))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (10)))))) := by
                                    have h := A2.mk K O x hT (1) (8) (11)
                                    try rw [show (8) + (11) + 1 + (1) = 21 by lib_nat] at h
                                    try rw [show (8) + (11) + 1 = 20 by lib_nat] at h
                                    try rw [show (8) + (1) = 9 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (10))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (10)))))) := by
                                      have h := A2.mk K O x hT (1) (8) (12)
                                      try rw [show (8) + (12) + 1 + (1) = 22 by lib_nat] at h
                                      try rw [show (8) + (12) + 1 = 21 by lib_nat] at h
                                      try rw [show (8) + (1) = 9 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (10))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (10)))))) := by
                                        have h := A2.mk K O x hT (1) (8) (13)
                                        try rw [show (8) + (13) + 1 + (1) = 23 by lib_nat] at h
                                        try rw [show (8) + (13) + 1 = 22 by lib_nat] at h
                                        try rw [show (8) + (1) = 9 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (w + 25))) (K.neg (K.mul (Zs K x (w + 24)) (Zs K x (10))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (9)) (Zs K x (w + 25))) (K.neg (K.mul (Zs K x (10)) (Zs K x (w + 24)))))) := by
                                        have h := A2.mk K O x hT (w + 15) (8) (0)
                                        try rw [show (8) + (0) + 1 + (w + 15) = w + 24 by lib_nat] at h
                                        try rw [show (8) + (0) + 1 = 9 by lib_nat] at h
                                        try rw [show (8) + (w + 15) = w + 23 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ i =>
          cases i with
          | zero =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (12))) (K.neg (K.mul (Zs K x (11)) (Zs K x (11)))))) := by
                have h := A2.mk K O x hT (1) (9) (0)
                try rw [show (9) + (0) + 1 + (1) = 11 by lib_nat] at h
                try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                try rw [show (9) + (1) = 10 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (11))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (13))) (K.neg (K.mul (Zs K x (11)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (2) (9) (0)
                  try rw [show (9) + (0) + 1 + (2) = 12 by lib_nat] at h
                  try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                  try rw [show (9) + (2) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (11))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (14))) (K.neg (K.mul (Zs K x (11)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (3) (9) (0)
                    try rw [show (9) + (0) + 1 + (3) = 13 by lib_nat] at h
                    try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                    try rw [show (9) + (3) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (11))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (15))) (K.neg (K.mul (Zs K x (11)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (4) (9) (0)
                      try rw [show (9) + (0) + 1 + (4) = 14 by lib_nat] at h
                      try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                      try rw [show (9) + (4) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (11))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (16))) (K.neg (K.mul (Zs K x (11)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (5) (9) (0)
                        try rw [show (9) + (0) + 1 + (5) = 15 by lib_nat] at h
                        try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                        try rw [show (9) + (5) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (11))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (17))) (K.neg (K.mul (Zs K x (11)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (6) (9) (0)
                          try rw [show (9) + (0) + 1 + (6) = 16 by lib_nat] at h
                          try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                          try rw [show (9) + (6) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (11))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (18))) (K.neg (K.mul (Zs K x (11)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (7) (9) (0)
                            try rw [show (9) + (0) + 1 + (7) = 17 by lib_nat] at h
                            try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                            try rw [show (9) + (7) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (11)))))) := by
                              have h := A2.mk K O x hT (1) (9) (7)
                              try rw [show (9) + (7) + 1 + (1) = 18 by lib_nat] at h
                              try rw [show (9) + (7) + 1 = 17 by lib_nat] at h
                              try rw [show (9) + (1) = 10 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (11)))))) := by
                                have h := A2.mk K O x hT (1) (9) (8)
                                try rw [show (9) + (8) + 1 + (1) = 19 by lib_nat] at h
                                try rw [show (9) + (8) + 1 = 18 by lib_nat] at h
                                try rw [show (9) + (1) = 10 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (11))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (11)))))) := by
                                  have h := A2.mk K O x hT (1) (9) (9)
                                  try rw [show (9) + (9) + 1 + (1) = 20 by lib_nat] at h
                                  try rw [show (9) + (9) + 1 = 19 by lib_nat] at h
                                  try rw [show (9) + (1) = 10 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (11))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (11)))))) := by
                                    have h := A2.mk K O x hT (1) (9) (10)
                                    try rw [show (9) + (10) + 1 + (1) = 21 by lib_nat] at h
                                    try rw [show (9) + (10) + 1 = 20 by lib_nat] at h
                                    try rw [show (9) + (1) = 10 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (11))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (11)))))) := by
                                      have h := A2.mk K O x hT (1) (9) (11)
                                      try rw [show (9) + (11) + 1 + (1) = 22 by lib_nat] at h
                                      try rw [show (9) + (11) + 1 = 21 by lib_nat] at h
                                      try rw [show (9) + (1) = 10 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (11))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (11)))))) := by
                                        have h := A2.mk K O x hT (1) (9) (12)
                                        try rw [show (9) + (12) + 1 + (1) = 23 by lib_nat] at h
                                        try rw [show (9) + (12) + 1 = 22 by lib_nat] at h
                                        try rw [show (9) + (1) = 10 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (11))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (11)))))) := by
                                          have h := A2.mk K O x hT (1) (9) (13)
                                          try rw [show (9) + (13) + 1 + (1) = 24 by lib_nat] at h
                                          try rw [show (9) + (13) + 1 = 23 by lib_nat] at h
                                          try rw [show (9) + (1) = 10 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        rw [show 0 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (w + 25)) (Zs K x (11))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (10)) (Zs K x (w + 26))) (K.neg (K.mul (Zs K x (11)) (Zs K x (w + 25)))))) := by
                                          have h := A2.mk K O x hT (w + 15) (9) (0)
                                          try rw [show (9) + (0) + 1 + (w + 15) = w + 25 by lib_nat] at h
                                          try rw [show (9) + (0) + 1 = 10 by lib_nat] at h
                                          try rw [show (9) + (w + 15) = w + 24 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ i =>
            cases i with
            | zero =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (13))) (K.neg (K.mul (Zs K x (12)) (Zs K x (12)))))) := by
                  have h := A2.mk K O x hT (1) (10) (0)
                  try rw [show (10) + (0) + 1 + (1) = 12 by lib_nat] at h
                  try rw [show (10) + (0) + 1 = 11 by lib_nat] at h
                  try rw [show (10) + (1) = 11 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (12))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (14))) (K.neg (K.mul (Zs K x (12)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (2) (10) (0)
                    try rw [show (10) + (0) + 1 + (2) = 13 by lib_nat] at h
                    try rw [show (10) + (0) + 1 = 11 by lib_nat] at h
                    try rw [show (10) + (2) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (12))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (15))) (K.neg (K.mul (Zs K x (12)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (3) (10) (0)
                      try rw [show (10) + (0) + 1 + (3) = 14 by lib_nat] at h
                      try rw [show (10) + (0) + 1 = 11 by lib_nat] at h
                      try rw [show (10) + (3) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (12))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (16))) (K.neg (K.mul (Zs K x (12)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (4) (10) (0)
                        try rw [show (10) + (0) + 1 + (4) = 15 by lib_nat] at h
                        try rw [show (10) + (0) + 1 = 11 by lib_nat] at h
                        try rw [show (10) + (4) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (12))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (17))) (K.neg (K.mul (Zs K x (12)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (5) (10) (0)
                          try rw [show (10) + (0) + 1 + (5) = 16 by lib_nat] at h
                          try rw [show (10) + (0) + 1 = 11 by lib_nat] at h
                          try rw [show (10) + (5) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (12))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (18))) (K.neg (K.mul (Zs K x (12)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (6) (10) (0)
                            try rw [show (10) + (0) + 1 + (6) = 17 by lib_nat] at h
                            try rw [show (10) + (0) + 1 = 11 by lib_nat] at h
                            try rw [show (10) + (6) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (12))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (19))) (K.neg (K.mul (Zs K x (12)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (7) (10) (0)
                              try rw [show (10) + (0) + 1 + (7) = 18 by lib_nat] at h
                              try rw [show (10) + (0) + 1 = 11 by lib_nat] at h
                              try rw [show (10) + (7) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (12)))))) := by
                                have h := A2.mk K O x hT (1) (10) (7)
                                try rw [show (10) + (7) + 1 + (1) = 19 by lib_nat] at h
                                try rw [show (10) + (7) + 1 = 18 by lib_nat] at h
                                try rw [show (10) + (1) = 11 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (12))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (12)))))) := by
                                  have h := A2.mk K O x hT (1) (10) (8)
                                  try rw [show (10) + (8) + 1 + (1) = 20 by lib_nat] at h
                                  try rw [show (10) + (8) + 1 = 19 by lib_nat] at h
                                  try rw [show (10) + (1) = 11 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (12))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (12)))))) := by
                                    have h := A2.mk K O x hT (1) (10) (9)
                                    try rw [show (10) + (9) + 1 + (1) = 21 by lib_nat] at h
                                    try rw [show (10) + (9) + 1 = 20 by lib_nat] at h
                                    try rw [show (10) + (1) = 11 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (12))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (12)))))) := by
                                      have h := A2.mk K O x hT (1) (10) (10)
                                      try rw [show (10) + (10) + 1 + (1) = 22 by lib_nat] at h
                                      try rw [show (10) + (10) + 1 = 21 by lib_nat] at h
                                      try rw [show (10) + (1) = 11 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (12))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (12)))))) := by
                                        have h := A2.mk K O x hT (1) (10) (11)
                                        try rw [show (10) + (11) + 1 + (1) = 23 by lib_nat] at h
                                        try rw [show (10) + (11) + 1 = 22 by lib_nat] at h
                                        try rw [show (10) + (1) = 11 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (12))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (12)))))) := by
                                          have h := A2.mk K O x hT (1) (10) (12)
                                          try rw [show (10) + (12) + 1 + (1) = 24 by lib_nat] at h
                                          try rw [show (10) + (12) + 1 = 23 by lib_nat] at h
                                          try rw [show (10) + (1) = 11 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (12))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (12)))))) := by
                                            have h := A2.mk K O x hT (1) (10) (13)
                                            try rw [show (10) + (13) + 1 + (1) = 25 by lib_nat] at h
                                            try rw [show (10) + (13) + 1 = 24 by lib_nat] at h
                                            try rw [show (10) + (1) = 11 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          rw [show 0 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (w + 26)) (Zs K x (12))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (11)) (Zs K x (w + 27))) (K.neg (K.mul (Zs K x (12)) (Zs K x (w + 26)))))) := by
                                            have h := A2.mk K O x hT (w + 15) (10) (0)
                                            try rw [show (10) + (0) + 1 + (w + 15) = w + 26 by lib_nat] at h
                                            try rw [show (10) + (0) + 1 = 11 by lib_nat] at h
                                            try rw [show (10) + (w + 15) = w + 25 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ i =>
              cases i with
              | zero =>
                cases w with
                | zero =>
                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13))))))
                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (14))) (K.neg (K.mul (Zs K x (13)) (Zs K x (13)))))) := by
                    have h := A2.mk K O x hT (1) (11) (0)
                    try rw [show (11) + (0) + 1 + (1) = 13 by lib_nat] at h
                    try rw [show (11) + (0) + 1 = 12 by lib_nat] at h
                    try rw [show (11) + (1) = 12 by lib_nat] at h
                    exact A2.nn_of_nonpos_neg K O _ h
                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ w =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (13))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (15))) (K.neg (K.mul (Zs K x (13)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (2) (11) (0)
                      try rw [show (11) + (0) + 1 + (2) = 14 by lib_nat] at h
                      try rw [show (11) + (0) + 1 = 12 by lib_nat] at h
                      try rw [show (11) + (2) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (13))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (16))) (K.neg (K.mul (Zs K x (13)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (3) (11) (0)
                        try rw [show (11) + (0) + 1 + (3) = 15 by lib_nat] at h
                        try rw [show (11) + (0) + 1 = 12 by lib_nat] at h
                        try rw [show (11) + (3) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (13))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (17))) (K.neg (K.mul (Zs K x (13)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (4) (11) (0)
                          try rw [show (11) + (0) + 1 + (4) = 16 by lib_nat] at h
                          try rw [show (11) + (0) + 1 = 12 by lib_nat] at h
                          try rw [show (11) + (4) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (13))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (18))) (K.neg (K.mul (Zs K x (13)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (5) (11) (0)
                            try rw [show (11) + (0) + 1 + (5) = 17 by lib_nat] at h
                            try rw [show (11) + (0) + 1 = 12 by lib_nat] at h
                            try rw [show (11) + (5) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (13))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (19))) (K.neg (K.mul (Zs K x (13)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (6) (11) (0)
                              try rw [show (11) + (0) + 1 + (6) = 18 by lib_nat] at h
                              try rw [show (11) + (0) + 1 = 12 by lib_nat] at h
                              try rw [show (11) + (6) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (13))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (20))) (K.neg (K.mul (Zs K x (13)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (7) (11) (0)
                                try rw [show (11) + (0) + 1 + (7) = 19 by lib_nat] at h
                                try rw [show (11) + (0) + 1 = 12 by lib_nat] at h
                                try rw [show (11) + (7) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (13)))))) := by
                                  have h := A2.mk K O x hT (1) (11) (7)
                                  try rw [show (11) + (7) + 1 + (1) = 20 by lib_nat] at h
                                  try rw [show (11) + (7) + 1 = 19 by lib_nat] at h
                                  try rw [show (11) + (1) = 12 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (13))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (13)))))) := by
                                    have h := A2.mk K O x hT (1) (11) (8)
                                    try rw [show (11) + (8) + 1 + (1) = 21 by lib_nat] at h
                                    try rw [show (11) + (8) + 1 = 20 by lib_nat] at h
                                    try rw [show (11) + (1) = 12 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (13))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (13)))))) := by
                                      have h := A2.mk K O x hT (1) (11) (9)
                                      try rw [show (11) + (9) + 1 + (1) = 22 by lib_nat] at h
                                      try rw [show (11) + (9) + 1 = 21 by lib_nat] at h
                                      try rw [show (11) + (1) = 12 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (13))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (13)))))) := by
                                        have h := A2.mk K O x hT (1) (11) (10)
                                        try rw [show (11) + (10) + 1 + (1) = 23 by lib_nat] at h
                                        try rw [show (11) + (10) + 1 = 22 by lib_nat] at h
                                        try rw [show (11) + (1) = 12 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (13))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (13)))))) := by
                                          have h := A2.mk K O x hT (1) (11) (11)
                                          try rw [show (11) + (11) + 1 + (1) = 24 by lib_nat] at h
                                          try rw [show (11) + (11) + 1 = 23 by lib_nat] at h
                                          try rw [show (11) + (1) = 12 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (13))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (13)))))) := by
                                            have h := A2.mk K O x hT (1) (11) (12)
                                            try rw [show (11) + (12) + 1 + (1) = 25 by lib_nat] at h
                                            try rw [show (11) + (12) + 1 = 24 by lib_nat] at h
                                            try rw [show (11) + (1) = 12 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (13))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (13)))))) := by
                                              have h := A2.mk K O x hT (1) (11) (13)
                                              try rw [show (11) + (13) + 1 + (1) = 26 by lib_nat] at h
                                              try rw [show (11) + (13) + 1 = 25 by lib_nat] at h
                                              try rw [show (11) + (1) = 12 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (w + 27)) (Zs K x (13))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (12)) (Zs K x (w + 28))) (K.neg (K.mul (Zs K x (13)) (Zs K x (w + 27)))))) := by
                                              have h := A2.mk K O x hT (w + 15) (11) (0)
                                              try rw [show (11) + (0) + 1 + (w + 15) = w + 27 by lib_nat] at h
                                              try rw [show (11) + (0) + 1 = 12 by lib_nat] at h
                                              try rw [show (11) + (w + 15) = w + 26 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ i =>
                cases i with
                | zero =>
                  cases w with
                  | zero =>
                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14))))))
                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (15))) (K.neg (K.mul (Zs K x (14)) (Zs K x (14)))))) := by
                      have h := A2.mk K O x hT (1) (12) (0)
                      try rw [show (12) + (0) + 1 + (1) = 14 by lib_nat] at h
                      try rw [show (12) + (0) + 1 = 13 by lib_nat] at h
                      try rw [show (12) + (1) = 13 by lib_nat] at h
                      exact A2.nn_of_nonpos_neg K O _ h
                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ w =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (14))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (16))) (K.neg (K.mul (Zs K x (14)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (2) (12) (0)
                        try rw [show (12) + (0) + 1 + (2) = 15 by lib_nat] at h
                        try rw [show (12) + (0) + 1 = 13 by lib_nat] at h
                        try rw [show (12) + (2) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (14))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (17))) (K.neg (K.mul (Zs K x (14)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (3) (12) (0)
                          try rw [show (12) + (0) + 1 + (3) = 16 by lib_nat] at h
                          try rw [show (12) + (0) + 1 = 13 by lib_nat] at h
                          try rw [show (12) + (3) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (14))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (18))) (K.neg (K.mul (Zs K x (14)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (4) (12) (0)
                            try rw [show (12) + (0) + 1 + (4) = 17 by lib_nat] at h
                            try rw [show (12) + (0) + 1 = 13 by lib_nat] at h
                            try rw [show (12) + (4) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (14))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (19))) (K.neg (K.mul (Zs K x (14)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (5) (12) (0)
                              try rw [show (12) + (0) + 1 + (5) = 18 by lib_nat] at h
                              try rw [show (12) + (0) + 1 = 13 by lib_nat] at h
                              try rw [show (12) + (5) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (14))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (20))) (K.neg (K.mul (Zs K x (14)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (6) (12) (0)
                                try rw [show (12) + (0) + 1 + (6) = 19 by lib_nat] at h
                                try rw [show (12) + (0) + 1 = 13 by lib_nat] at h
                                try rw [show (12) + (6) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (14))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (21))) (K.neg (K.mul (Zs K x (14)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (7) (12) (0)
                                  try rw [show (12) + (0) + 1 + (7) = 20 by lib_nat] at h
                                  try rw [show (12) + (0) + 1 = 13 by lib_nat] at h
                                  try rw [show (12) + (7) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (14))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (14)))))) := by
                                    have h := A2.mk K O x hT (1) (12) (7)
                                    try rw [show (12) + (7) + 1 + (1) = 21 by lib_nat] at h
                                    try rw [show (12) + (7) + 1 = 20 by lib_nat] at h
                                    try rw [show (12) + (1) = 13 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (14))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (14)))))) := by
                                      have h := A2.mk K O x hT (1) (12) (8)
                                      try rw [show (12) + (8) + 1 + (1) = 22 by lib_nat] at h
                                      try rw [show (12) + (8) + 1 = 21 by lib_nat] at h
                                      try rw [show (12) + (1) = 13 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (14))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (14)))))) := by
                                        have h := A2.mk K O x hT (1) (12) (9)
                                        try rw [show (12) + (9) + 1 + (1) = 23 by lib_nat] at h
                                        try rw [show (12) + (9) + 1 = 22 by lib_nat] at h
                                        try rw [show (12) + (1) = 13 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (14))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (14)))))) := by
                                          have h := A2.mk K O x hT (1) (12) (10)
                                          try rw [show (12) + (10) + 1 + (1) = 24 by lib_nat] at h
                                          try rw [show (12) + (10) + 1 = 23 by lib_nat] at h
                                          try rw [show (12) + (1) = 13 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (14))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (14)))))) := by
                                            have h := A2.mk K O x hT (1) (12) (11)
                                            try rw [show (12) + (11) + 1 + (1) = 25 by lib_nat] at h
                                            try rw [show (12) + (11) + 1 = 24 by lib_nat] at h
                                            try rw [show (12) + (1) = 13 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (14))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (14)))))) := by
                                              have h := A2.mk K O x hT (1) (12) (12)
                                              try rw [show (12) + (12) + 1 + (1) = 26 by lib_nat] at h
                                              try rw [show (12) + (12) + 1 = 25 by lib_nat] at h
                                              try rw [show (12) + (1) = 13 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (14))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (14)))))) := by
                                                have h := A2.mk K O x hT (1) (12) (13)
                                                try rw [show (12) + (13) + 1 + (1) = 27 by lib_nat] at h
                                                try rw [show (12) + (13) + 1 = 26 by lib_nat] at h
                                                try rw [show (12) + (1) = 13 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (w + 28)) (Zs K x (14))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (13)) (Zs K x (w + 29))) (K.neg (K.mul (Zs K x (14)) (Zs K x (w + 28)))))) := by
                                                have h := A2.mk K O x hT (w + 15) (12) (0)
                                                try rw [show (12) + (0) + 1 + (w + 15) = w + 28 by lib_nat] at h
                                                try rw [show (12) + (0) + 1 = 13 by lib_nat] at h
                                                try rw [show (12) + (w + 15) = w + 27 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                | succ i =>
                  cases i with
                  | zero =>
                    cases w with
                    | zero =>
                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15))))))
                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (16))) (K.neg (K.mul (Zs K x (15)) (Zs K x (15)))))) := by
                        have h := A2.mk K O x hT (1) (13) (0)
                        try rw [show (13) + (0) + 1 + (1) = 15 by lib_nat] at h
                        try rw [show (13) + (0) + 1 = 14 by lib_nat] at h
                        try rw [show (13) + (1) = 14 by lib_nat] at h
                        exact A2.nn_of_nonpos_neg K O _ h
                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ w =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (15))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (17))) (K.neg (K.mul (Zs K x (15)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (2) (13) (0)
                          try rw [show (13) + (0) + 1 + (2) = 16 by lib_nat] at h
                          try rw [show (13) + (0) + 1 = 14 by lib_nat] at h
                          try rw [show (13) + (2) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (15))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (18))) (K.neg (K.mul (Zs K x (15)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (3) (13) (0)
                            try rw [show (13) + (0) + 1 + (3) = 17 by lib_nat] at h
                            try rw [show (13) + (0) + 1 = 14 by lib_nat] at h
                            try rw [show (13) + (3) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (15))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (19))) (K.neg (K.mul (Zs K x (15)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (4) (13) (0)
                              try rw [show (13) + (0) + 1 + (4) = 18 by lib_nat] at h
                              try rw [show (13) + (0) + 1 = 14 by lib_nat] at h
                              try rw [show (13) + (4) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (15))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (20))) (K.neg (K.mul (Zs K x (15)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (5) (13) (0)
                                try rw [show (13) + (0) + 1 + (5) = 19 by lib_nat] at h
                                try rw [show (13) + (0) + 1 = 14 by lib_nat] at h
                                try rw [show (13) + (5) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (15))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (21))) (K.neg (K.mul (Zs K x (15)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (6) (13) (0)
                                  try rw [show (13) + (0) + 1 + (6) = 20 by lib_nat] at h
                                  try rw [show (13) + (0) + 1 = 14 by lib_nat] at h
                                  try rw [show (13) + (6) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (15))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (22))) (K.neg (K.mul (Zs K x (15)) (Zs K x (21)))))) := by
                                    have h := A2.mk K O x hT (7) (13) (0)
                                    try rw [show (13) + (0) + 1 + (7) = 21 by lib_nat] at h
                                    try rw [show (13) + (0) + 1 = 14 by lib_nat] at h
                                    try rw [show (13) + (7) = 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (15))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (15)))))) := by
                                      have h := A2.mk K O x hT (1) (13) (7)
                                      try rw [show (13) + (7) + 1 + (1) = 22 by lib_nat] at h
                                      try rw [show (13) + (7) + 1 = 21 by lib_nat] at h
                                      try rw [show (13) + (1) = 14 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (15))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (15)))))) := by
                                        have h := A2.mk K O x hT (1) (13) (8)
                                        try rw [show (13) + (8) + 1 + (1) = 23 by lib_nat] at h
                                        try rw [show (13) + (8) + 1 = 22 by lib_nat] at h
                                        try rw [show (13) + (1) = 14 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (15))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (15)))))) := by
                                          have h := A2.mk K O x hT (1) (13) (9)
                                          try rw [show (13) + (9) + 1 + (1) = 24 by lib_nat] at h
                                          try rw [show (13) + (9) + 1 = 23 by lib_nat] at h
                                          try rw [show (13) + (1) = 14 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (15))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (15)))))) := by
                                            have h := A2.mk K O x hT (1) (13) (10)
                                            try rw [show (13) + (10) + 1 + (1) = 25 by lib_nat] at h
                                            try rw [show (13) + (10) + 1 = 24 by lib_nat] at h
                                            try rw [show (13) + (1) = 14 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (15))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (15)))))) := by
                                              have h := A2.mk K O x hT (1) (13) (11)
                                              try rw [show (13) + (11) + 1 + (1) = 26 by lib_nat] at h
                                              try rw [show (13) + (11) + 1 = 25 by lib_nat] at h
                                              try rw [show (13) + (1) = 14 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (15))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (15)))))) := by
                                                have h := A2.mk K O x hT (1) (13) (12)
                                                try rw [show (13) + (12) + 1 + (1) = 27 by lib_nat] at h
                                                try rw [show (13) + (12) + 1 = 26 by lib_nat] at h
                                                try rw [show (13) + (1) = 14 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (15))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (15)))))) := by
                                                  have h := A2.mk K O x hT (1) (13) (13)
                                                  try rw [show (13) + (13) + 1 + (1) = 28 by lib_nat] at h
                                                  try rw [show (13) + (13) + 1 = 27 by lib_nat] at h
                                                  try rw [show (13) + (1) = 14 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (w + 29)) (Zs K x (15))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (14)) (Zs K x (w + 30))) (K.neg (K.mul (Zs K x (15)) (Zs K x (w + 29)))))) := by
                                                  have h := A2.mk K O x hT (w + 15) (13) (0)
                                                  try rw [show (13) + (0) + 1 + (w + 15) = w + 29 by lib_nat] at h
                                                  try rw [show (13) + (0) + 1 = 14 by lib_nat] at h
                                                  try rw [show (13) + (w + 15) = w + 28 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                  | succ i =>
                    cases i with
                    | zero =>
                      cases w with
                      | zero =>
                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16))))))
                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (17))) (K.neg (K.mul (Zs K x (16)) (Zs K x (16)))))) := by
                          have h := A2.mk K O x hT (1) (14) (0)
                          try rw [show (14) + (0) + 1 + (1) = 16 by lib_nat] at h
                          try rw [show (14) + (0) + 1 = 15 by lib_nat] at h
                          try rw [show (14) + (1) = 15 by lib_nat] at h
                          exact A2.nn_of_nonpos_neg K O _ h
                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ w =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (16))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (18))) (K.neg (K.mul (Zs K x (16)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (2) (14) (0)
                            try rw [show (14) + (0) + 1 + (2) = 17 by lib_nat] at h
                            try rw [show (14) + (0) + 1 = 15 by lib_nat] at h
                            try rw [show (14) + (2) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (16))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (19))) (K.neg (K.mul (Zs K x (16)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (3) (14) (0)
                              try rw [show (14) + (0) + 1 + (3) = 18 by lib_nat] at h
                              try rw [show (14) + (0) + 1 = 15 by lib_nat] at h
                              try rw [show (14) + (3) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (16))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (20))) (K.neg (K.mul (Zs K x (16)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (4) (14) (0)
                                try rw [show (14) + (0) + 1 + (4) = 19 by lib_nat] at h
                                try rw [show (14) + (0) + 1 = 15 by lib_nat] at h
                                try rw [show (14) + (4) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (16))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (21))) (K.neg (K.mul (Zs K x (16)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (5) (14) (0)
                                  try rw [show (14) + (0) + 1 + (5) = 20 by lib_nat] at h
                                  try rw [show (14) + (0) + 1 = 15 by lib_nat] at h
                                  try rw [show (14) + (5) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (16))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (22))) (K.neg (K.mul (Zs K x (16)) (Zs K x (21)))))) := by
                                    have h := A2.mk K O x hT (6) (14) (0)
                                    try rw [show (14) + (0) + 1 + (6) = 21 by lib_nat] at h
                                    try rw [show (14) + (0) + 1 = 15 by lib_nat] at h
                                    try rw [show (14) + (6) = 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (16))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (23))) (K.neg (K.mul (Zs K x (16)) (Zs K x (22)))))) := by
                                      have h := A2.mk K O x hT (7) (14) (0)
                                      try rw [show (14) + (0) + 1 + (7) = 22 by lib_nat] at h
                                      try rw [show (14) + (0) + 1 = 15 by lib_nat] at h
                                      try rw [show (14) + (7) = 21 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (16))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (16)))))) := by
                                        have h := A2.mk K O x hT (1) (14) (7)
                                        try rw [show (14) + (7) + 1 + (1) = 23 by lib_nat] at h
                                        try rw [show (14) + (7) + 1 = 22 by lib_nat] at h
                                        try rw [show (14) + (1) = 15 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (16))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (16)))))) := by
                                          have h := A2.mk K O x hT (1) (14) (8)
                                          try rw [show (14) + (8) + 1 + (1) = 24 by lib_nat] at h
                                          try rw [show (14) + (8) + 1 = 23 by lib_nat] at h
                                          try rw [show (14) + (1) = 15 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (16))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (16)))))) := by
                                            have h := A2.mk K O x hT (1) (14) (9)
                                            try rw [show (14) + (9) + 1 + (1) = 25 by lib_nat] at h
                                            try rw [show (14) + (9) + 1 = 24 by lib_nat] at h
                                            try rw [show (14) + (1) = 15 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (16))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (16)))))) := by
                                              have h := A2.mk K O x hT (1) (14) (10)
                                              try rw [show (14) + (10) + 1 + (1) = 26 by lib_nat] at h
                                              try rw [show (14) + (10) + 1 = 25 by lib_nat] at h
                                              try rw [show (14) + (1) = 15 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (16))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (16)))))) := by
                                                have h := A2.mk K O x hT (1) (14) (11)
                                                try rw [show (14) + (11) + 1 + (1) = 27 by lib_nat] at h
                                                try rw [show (14) + (11) + 1 = 26 by lib_nat] at h
                                                try rw [show (14) + (1) = 15 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (16))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (16)))))) := by
                                                  have h := A2.mk K O x hT (1) (14) (12)
                                                  try rw [show (14) + (12) + 1 + (1) = 28 by lib_nat] at h
                                                  try rw [show (14) + (12) + 1 = 27 by lib_nat] at h
                                                  try rw [show (14) + (1) = 15 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (16))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (16)))))) := by
                                                    have h := A2.mk K O x hT (1) (14) (13)
                                                    try rw [show (14) + (13) + 1 + (1) = 29 by lib_nat] at h
                                                    try rw [show (14) + (13) + 1 = 28 by lib_nat] at h
                                                    try rw [show (14) + (1) = 15 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (w + 30)) (Zs K x (16))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (15)) (Zs K x (w + 31))) (K.neg (K.mul (Zs K x (16)) (Zs K x (w + 30)))))) := by
                                                    have h := A2.mk K O x hT (w + 15) (14) (0)
                                                    try rw [show (14) + (0) + 1 + (w + 15) = w + 30 by lib_nat] at h
                                                    try rw [show (14) + (0) + 1 = 15 by lib_nat] at h
                                                    try rw [show (14) + (w + 15) = w + 29 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                    | succ i =>
                      cases i with
                      | zero =>
                        cases w with
                        | zero =>
                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17))))))
                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (18))) (K.neg (K.mul (Zs K x (17)) (Zs K x (17)))))) := by
                            have h := A2.mk K O x hT (1) (15) (0)
                            try rw [show (15) + (0) + 1 + (1) = 17 by lib_nat] at h
                            try rw [show (15) + (0) + 1 = 16 by lib_nat] at h
                            try rw [show (15) + (1) = 16 by lib_nat] at h
                            exact A2.nn_of_nonpos_neg K O _ h
                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ w =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (17))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (19))) (K.neg (K.mul (Zs K x (17)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (2) (15) (0)
                              try rw [show (15) + (0) + 1 + (2) = 18 by lib_nat] at h
                              try rw [show (15) + (0) + 1 = 16 by lib_nat] at h
                              try rw [show (15) + (2) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (17))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (20))) (K.neg (K.mul (Zs K x (17)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (3) (15) (0)
                                try rw [show (15) + (0) + 1 + (3) = 19 by lib_nat] at h
                                try rw [show (15) + (0) + 1 = 16 by lib_nat] at h
                                try rw [show (15) + (3) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (17))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (21))) (K.neg (K.mul (Zs K x (17)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (4) (15) (0)
                                  try rw [show (15) + (0) + 1 + (4) = 20 by lib_nat] at h
                                  try rw [show (15) + (0) + 1 = 16 by lib_nat] at h
                                  try rw [show (15) + (4) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (17))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (22))) (K.neg (K.mul (Zs K x (17)) (Zs K x (21)))))) := by
                                    have h := A2.mk K O x hT (5) (15) (0)
                                    try rw [show (15) + (0) + 1 + (5) = 21 by lib_nat] at h
                                    try rw [show (15) + (0) + 1 = 16 by lib_nat] at h
                                    try rw [show (15) + (5) = 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (17))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (23))) (K.neg (K.mul (Zs K x (17)) (Zs K x (22)))))) := by
                                      have h := A2.mk K O x hT (6) (15) (0)
                                      try rw [show (15) + (0) + 1 + (6) = 22 by lib_nat] at h
                                      try rw [show (15) + (0) + 1 = 16 by lib_nat] at h
                                      try rw [show (15) + (6) = 21 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (17))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (24))) (K.neg (K.mul (Zs K x (17)) (Zs K x (23)))))) := by
                                        have h := A2.mk K O x hT (7) (15) (0)
                                        try rw [show (15) + (0) + 1 + (7) = 23 by lib_nat] at h
                                        try rw [show (15) + (0) + 1 = 16 by lib_nat] at h
                                        try rw [show (15) + (7) = 22 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (17))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (17)))))) := by
                                          have h := A2.mk K O x hT (1) (15) (7)
                                          try rw [show (15) + (7) + 1 + (1) = 24 by lib_nat] at h
                                          try rw [show (15) + (7) + 1 = 23 by lib_nat] at h
                                          try rw [show (15) + (1) = 16 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (17))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (17)))))) := by
                                            have h := A2.mk K O x hT (1) (15) (8)
                                            try rw [show (15) + (8) + 1 + (1) = 25 by lib_nat] at h
                                            try rw [show (15) + (8) + 1 = 24 by lib_nat] at h
                                            try rw [show (15) + (1) = 16 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (17))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (17)))))) := by
                                              have h := A2.mk K O x hT (1) (15) (9)
                                              try rw [show (15) + (9) + 1 + (1) = 26 by lib_nat] at h
                                              try rw [show (15) + (9) + 1 = 25 by lib_nat] at h
                                              try rw [show (15) + (1) = 16 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (17))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (17)))))) := by
                                                have h := A2.mk K O x hT (1) (15) (10)
                                                try rw [show (15) + (10) + 1 + (1) = 27 by lib_nat] at h
                                                try rw [show (15) + (10) + 1 = 26 by lib_nat] at h
                                                try rw [show (15) + (1) = 16 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (17))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (17)))))) := by
                                                  have h := A2.mk K O x hT (1) (15) (11)
                                                  try rw [show (15) + (11) + 1 + (1) = 28 by lib_nat] at h
                                                  try rw [show (15) + (11) + 1 = 27 by lib_nat] at h
                                                  try rw [show (15) + (1) = 16 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (17))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (17)))))) := by
                                                    have h := A2.mk K O x hT (1) (15) (12)
                                                    try rw [show (15) + (12) + 1 + (1) = 29 by lib_nat] at h
                                                    try rw [show (15) + (12) + 1 = 28 by lib_nat] at h
                                                    try rw [show (15) + (1) = 16 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (31))) (K.neg (K.mul (Zs K x (30)) (Zs K x (17))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (31))) (K.neg (K.mul (Zs K x (30)) (Zs K x (17)))))) := by
                                                      have h := A2.mk K O x hT (1) (15) (13)
                                                      try rw [show (15) + (13) + 1 + (1) = 30 by lib_nat] at h
                                                      try rw [show (15) + (13) + 1 = 29 by lib_nat] at h
                                                      try rw [show (15) + (1) = 16 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (w + 31)) (Zs K x (17))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (16)) (Zs K x (w + 32))) (K.neg (K.mul (Zs K x (17)) (Zs K x (w + 31)))))) := by
                                                      have h := A2.mk K O x hT (w + 15) (15) (0)
                                                      try rw [show (15) + (0) + 1 + (w + 15) = w + 31 by lib_nat] at h
                                                      try rw [show (15) + (0) + 1 = 16 by lib_nat] at h
                                                      try rw [show (15) + (w + 15) = w + 30 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                      | succ i =>
                        cases i with
                        | zero =>
                          cases w with
                          | zero =>
                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18))))))
                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (19))) (K.neg (K.mul (Zs K x (18)) (Zs K x (18)))))) := by
                              have h := A2.mk K O x hT (1) (16) (0)
                              try rw [show (16) + (0) + 1 + (1) = 18 by lib_nat] at h
                              try rw [show (16) + (0) + 1 = 17 by lib_nat] at h
                              try rw [show (16) + (1) = 17 by lib_nat] at h
                              exact A2.nn_of_nonpos_neg K O _ h
                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ w =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (18))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (20))) (K.neg (K.mul (Zs K x (18)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (2) (16) (0)
                                try rw [show (16) + (0) + 1 + (2) = 19 by lib_nat] at h
                                try rw [show (16) + (0) + 1 = 17 by lib_nat] at h
                                try rw [show (16) + (2) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (18))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (21))) (K.neg (K.mul (Zs K x (18)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (3) (16) (0)
                                  try rw [show (16) + (0) + 1 + (3) = 20 by lib_nat] at h
                                  try rw [show (16) + (0) + 1 = 17 by lib_nat] at h
                                  try rw [show (16) + (3) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (18))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (22))) (K.neg (K.mul (Zs K x (18)) (Zs K x (21)))))) := by
                                    have h := A2.mk K O x hT (4) (16) (0)
                                    try rw [show (16) + (0) + 1 + (4) = 21 by lib_nat] at h
                                    try rw [show (16) + (0) + 1 = 17 by lib_nat] at h
                                    try rw [show (16) + (4) = 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (18))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (23))) (K.neg (K.mul (Zs K x (18)) (Zs K x (22)))))) := by
                                      have h := A2.mk K O x hT (5) (16) (0)
                                      try rw [show (16) + (0) + 1 + (5) = 22 by lib_nat] at h
                                      try rw [show (16) + (0) + 1 = 17 by lib_nat] at h
                                      try rw [show (16) + (5) = 21 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (18))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (24))) (K.neg (K.mul (Zs K x (18)) (Zs K x (23)))))) := by
                                        have h := A2.mk K O x hT (6) (16) (0)
                                        try rw [show (16) + (0) + 1 + (6) = 23 by lib_nat] at h
                                        try rw [show (16) + (0) + 1 = 17 by lib_nat] at h
                                        try rw [show (16) + (6) = 22 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (18))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (25))) (K.neg (K.mul (Zs K x (18)) (Zs K x (24)))))) := by
                                          have h := A2.mk K O x hT (7) (16) (0)
                                          try rw [show (16) + (0) + 1 + (7) = 24 by lib_nat] at h
                                          try rw [show (16) + (0) + 1 = 17 by lib_nat] at h
                                          try rw [show (16) + (7) = 23 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (18))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (18)))))) := by
                                            have h := A2.mk K O x hT (1) (16) (7)
                                            try rw [show (16) + (7) + 1 + (1) = 25 by lib_nat] at h
                                            try rw [show (16) + (7) + 1 = 24 by lib_nat] at h
                                            try rw [show (16) + (1) = 17 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (18))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (18)))))) := by
                                              have h := A2.mk K O x hT (1) (16) (8)
                                              try rw [show (16) + (8) + 1 + (1) = 26 by lib_nat] at h
                                              try rw [show (16) + (8) + 1 = 25 by lib_nat] at h
                                              try rw [show (16) + (1) = 17 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (18))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (18)))))) := by
                                                have h := A2.mk K O x hT (1) (16) (9)
                                                try rw [show (16) + (9) + 1 + (1) = 27 by lib_nat] at h
                                                try rw [show (16) + (9) + 1 = 26 by lib_nat] at h
                                                try rw [show (16) + (1) = 17 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (18))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (18)))))) := by
                                                  have h := A2.mk K O x hT (1) (16) (10)
                                                  try rw [show (16) + (10) + 1 + (1) = 28 by lib_nat] at h
                                                  try rw [show (16) + (10) + 1 = 27 by lib_nat] at h
                                                  try rw [show (16) + (1) = 17 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (18))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (18)))))) := by
                                                    have h := A2.mk K O x hT (1) (16) (11)
                                                    try rw [show (16) + (11) + 1 + (1) = 29 by lib_nat] at h
                                                    try rw [show (16) + (11) + 1 = 28 by lib_nat] at h
                                                    try rw [show (16) + (1) = 17 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (31))) (K.neg (K.mul (Zs K x (30)) (Zs K x (18))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (31))) (K.neg (K.mul (Zs K x (30)) (Zs K x (18)))))) := by
                                                      have h := A2.mk K O x hT (1) (16) (12)
                                                      try rw [show (16) + (12) + 1 + (1) = 30 by lib_nat] at h
                                                      try rw [show (16) + (12) + 1 = 29 by lib_nat] at h
                                                      try rw [show (16) + (1) = 17 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (32))) (K.neg (K.mul (Zs K x (31)) (Zs K x (18))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (32))) (K.neg (K.mul (Zs K x (31)) (Zs K x (18)))))) := by
                                                        have h := A2.mk K O x hT (1) (16) (13)
                                                        try rw [show (16) + (13) + 1 + (1) = 31 by lib_nat] at h
                                                        try rw [show (16) + (13) + 1 = 30 by lib_nat] at h
                                                        try rw [show (16) + (1) = 17 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                    | succ w =>
                                                      rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (w + 33))) (K.neg (K.mul (Zs K x (w + 32)) (Zs K x (18))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (17)) (Zs K x (w + 33))) (K.neg (K.mul (Zs K x (18)) (Zs K x (w + 32)))))) := by
                                                        have h := A2.mk K O x hT (w + 15) (16) (0)
                                                        try rw [show (16) + (0) + 1 + (w + 15) = w + 32 by lib_nat] at h
                                                        try rw [show (16) + (0) + 1 = 17 by lib_nat] at h
                                                        try rw [show (16) + (w + 15) = w + 31 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                        | succ i =>
                          cases i with
                          | zero =>
                            cases w with
                            | zero =>
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (19))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (20))) (K.neg (K.mul (Zs K x (19)) (Zs K x (19)))))) := by
                                have h := A2.mk K O x hT (1) (17) (0)
                                try rw [show (17) + (0) + 1 + (1) = 19 by lib_nat] at h
                                try rw [show (17) + (0) + 1 = 18 by lib_nat] at h
                                try rw [show (17) + (1) = 18 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (21))) (K.neg (K.mul (Zs K x (20)) (Zs K x (19))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (21))) (K.neg (K.mul (Zs K x (19)) (Zs K x (20)))))) := by
                                  have h := A2.mk K O x hT (2) (17) (0)
                                  try rw [show (17) + (0) + 1 + (2) = 20 by lib_nat] at h
                                  try rw [show (17) + (0) + 1 = 18 by lib_nat] at h
                                  try rw [show (17) + (2) = 19 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (22))) (K.neg (K.mul (Zs K x (21)) (Zs K x (19))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (22))) (K.neg (K.mul (Zs K x (19)) (Zs K x (21)))))) := by
                                    have h := A2.mk K O x hT (3) (17) (0)
                                    try rw [show (17) + (0) + 1 + (3) = 21 by lib_nat] at h
                                    try rw [show (17) + (0) + 1 = 18 by lib_nat] at h
                                    try rw [show (17) + (3) = 20 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (23))) (K.neg (K.mul (Zs K x (22)) (Zs K x (19))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (23))) (K.neg (K.mul (Zs K x (19)) (Zs K x (22)))))) := by
                                      have h := A2.mk K O x hT (4) (17) (0)
                                      try rw [show (17) + (0) + 1 + (4) = 22 by lib_nat] at h
                                      try rw [show (17) + (0) + 1 = 18 by lib_nat] at h
                                      try rw [show (17) + (4) = 21 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (24))) (K.neg (K.mul (Zs K x (23)) (Zs K x (19))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (24))) (K.neg (K.mul (Zs K x (19)) (Zs K x (23)))))) := by
                                        have h := A2.mk K O x hT (5) (17) (0)
                                        try rw [show (17) + (0) + 1 + (5) = 23 by lib_nat] at h
                                        try rw [show (17) + (0) + 1 = 18 by lib_nat] at h
                                        try rw [show (17) + (5) = 22 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (25))) (K.neg (K.mul (Zs K x (24)) (Zs K x (19))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (25))) (K.neg (K.mul (Zs K x (19)) (Zs K x (24)))))) := by
                                          have h := A2.mk K O x hT (6) (17) (0)
                                          try rw [show (17) + (0) + 1 + (6) = 24 by lib_nat] at h
                                          try rw [show (17) + (0) + 1 = 18 by lib_nat] at h
                                          try rw [show (17) + (6) = 23 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (26))) (K.neg (K.mul (Zs K x (25)) (Zs K x (19))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (26))) (K.neg (K.mul (Zs K x (19)) (Zs K x (25)))))) := by
                                            have h := A2.mk K O x hT (7) (17) (0)
                                            try rw [show (17) + (0) + 1 + (7) = 25 by lib_nat] at h
                                            try rw [show (17) + (0) + 1 = 18 by lib_nat] at h
                                            try rw [show (17) + (7) = 24 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (19))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (27))) (K.neg (K.mul (Zs K x (26)) (Zs K x (19)))))) := by
                                              have h := A2.mk K O x hT (1) (17) (7)
                                              try rw [show (17) + (7) + 1 + (1) = 26 by lib_nat] at h
                                              try rw [show (17) + (7) + 1 = 25 by lib_nat] at h
                                              try rw [show (17) + (1) = 18 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (19))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (28))) (K.neg (K.mul (Zs K x (27)) (Zs K x (19)))))) := by
                                                have h := A2.mk K O x hT (1) (17) (8)
                                                try rw [show (17) + (8) + 1 + (1) = 27 by lib_nat] at h
                                                try rw [show (17) + (8) + 1 = 26 by lib_nat] at h
                                                try rw [show (17) + (1) = 18 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (19))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (29))) (K.neg (K.mul (Zs K x (28)) (Zs K x (19)))))) := by
                                                  have h := A2.mk K O x hT (1) (17) (9)
                                                  try rw [show (17) + (9) + 1 + (1) = 28 by lib_nat] at h
                                                  try rw [show (17) + (9) + 1 = 27 by lib_nat] at h
                                                  try rw [show (17) + (1) = 18 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (19))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (30))) (K.neg (K.mul (Zs K x (29)) (Zs K x (19)))))) := by
                                                    have h := A2.mk K O x hT (1) (17) (10)
                                                    try rw [show (17) + (10) + 1 + (1) = 29 by lib_nat] at h
                                                    try rw [show (17) + (10) + 1 = 28 by lib_nat] at h
                                                    try rw [show (17) + (1) = 18 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (31))) (K.neg (K.mul (Zs K x (30)) (Zs K x (19))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (31))) (K.neg (K.mul (Zs K x (30)) (Zs K x (19)))))) := by
                                                      have h := A2.mk K O x hT (1) (17) (11)
                                                      try rw [show (17) + (11) + 1 + (1) = 30 by lib_nat] at h
                                                      try rw [show (17) + (11) + 1 = 29 by lib_nat] at h
                                                      try rw [show (17) + (1) = 18 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (32))) (K.neg (K.mul (Zs K x (31)) (Zs K x (19))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (32))) (K.neg (K.mul (Zs K x (31)) (Zs K x (19)))))) := by
                                                        have h := A2.mk K O x hT (1) (17) (12)
                                                        try rw [show (17) + (12) + 1 + (1) = 31 by lib_nat] at h
                                                        try rw [show (17) + (12) + 1 = 30 by lib_nat] at h
                                                        try rw [show (17) + (1) = 18 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (33))) (K.neg (K.mul (Zs K x (32)) (Zs K x (19))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (33))) (K.neg (K.mul (Zs K x (32)) (Zs K x (19)))))) := by
                                                          have h := A2.mk K O x hT (1) (17) (13)
                                                          try rw [show (17) + (13) + 1 + (1) = 32 by lib_nat] at h
                                                          try rw [show (17) + (13) + 1 = 31 by lib_nat] at h
                                                          try rw [show (17) + (1) = 18 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                      | succ w =>
                                                        rw [show 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = w + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (w + 34))) (K.neg (K.mul (Zs K x (w + 33)) (Zs K x (19))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (18)) (Zs K x (w + 34))) (K.neg (K.mul (Zs K x (19)) (Zs K x (w + 33)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (17) (0)
                                                          try rw [show (17) + (0) + 1 + (w + 15) = w + 33 by lib_nat] at h
                                                          try rw [show (17) + (0) + 1 = 18 by lib_nat] at h
                                                          try rw [show (17) + (w + 15) = w + 32 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                          | succ a =>
                            cases w with
                            | zero =>
                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0 + 1 = a + 14 by lib_nat]
                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 20))))))
                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 21))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 20)))))) := by
                                have h := A2.mk K O x hT (1) (a + 18) (0)
                                try rw [show (a + 18) + (0) + 1 + (1) = a + 20 by lib_nat] at h
                                try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                try rw [show (a + 18) + (1) = a + 19 by lib_nat] at h
                                exact A2.nn_of_nonpos_neg K O _ h
                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                            | succ w =>
                              cases w with
                              | zero =>
                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 15 by lib_nat]
                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 21)) (Zs K x (a + 20))))))
                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 22))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 21)))))) := by
                                  have h := A2.mk K O x hT (2) (a + 18) (0)
                                  try rw [show (a + 18) + (0) + 1 + (2) = a + 21 by lib_nat] at h
                                  try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                  try rw [show (a + 18) + (2) = a + 20 by lib_nat] at h
                                  exact A2.nn_of_nonpos_neg K O _ h
                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                              | succ w =>
                                cases w with
                                | zero =>
                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 16 by lib_nat]
                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 22)) (Zs K x (a + 20))))))
                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 23))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 22)))))) := by
                                    have h := A2.mk K O x hT (3) (a + 18) (0)
                                    try rw [show (a + 18) + (0) + 1 + (3) = a + 22 by lib_nat] at h
                                    try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                    try rw [show (a + 18) + (3) = a + 21 by lib_nat] at h
                                    exact A2.nn_of_nonpos_neg K O _ h
                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                | succ w =>
                                  cases w with
                                  | zero =>
                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1) + 1 = a + 17 by lib_nat]
                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 23)) (Zs K x (a + 20))))))
                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 24))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 23)))))) := by
                                      have h := A2.mk K O x hT (4) (a + 18) (0)
                                      try rw [show (a + 18) + (0) + 1 + (4) = a + 23 by lib_nat] at h
                                      try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                      try rw [show (a + 18) + (4) = a + 22 by lib_nat] at h
                                      exact A2.nn_of_nonpos_neg K O _ h
                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                  | succ w =>
                                    cases w with
                                    | zero =>
                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1) + 1 = a + 18 by lib_nat]
                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 24)) (Zs K x (a + 20))))))
                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 25))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 24)))))) := by
                                        have h := A2.mk K O x hT (5) (a + 18) (0)
                                        try rw [show (a + 18) + (0) + 1 + (5) = a + 24 by lib_nat] at h
                                        try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                        try rw [show (a + 18) + (5) = a + 23 by lib_nat] at h
                                        exact A2.nn_of_nonpos_neg K O _ h
                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                    | succ w =>
                                      cases w with
                                      | zero =>
                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1) + 1 = a + 19 by lib_nat]
                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 25)) (Zs K x (a + 20))))))
                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 26))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 25)))))) := by
                                          have h := A2.mk K O x hT (6) (a + 18) (0)
                                          try rw [show (a + 18) + (0) + 1 + (6) = a + 25 by lib_nat] at h
                                          try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                          try rw [show (a + 18) + (6) = a + 24 by lib_nat] at h
                                          exact A2.nn_of_nonpos_neg K O _ h
                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                      | succ w =>
                                        cases w with
                                        | zero =>
                                          rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 20 by lib_nat]
                                          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 26)) (Zs K x (a + 20))))))
                                          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 27))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 26)))))) := by
                                            have h := A2.mk K O x hT (7) (a + 18) (0)
                                            try rw [show (a + 18) + (0) + 1 + (7) = a + 26 by lib_nat] at h
                                            try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                            try rw [show (a + 18) + (7) = a + 25 by lib_nat] at h
                                            exact A2.nn_of_nonpos_neg K O _ h
                                          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                        | succ w =>
                                          cases w with
                                          | zero =>
                                            rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 21 by lib_nat]
                                            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 27)) (Zs K x (a + 20))))))
                                            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 28))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 27)))))) := by
                                              have h := A2.mk K O x hT (8) (a + 18) (0)
                                              try rw [show (a + 18) + (0) + 1 + (8) = a + 27 by lib_nat] at h
                                              try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                              try rw [show (a + 18) + (8) = a + 26 by lib_nat] at h
                                              exact A2.nn_of_nonpos_neg K O _ h
                                            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                          | succ w =>
                                            cases w with
                                            | zero =>
                                              rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 22 by lib_nat]
                                              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 28)) (Zs K x (a + 20))))))
                                              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 29))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 28)))))) := by
                                                have h := A2.mk K O x hT (9) (a + 18) (0)
                                                try rw [show (a + 18) + (0) + 1 + (9) = a + 28 by lib_nat] at h
                                                try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                                try rw [show (a + 18) + (9) = a + 27 by lib_nat] at h
                                                exact A2.nn_of_nonpos_neg K O _ h
                                              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                            | succ w =>
                                              cases w with
                                              | zero =>
                                                rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 23 by lib_nat]
                                                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 29)) (Zs K x (a + 20))))))
                                                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 30))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 29)))))) := by
                                                  have h := A2.mk K O x hT (10) (a + 18) (0)
                                                  try rw [show (a + 18) + (0) + 1 + (10) = a + 29 by lib_nat] at h
                                                  try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                                  try rw [show (a + 18) + (10) = a + 28 by lib_nat] at h
                                                  exact A2.nn_of_nonpos_neg K O _ h
                                                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                              | succ w =>
                                                cases w with
                                                | zero =>
                                                  rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 24 by lib_nat]
                                                  show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 30)) (Zs K x (a + 20))))))
                                                  have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 31))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 30)))))) := by
                                                    have h := A2.mk K O x hT (11) (a + 18) (0)
                                                    try rw [show (a + 18) + (0) + 1 + (11) = a + 30 by lib_nat] at h
                                                    try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                                    try rw [show (a + 18) + (11) = a + 29 by lib_nat] at h
                                                    exact A2.nn_of_nonpos_neg K O _ h
                                                  exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                | succ w =>
                                                  cases w with
                                                  | zero =>
                                                    rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 25 by lib_nat]
                                                    show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 31)) (Zs K x (a + 20))))))
                                                    have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 32))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 31)))))) := by
                                                      have h := A2.mk K O x hT (12) (a + 18) (0)
                                                      try rw [show (a + 18) + (0) + 1 + (12) = a + 31 by lib_nat] at h
                                                      try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                                      try rw [show (a + 18) + (12) = a + 30 by lib_nat] at h
                                                      exact A2.nn_of_nonpos_neg K O _ h
                                                    exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                  | succ w =>
                                                    cases w with
                                                    | zero =>
                                                      rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 26 by lib_nat]
                                                      show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 33))) (K.neg (K.mul (Zs K x (a + 32)) (Zs K x (a + 20))))))
                                                      have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 33))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 32)))))) := by
                                                        have h := A2.mk K O x hT (13) (a + 18) (0)
                                                        try rw [show (a + 18) + (0) + 1 + (13) = a + 32 by lib_nat] at h
                                                        try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                                        try rw [show (a + 18) + (13) = a + 31 by lib_nat] at h
                                                        exact A2.nn_of_nonpos_neg K O _ h
                                                      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                    | succ w =>
                                                      cases w with
                                                      | zero =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + 27 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 34))) (K.neg (K.mul (Zs K x (a + 33)) (Zs K x (a + 20))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + 34))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + 33)))))) := by
                                                          have h := A2.mk K O x hT (14) (a + 18) (0)
                                                          try rw [show (a + 18) + (0) + 1 + (14) = a + 33 by lib_nat] at h
                                                          try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                                          try rw [show (a + 18) + (14) = a + 32 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
                                                      | succ w =>
                                                        rw [show a + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 = a + w + 28 by lib_nat]
                                                        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + w + 35))) (K.neg (K.mul (Zs K x (a + w + 34)) (Zs K x (a + 20))))))
                                                        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 19)) (Zs K x (a + w + 35))) (K.neg (K.mul (Zs K x (a + 20)) (Zs K x (a + w + 34)))))) := by
                                                          have h := A2.mk K O x hT (w + 15) (a + 18) (0)
                                                          try rw [show (a + 18) + (0) + 1 + (w + 15) = a + w + 34 by lib_nat] at h
                                                          try rw [show (a + 18) + (0) + 1 = a + 19 by lib_nat] at h
                                                          try rw [show (a + 18) + (w + 15) = a + w + 33 by lib_nat] at h
                                                          exact A2.nn_of_nonpos_neg K O _ h
                                                        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)

end signs

end GenA7
