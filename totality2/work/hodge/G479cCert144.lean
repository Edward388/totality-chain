/-
  hodge/G479cCert144.lean — T41 (Open.Hodge.G479c): unit-orbit representatives of degree 144 (indices 0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 15, 16, 18, 19, 20, 21, 22, 23, 25, 27, 28, 30, 31, 34, 35, 36, 38, 40, 42, 44, 46, 47, 48 in reps144 of
  stmt/Hodge) lie in AlgStd.AlgStd, by integer certificates over pairs and Hasse–Davenport tuples (with pullbacks
  and unit twists; ξ₁₂ lifts when 12 ∣ m) — tools/stdcert_many.py, tools/std_lean_many.py.
  Lean 4 core plus hodge/AlgStd, hodge/AlgCheck (sub_perm), hodge/AlgLat (app_nil).
-/
import hodge.AlgStd
import hodge.AlgLat

namespace G479cCert144C0
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [1, 6, 23, 119, 141, 142] := by
  have g0 : AlgStd 144 [3, 141] := AlgStd.pair 144 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [6, 138] := AlgStd.pair 144 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [71, 73] := AlgStd.pair 144 71 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [3, 75, 138, 72] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [1, 73, 142, 72] := (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have g6 : AlgStd 144 [23, 119, 71, 75, 48, 96] := (AlgStd.twist 23 rfl (AlgStd.hd 144 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [3, 141, 6, 138, 1, 73, 142, 72, 23, 119, 71, 75, 48, 96] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g5 g6)))
  have aN : AlgStd 144 [48, 96, 71, 73, 3, 75, 138, 72] := (AlgStd.app g2 (AlgStd.app g3 g4))
  have p := AlgCheck.sub_perm ([48, 96, 71, 73, 3, 75, 138, 72] ++ [1, 6, 23, 119, 141, 142]) [3, 141, 6, 138, 1, 73, 142, 72, 23, 119, 71, 75, 48, 96] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C0

namespace G479cCert144C1
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [1, 22, 73, 98, 100, 138] := by
  have g0 : AlgStd 144 [2, 142] := AlgStd.pair 144 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [50, 94] := AlgStd.pair 144 50 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [22, 94, 100, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [2, 50, 98, 138, 96, 48] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [1, 73, 142, 72] := (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have aP : AlgStd 144 [22, 94, 100, 72, 2, 50, 98, 138, 96, 48, 1, 73, 142, 72] := (AlgStd.app g4 (AlgStd.app g5 g6))
  have aN : AlgStd 144 [2, 142, 48, 96, 50, 94, 72, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 g3)))
  have p := AlgCheck.sub_perm ([2, 142, 48, 96, 50, 94, 72, 72] ++ [1, 22, 73, 98, 100, 138]) [22, 94, 100, 72, 2, 50, 98, 138, 96, 48, 1, 73, 142, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C1

namespace G479cCert144C2
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [1, 23, 50, 98, 119, 141] := by
  have g0 : AlgStd 144 [25, 119] := AlgStd.pair 144 25 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [49, 95] := AlgStd.pair 144 49 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [50, 94] := AlgStd.pair 144 50 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [23, 95, 98, 72] := (AlgStd.twist 23 rfl (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [25, 97, 94, 72] := (AlgStd.twist 25 rfl (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [1, 49, 97, 141, 96, 48] := (AlgStd.hd 144 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have aP : AlgStd 144 [25, 119, 50, 94, 23, 95, 98, 72, 1, 49, 97, 141, 96, 48] := (AlgStd.app g0 (AlgStd.app g3 (AlgStd.app g4 g6)))
  have aN : AlgStd 144 [48, 96, 49, 95, 25, 97, 94, 72] := (AlgStd.app g1 (AlgStd.app g2 g5))
  have p := AlgCheck.sub_perm ([48, 96, 49, 95, 25, 97, 94, 72] ++ [1, 23, 50, 98, 119, 141]) [25, 119, 50, 94, 23, 95, 98, 72, 1, 49, 97, 141, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C2

namespace G479cCert144C3
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [1, 25, 73, 97, 98, 138] := by
  have g0 : AlgStd 144 [2, 142] := AlgStd.pair 144 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [50, 94] := AlgStd.pair 144 50 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [2, 50, 98, 138, 96, 48] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [1, 73, 142, 72] := (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have g6 : AlgStd 144 [25, 97, 94, 72] := (AlgStd.twist 25 rfl (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [2, 50, 98, 138, 96, 48, 1, 73, 142, 72, 25, 97, 94, 72] := (AlgStd.app g4 (AlgStd.app g5 g6))
  have aN : AlgStd 144 [2, 142, 48, 96, 50, 94, 72, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 g3)))
  have p := AlgCheck.sub_perm ([2, 142, 48, 96, 50, 94, 72, 72] ++ [1, 25, 73, 97, 98, 138]) [2, 50, 98, 138, 96, 48, 1, 73, 142, 72, 25, 97, 94, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C3

namespace G479cCert144C4
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [1, 37, 73, 76, 109, 136] := by
  have g0 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [4, 76, 136, 72] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g2 : AlgStd 144 [70, 142, 4, 72] := (AlgStd.twist 35 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g3 : AlgStd 144 [1, 73, 142, 72] := (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have g4 : AlgStd 144 [37, 109, 70, 72] := (AlgStd.twist 37 rfl (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [4, 76, 136, 72, 1, 73, 142, 72, 37, 109, 70, 72] := (AlgStd.app g1 (AlgStd.app g3 g4))
  have aN : AlgStd 144 [72, 72, 70, 142, 4, 72] := (AlgStd.app g0 g2)
  have p := AlgCheck.sub_perm ([72, 72, 70, 142, 4, 72] ++ [1, 37, 73, 76, 109, 136]) [4, 76, 136, 72, 1, 73, 142, 72, 37, 109, 70, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C4

namespace G479cCert144C5
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [1, 50, 52, 73, 118, 138] := by
  have g0 : AlgStd 144 [2, 142] := AlgStd.pair 144 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [26, 118] := AlgStd.pair 144 26 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [52, 92] := AlgStd.pair 144 52 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [26, 98, 92, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [2, 50, 98, 138, 96, 48] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [1, 73, 142, 72] := (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have aP : AlgStd 144 [26, 118, 52, 92, 2, 50, 98, 138, 96, 48, 1, 73, 142, 72] := (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g5 g6)))
  have aN : AlgStd 144 [2, 142, 48, 96, 26, 98, 92, 72] := (AlgStd.app g0 (AlgStd.app g2 g4))
  have p := AlgCheck.sub_perm ([2, 142, 48, 96, 26, 98, 92, 72] ++ [1, 50, 52, 73, 118, 138]) [26, 118, 52, 92, 2, 50, 98, 138, 96, 48, 1, 73, 142, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C5

namespace G479cCert144C6
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [1, 50, 69, 73, 98, 141] := by
  have g0 : AlgStd 144 [2, 142] := AlgStd.pair 144 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [3, 141] := AlgStd.pair 144 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [69, 75] := AlgStd.pair 144 69 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [3, 75, 138, 72] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [2, 50, 98, 138, 96, 48] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [1, 73, 142, 72] := (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have aP : AlgStd 144 [3, 141, 69, 75, 2, 50, 98, 138, 96, 48, 1, 73, 142, 72] := (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g5 g6)))
  have aN : AlgStd 144 [2, 142, 48, 96, 3, 75, 138, 72] := (AlgStd.app g0 (AlgStd.app g2 g4))
  have p := AlgCheck.sub_perm ([2, 142, 48, 96, 3, 75, 138, 72] ++ [1, 50, 69, 73, 98, 141]) [3, 141, 69, 75, 2, 50, 98, 138, 96, 48, 1, 73, 142, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C6

namespace G479cCert144C7
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [1, 50, 73, 78, 98, 132] := by
  have g0 : AlgStd 144 [2, 142] := AlgStd.pair 144 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [6, 138] := AlgStd.pair 144 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [6, 78, 132, 72] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [2, 50, 98, 138, 96, 48] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [1, 73, 142, 72] := (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have aP : AlgStd 144 [6, 78, 132, 72, 2, 50, 98, 138, 96, 48, 1, 73, 142, 72] := (AlgStd.app g4 (AlgStd.app g5 g6))
  have aN : AlgStd 144 [2, 142, 6, 138, 48, 96, 72, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 g3)))
  have p := AlgCheck.sub_perm ([2, 142, 6, 138, 48, 96, 72, 72] ++ [1, 50, 73, 78, 98, 132]) [6, 78, 132, 72, 2, 50, 98, 138, 96, 48, 1, 73, 142, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C7

namespace G479cCert144C9
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [1, 50, 73, 98, 102, 108] := by
  have g0 : AlgStd 144 [36, 108] := AlgStd.pair 144 36 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [46, 98] := AlgStd.pair 144 46 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [50, 94] := AlgStd.pair 144 50 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [126, 54, 36, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g4 : AlgStd 144 [6, 54, 102, 126, 96, 48] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [46, 142, 94, 6, 48, 96] := (AlgStd.twist 23 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [1, 73, 142, 72] := (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have aP : AlgStd 144 [36, 108, 46, 98, 50, 94, 6, 54, 102, 126, 96, 48, 1, 73, 142, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g4 g6))))
  have aN : AlgStd 144 [126, 54, 36, 72, 46, 142, 94, 6, 48, 96] := (AlgStd.app g3 g5)
  have p := AlgCheck.sub_perm ([126, 54, 36, 72, 46, 142, 94, 6, 48, 96] ++ [1, 50, 73, 98, 102, 108]) [36, 108, 46, 98, 50, 94, 6, 54, 102, 126, 96, 48, 1, 73, 142, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C9

namespace G479cCert144C10
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 12, 22, 118, 138, 140] := by
  have g0 : AlgStd 144 [6, 138] := AlgStd.pair 144 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [12, 132] := AlgStd.pair 144 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [70, 74] := AlgStd.pair 144 70 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [6, 78, 132, 72] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [22, 118, 70, 78, 48, 96] := (AlgStd.twist 11 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [6, 138, 12, 132, 2, 74, 140, 72, 22, 118, 70, 78, 48, 96] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g5 g6)))
  have aN : AlgStd 144 [48, 96, 70, 74, 6, 78, 132, 72] := (AlgStd.app g2 (AlgStd.app g3 g4))
  have p := AlgCheck.sub_perm ([48, 96, 70, 74, 6, 78, 132, 72] ++ [2, 12, 22, 118, 138, 140]) [6, 138, 12, 132, 2, 74, 140, 72, 22, 118, 70, 78, 48, 96] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C10

namespace G479cCert144C12
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 20, 74, 100, 104, 132] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [52, 92] := AlgStd.pair 144 52 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [20, 92, 104, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [20, 92, 104, 72, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72] := (AlgStd.app g4 (AlgStd.app g5 g6))
  have aN : AlgStd 144 [4, 140, 48, 96, 52, 92, 72, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 g3)))
  have p := AlgCheck.sub_perm ([4, 140, 48, 96, 52, 92, 72, 72] ++ [2, 20, 74, 100, 104, 132]) [20, 92, 104, 72, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C12

namespace G479cCert144C15
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 22, 36, 114, 118, 140] := by
  have g0 : AlgStd 144 [30, 114] := AlgStd.pair 144 30 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [70, 74] := AlgStd.pair 144 70 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [126, 54, 36, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g4 : AlgStd 144 [30, 126, 78, 54, 48, 96] := (AlgStd.twist 5 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [22, 118, 70, 78, 48, 96] := (AlgStd.twist 11 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [30, 114, 126, 54, 36, 72, 2, 74, 140, 72, 22, 118, 70, 78, 48, 96] := (AlgStd.app g0 (AlgStd.app g3 (AlgStd.app g5 g6)))
  have aN : AlgStd 144 [70, 74, 72, 72, 30, 126, 78, 54, 48, 96] := (AlgStd.app g1 (AlgStd.app g2 g4))
  have p := AlgCheck.sub_perm ([70, 74, 72, 72, 30, 126, 78, 54, 48, 96] ++ [2, 22, 36, 114, 118, 140]) [30, 114, 126, 54, 36, 72, 2, 74, 140, 72, 22, 118, 70, 78, 48, 96] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C15

namespace G479cCert144C16
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 22, 39, 111, 118, 140] := by
  have g0 : AlgStd 144 [33, 111] := AlgStd.pair 144 33 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [39, 105] := AlgStd.pair 144 39 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [70, 74] := AlgStd.pair 144 70 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [33, 105, 78, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [22, 118, 70, 78, 48, 96] := (AlgStd.twist 11 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [33, 111, 39, 105, 2, 74, 140, 72, 22, 118, 70, 78, 48, 96] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g5 g6)))
  have aN : AlgStd 144 [48, 96, 70, 74, 33, 105, 78, 72] := (AlgStd.app g2 (AlgStd.app g3 g4))
  have p := AlgCheck.sub_perm ([48, 96, 70, 74, 33, 105, 78, 72] ++ [2, 22, 39, 111, 118, 140]) [33, 111, 39, 105, 2, 74, 140, 72, 22, 118, 70, 78, 48, 96] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C16

namespace G479cCert144C18
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 22, 52, 100, 118, 138] := by
  have g0 : AlgStd 144 [26, 118] := AlgStd.pair 144 26 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [50, 94] := AlgStd.pair 144 50 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [52, 92] := AlgStd.pair 144 52 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [22, 94, 100, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [26, 98, 92, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [2, 50, 98, 138, 96, 48] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [26, 118, 52, 92, 22, 94, 100, 72, 2, 50, 98, 138, 96, 48] := (AlgStd.app g0 (AlgStd.app g3 (AlgStd.app g4 g6)))
  have aN : AlgStd 144 [48, 96, 50, 94, 26, 98, 92, 72] := (AlgStd.app g1 (AlgStd.app g2 g5))
  have p := AlgCheck.sub_perm ([48, 96, 50, 94, 26, 98, 92, 72] ++ [2, 22, 52, 100, 118, 138]) [26, 118, 52, 92, 22, 94, 100, 72, 2, 50, 98, 138, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C18

namespace G479cCert144C19
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 26, 74, 98, 100, 132] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [52, 92] := AlgStd.pair 144 52 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [26, 98, 92, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [4, 52, 100, 132, 96, 48, 2, 74, 140, 72, 26, 98, 92, 72] := (AlgStd.app g4 (AlgStd.app g5 g6))
  have aN : AlgStd 144 [4, 140, 48, 96, 52, 92, 72, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 g3)))
  have p := AlgCheck.sub_perm ([4, 140, 48, 96, 52, 92, 72, 72] ++ [2, 26, 74, 98, 100, 132]) [4, 52, 100, 132, 96, 48, 2, 74, 140, 72, 26, 98, 92, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C19

namespace G479cCert144C20
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 38, 74, 80, 110, 128] := by
  have g0 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [8, 80, 128, 72] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g2 : AlgStd 144 [68, 140, 8, 72] := (AlgStd.twist 17 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g3 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g4 : AlgStd 144 [38, 110, 68, 72] := (AlgStd.twist 19 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [8, 80, 128, 72, 2, 74, 140, 72, 38, 110, 68, 72] := (AlgStd.app g1 (AlgStd.app g3 g4))
  have aN : AlgStd 144 [72, 72, 68, 140, 8, 72] := (AlgStd.app g0 g2)
  have p := AlgCheck.sub_perm ([72, 72, 68, 140, 8, 72] ++ [2, 38, 74, 80, 110, 128]) [8, 80, 128, 72, 2, 74, 140, 72, 38, 110, 68, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C20

namespace G479cCert144C21
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 38, 74, 96, 110, 112] := by
  have g0 : AlgStd 144 [36, 108] := AlgStd.pair 144 36 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [16, 64, 112, 96, 96, 48] := (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g3 : AlgStd 144 [136, 64, 16, 72] := (AlgStd.twist 17 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g4 : AlgStd 144 [2, 38, 74, 110, 136, 108, 72, 36] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 4 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [16, 64, 112, 96, 96, 48, 2, 38, 74, 110, 136, 108, 72, 36] := (AlgStd.app g2 g4)
  have aN : AlgStd 144 [36, 108, 48, 96, 136, 64, 16, 72] := (AlgStd.app g0 (AlgStd.app g1 g3))
  have p := AlgCheck.sub_perm ([36, 108, 48, 96, 136, 64, 16, 72] ++ [2, 38, 74, 96, 110, 112]) [16, 64, 112, 96, 96, 48, 2, 38, 74, 110, 136, 108, 72, 36] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C21

namespace G479cCert144C22
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 52, 56, 74, 116, 132] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [28, 116] := AlgStd.pair 144 28 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [56, 88] := AlgStd.pair 144 56 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [28, 100, 88, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [28, 116, 56, 88, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72] := (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g5 g6)))
  have aN : AlgStd 144 [4, 140, 48, 96, 28, 100, 88, 72] := (AlgStd.app g0 (AlgStd.app g2 g4))
  have p := AlgCheck.sub_perm ([4, 140, 48, 96, 28, 100, 88, 72] ++ [2, 52, 56, 74, 116, 132]) [28, 116, 56, 88, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C22

namespace G479cCert144C23
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 52, 66, 74, 100, 138] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [6, 138] := AlgStd.pair 144 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [66, 78] := AlgStd.pair 144 66 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [6, 78, 132, 72] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [6, 138, 66, 78, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72] := (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g5 g6)))
  have aN : AlgStd 144 [4, 140, 48, 96, 6, 78, 132, 72] := (AlgStd.app g0 (AlgStd.app g2 g4))
  have p := AlgCheck.sub_perm ([4, 140, 48, 96, 6, 78, 132, 72] ++ [2, 52, 66, 74, 100, 138]) [6, 138, 66, 78, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C23

namespace G479cCert144C25
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 52, 74, 84, 100, 120] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [12, 132] := AlgStd.pair 144 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [12, 84, 120, 72] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [12, 84, 120, 72, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72] := (AlgStd.app g4 (AlgStd.app g5 g6))
  have aN : AlgStd 144 [4, 140, 12, 132, 48, 96, 72, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 g3)))
  have p := AlgCheck.sub_perm ([4, 140, 12, 132, 48, 96, 72, 72] ++ [2, 52, 74, 84, 100, 120]) [12, 84, 120, 72, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C25

namespace G479cCert144C27
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [3, 18, 21, 117, 135, 138] := by
  have g0 : AlgStd 144 [9, 135] := AlgStd.pair 144 9 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [18, 126] := AlgStd.pair 144 18 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [69, 75] := AlgStd.pair 144 69 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [9, 81, 126, 72] := (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [3, 75, 138, 72] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [21, 69, 117, 81, 96, 48] := (AlgStd.twist 7 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [9, 135, 18, 126, 3, 75, 138, 72, 21, 69, 117, 81, 96, 48] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g5 g6)))
  have aN : AlgStd 144 [48, 96, 69, 75, 9, 81, 126, 72] := (AlgStd.app g2 (AlgStd.app g3 g4))
  have p := AlgCheck.sub_perm ([48, 96, 69, 75, 9, 81, 126, 72] ++ [3, 18, 21, 117, 135, 138]) [9, 135, 18, 126, 3, 75, 138, 72, 21, 69, 117, 81, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C27

namespace G479cCert144C28
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [3, 21, 54, 102, 117, 135] := by
  have g0 : AlgStd 144 [45, 99] := AlgStd.pair 144 45 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [51, 93] := AlgStd.pair 144 51 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [45, 117, 54, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [21, 93, 102, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [3, 51, 99, 135, 96, 48] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [45, 117, 54, 72, 21, 93, 102, 72, 3, 51, 99, 135, 96, 48] := (AlgStd.app g4 (AlgStd.app g5 g6))
  have aN : AlgStd 144 [45, 99, 48, 96, 51, 93, 72, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 g3)))
  have p := AlgCheck.sub_perm ([45, 99, 48, 96, 51, 93, 72, 72] ++ [3, 21, 54, 102, 117, 135]) [45, 117, 54, 72, 21, 93, 102, 72, 3, 51, 99, 135, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C28

namespace G479cCert144C30
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [3, 39, 75, 84, 111, 120] := by
  have g0 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [12, 84, 120, 72] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g2 : AlgStd 144 [66, 138, 12, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g3 : AlgStd 144 [3, 75, 138, 72] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g4 : AlgStd 144 [39, 111, 66, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [12, 84, 120, 72, 3, 75, 138, 72, 39, 111, 66, 72] := (AlgStd.app g1 (AlgStd.app g3 g4))
  have aN : AlgStd 144 [72, 72, 66, 138, 12, 72] := (AlgStd.app g0 g2)
  have p := AlgCheck.sub_perm ([72, 72, 66, 138, 12, 72] ++ [3, 39, 75, 84, 111, 120]) [12, 84, 120, 72, 3, 75, 138, 72, 39, 111, 66, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C30

namespace G479cCert144C31
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [3, 42, 51, 81, 117, 138] := by
  have g0 : AlgStd 144 [42, 102] := AlgStd.pair 144 42 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [51, 93] := AlgStd.pair 144 51 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [69, 75] := AlgStd.pair 144 69 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [3, 75, 138, 72] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [21, 93, 102, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [21, 69, 117, 81, 96, 48] := (AlgStd.twist 7 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [42, 102, 51, 93, 3, 75, 138, 72, 21, 69, 117, 81, 96, 48] := (AlgStd.app g0 (AlgStd.app g2 (AlgStd.app g4 g6)))
  have aN : AlgStd 144 [48, 96, 69, 75, 21, 93, 102, 72] := (AlgStd.app g1 (AlgStd.app g3 g5))
  have p := AlgCheck.sub_perm ([48, 96, 69, 75, 21, 93, 102, 72] ++ [3, 42, 51, 81, 117, 138]) [42, 102, 51, 93, 3, 75, 138, 72, 21, 69, 117, 81, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C31

namespace G479cCert144C34
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [3, 51, 54, 75, 123, 126] := by
  have g0 : AlgStd 144 [6, 138] := AlgStd.pair 144 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [21, 123] := AlgStd.pair 144 21 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [51, 93] := AlgStd.pair 144 51 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [6, 54, 102, 126, 96, 48] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [3, 75, 138, 72] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [21, 93, 102, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [21, 123, 51, 93, 6, 54, 102, 126, 96, 48, 3, 75, 138, 72] := (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g4 g5)))
  have aN : AlgStd 144 [6, 138, 48, 96, 21, 93, 102, 72] := (AlgStd.app g0 (AlgStd.app g2 g6))
  have p := AlgCheck.sub_perm ([6, 138, 48, 96, 21, 93, 102, 72] ++ [3, 51, 54, 75, 123, 126]) [21, 123, 51, 93, 6, 54, 102, 126, 96, 48, 3, 75, 138, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C34

namespace G479cCert144C35
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [3, 51, 54, 81, 117, 126] := by
  have g0 : AlgStd 144 [9, 135] := AlgStd.pair 144 9 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [45, 99] := AlgStd.pair 144 45 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [9, 81, 126, 72] := (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [45, 117, 54, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [3, 51, 99, 135, 96, 48] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [9, 81, 126, 72, 45, 117, 54, 72, 3, 51, 99, 135, 96, 48] := (AlgStd.app g4 (AlgStd.app g5 g6))
  have aN : AlgStd 144 [9, 135, 45, 99, 48, 96, 72, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 g3)))
  have p := AlgCheck.sub_perm ([9, 135, 45, 99, 48, 96, 72, 72] ++ [3, 51, 54, 81, 117, 126]) [9, 81, 126, 72, 45, 117, 54, 72, 3, 51, 99, 135, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C35

namespace G479cCert144C36
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [3, 51, 66, 81, 114, 117] := by
  have g0 : AlgStd 144 [18, 126] := AlgStd.pair 144 18 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [30, 114] := AlgStd.pair 144 30 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [45, 99] := AlgStd.pair 144 45 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [63, 81] := AlgStd.pair 144 63 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [66, 78] := AlgStd.pair 144 66 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [45, 117, 54, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [63, 135, 18, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 144 [30, 126, 78, 54, 48, 96] := (AlgStd.twist 5 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 144 [3, 51, 99, 135, 96, 48] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [18, 126, 30, 114, 63, 81, 66, 78, 45, 117, 54, 72, 3, 51, 99, 135, 96, 48] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g4 (AlgStd.app g5 g8)))))
  have aN : AlgStd 144 [45, 99, 63, 135, 18, 72, 30, 126, 78, 54, 48, 96] := (AlgStd.app g2 (AlgStd.app g6 g7))
  have p := AlgCheck.sub_perm ([45, 99, 63, 135, 18, 72, 30, 126, 78, 54, 48, 96] ++ [3, 51, 66, 81, 114, 117]) [18, 126, 30, 114, 63, 81, 66, 78, 45, 117, 54, 72, 3, 51, 99, 135, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C36

namespace G479cCert144C38
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 20, 24, 116, 132, 136] := by
  have g0 : AlgStd 144 [8, 136] := AlgStd.pair 144 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [28, 116] := AlgStd.pair 144 28 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [52, 92] := AlgStd.pair 144 52 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [56, 88] := AlgStd.pair 144 56 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [8, 56, 104, 120, 96, 48] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [20, 92, 104, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 144 [28, 100, 88, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [8, 136, 24, 120, 28, 116, 56, 88, 20, 92, 104, 72, 4, 52, 100, 132, 96, 48] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g4 (AlgStd.app g6 g8)))))
  have aN : AlgStd 144 [52, 92, 8, 56, 104, 120, 96, 48, 28, 100, 88, 72] := (AlgStd.app g3 (AlgStd.app g5 g7))
  have p := AlgCheck.sub_perm ([52, 92, 8, 56, 104, 120, 96, 48, 28, 100, 88, 72] ++ [4, 20, 24, 116, 132, 136]) [8, 136, 24, 120, 28, 116, 56, 88, 20, 92, 104, 72, 4, 52, 100, 132, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C38

namespace G479cCert144C40
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 20, 42, 114, 116, 136] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [8, 136] := AlgStd.pair 144 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [30, 114] := AlgStd.pair 144 30 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [42, 102] := AlgStd.pair 144 42 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [12, 84, 120, 72] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g7 : AlgStd 144 [8, 56, 104, 120, 96, 48] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g8 : AlgStd 144 [30, 102, 84, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [20, 92, 104, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 144 [44, 116, 56, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g11 : AlgStd 144 [44, 140, 92, 12, 48, 96] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [4, 140, 8, 136, 30, 114, 42, 102, 48, 96, 48, 96, 12, 84, 120, 72, 20, 92, 104, 72, 44, 116, 56, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g4 (AlgStd.app g4 (AlgStd.app g6 (AlgStd.app g9 g10))))))))
  have aN : AlgStd 144 [72, 72, 8, 56, 104, 120, 96, 48, 30, 102, 84, 72, 44, 140, 92, 12, 48, 96] := (AlgStd.app g5 (AlgStd.app g7 (AlgStd.app g8 g11)))
  have p := AlgCheck.sub_perm ([72, 72, 8, 56, 104, 120, 96, 48, 30, 102, 84, 72, 44, 140, 92, 12, 48, 96] ++ [4, 20, 42, 114, 116, 136]) [4, 140, 8, 136, 30, 114, 42, 102, 48, 96, 48, 96, 12, 84, 120, 72, 20, 92, 104, 72, 44, 116, 56, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C40

namespace G479cCert144C42
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 20, 48, 112, 116, 132] := by
  have g0 : AlgStd 144 [20, 124] := AlgStd.pair 144 20 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [28, 116] := AlgStd.pair 144 28 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [16, 64, 112, 96, 96, 48] := (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g4 : AlgStd 144 [40, 112, 64, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [88, 16, 112, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [28, 100, 88, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 144 [52, 124, 40, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [20, 124, 28, 116, 48, 96, 40, 112, 64, 72, 88, 16, 112, 72, 4, 52, 100, 132, 96, 48] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g4 (AlgStd.app g5 g8)))))
  have aN : AlgStd 144 [16, 64, 112, 96, 96, 48, 28, 100, 88, 72, 52, 124, 40, 72] := (AlgStd.app g3 (AlgStd.app g6 g7))
  have p := AlgCheck.sub_perm ([16, 64, 112, 96, 96, 48, 28, 100, 88, 72, 52, 124, 40, 72] ++ [4, 20, 48, 112, 116, 132]) [20, 124, 28, 116, 48, 96, 40, 112, 64, 72, 88, 16, 112, 72, 4, 52, 100, 132, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C42

namespace G479cCert144C44
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 20, 56, 104, 116, 132] := by
  have g0 : AlgStd 144 [28, 116] := AlgStd.pair 144 28 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [52, 92] := AlgStd.pair 144 52 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [56, 88] := AlgStd.pair 144 56 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [20, 92, 104, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [28, 100, 88, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [28, 116, 56, 88, 20, 92, 104, 72, 4, 52, 100, 132, 96, 48] := (AlgStd.app g0 (AlgStd.app g3 (AlgStd.app g4 g6)))
  have aN : AlgStd 144 [48, 96, 52, 92, 28, 100, 88, 72] := (AlgStd.app g1 (AlgStd.app g2 g5))
  have p := AlgCheck.sub_perm ([48, 96, 52, 92, 28, 100, 88, 72] ++ [4, 20, 56, 104, 116, 132]) [28, 116, 56, 88, 20, 92, 104, 72, 4, 52, 100, 132, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C44

namespace G479cCert144C46
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 28, 76, 100, 104, 120] := by
  have g0 : AlgStd 144 [8, 136] := AlgStd.pair 144 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [32, 112] := AlgStd.pair 144 32 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [40, 104] := AlgStd.pair 144 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [24, 96, 96, 72] := (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [16, 64, 112, 96, 96, 48] := (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g7 : AlgStd 144 [80, 32, 128, 48, 48, 96] := (AlgStd.twist 5 rfl (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 144 [8, 80, 128, 72] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g9 : AlgStd 144 [40, 112, 64, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 144 [88, 16, 112, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g11 : AlgStd 144 [4, 76, 136, 72] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g12 : AlgStd 144 [28, 100, 88, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [24, 120, 32, 112, 40, 104, 48, 96, 16, 64, 112, 96, 96, 48, 8, 80, 128, 72, 4, 76, 136, 72, 28, 100, 88, 72] := (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g4 (AlgStd.app g6 (AlgStd.app g8 (AlgStd.app g11 g12)))))))
  have aN : AlgStd 144 [8, 136, 24, 96, 96, 72, 80, 32, 128, 48, 48, 96, 40, 112, 64, 72, 88, 16, 112, 72] := (AlgStd.app g0 (AlgStd.app g5 (AlgStd.app g7 (AlgStd.app g9 g10))))
  have p := AlgCheck.sub_perm ([8, 136, 24, 96, 96, 72, 80, 32, 128, 48, 48, 96, 40, 112, 64, 72, 88, 16, 112, 72] ++ [4, 28, 76, 100, 104, 120]) [24, 120, 32, 112, 40, 104, 48, 96, 16, 64, 112, 96, 96, 48, 8, 80, 128, 72, 4, 76, 136, 72, 28, 100, 88, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C46

namespace G479cCert144C47
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 56, 60, 76, 104, 132] := by
  have g0 : AlgStd 144 [40, 104] := AlgStd.pair 144 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [64, 80] := AlgStd.pair 144 64 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [24, 96, 96, 72] := (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g4 : AlgStd 144 [16, 64, 112, 96, 96, 48] := (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g5 : AlgStd 144 [80, 32, 128, 48, 48, 96] := (AlgStd.twist 5 rfl (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 144 [40, 112, 64, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 144 [56, 128, 32, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [136, 64, 16, 72] := (AlgStd.twist 17 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 144 [4, 76, 136, 72] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [40, 104, 48, 96, 64, 80, 16, 64, 112, 96, 96, 48, 60, 132, 24, 72, 56, 128, 32, 72, 4, 76, 136, 72] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g4 (AlgStd.app g6 (AlgStd.app g8 g10))))))
  have aN : AlgStd 144 [24, 96, 96, 72, 80, 32, 128, 48, 48, 96, 40, 112, 64, 72, 136, 64, 16, 72] := (AlgStd.app g3 (AlgStd.app g5 (AlgStd.app g7 g9)))
  have p := AlgCheck.sub_perm ([24, 96, 96, 72, 80, 32, 128, 48, 48, 96, 40, 112, 64, 72, 136, 64, 16, 72] ++ [4, 56, 60, 76, 104, 132]) [40, 104, 48, 96, 64, 80, 16, 64, 112, 96, 96, 48, 60, 132, 24, 72, 56, 128, 32, 72, 4, 76, 136, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C47

namespace G479cCert144C48
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [6, 27, 63, 99, 102, 135] := by
  have g0 : AlgStd 144 [18, 126] := AlgStd.pair 144 18 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [27, 117] := AlgStd.pair 144 27 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [45, 99] := AlgStd.pair 144 45 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [45, 117, 54, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [63, 135, 18, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [6, 54, 102, 126, 96, 48] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [27, 117, 45, 99, 63, 135, 18, 72, 6, 54, 102, 126, 96, 48] := (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g5 g6)))
  have aN : AlgStd 144 [18, 126, 48, 96, 45, 117, 54, 72] := (AlgStd.app g0 (AlgStd.app g3 g4))
  have p := AlgCheck.sub_perm ([18, 126, 48, 96, 45, 117, 54, 72] ++ [6, 27, 63, 99, 102, 135]) [27, 117, 45, 99, 63, 135, 18, 72, 6, 54, 102, 126, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert144C48

#print axioms G479cCert144C0.mem
#print axioms G479cCert144C1.mem
#print axioms G479cCert144C2.mem
#print axioms G479cCert144C3.mem
#print axioms G479cCert144C4.mem
#print axioms G479cCert144C5.mem
#print axioms G479cCert144C6.mem
#print axioms G479cCert144C7.mem
#print axioms G479cCert144C9.mem
#print axioms G479cCert144C10.mem
#print axioms G479cCert144C12.mem
#print axioms G479cCert144C15.mem
#print axioms G479cCert144C16.mem
#print axioms G479cCert144C18.mem
#print axioms G479cCert144C19.mem
#print axioms G479cCert144C20.mem
#print axioms G479cCert144C21.mem
#print axioms G479cCert144C22.mem
#print axioms G479cCert144C23.mem
#print axioms G479cCert144C25.mem
#print axioms G479cCert144C27.mem
#print axioms G479cCert144C28.mem
#print axioms G479cCert144C30.mem
#print axioms G479cCert144C31.mem
#print axioms G479cCert144C34.mem
#print axioms G479cCert144C35.mem
#print axioms G479cCert144C36.mem
#print axioms G479cCert144C38.mem
#print axioms G479cCert144C40.mem
#print axioms G479cCert144C42.mem
#print axioms G479cCert144C44.mem
#print axioms G479cCert144C46.mem
#print axioms G479cCert144C47.mem
#print axioms G479cCert144C48.mem
