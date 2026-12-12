/-
  hodge/G479cDbl144.lean — T41 (Open.Hodge.G479c): unit-orbit representatives of degree 144 (indices 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 in reps144 of
  stmt/Hodge) lie in AlgStd.AlgStd, by integer certificates over pairs and Hasse–Davenport tuples (with pullbacks
  and unit twists; ξ₁₂ lifts when 12 ∣ m) — tools/stdcert_many.py, tools/std_lean_many.py.
  Lean 4 core plus hodge/AlgStd, hodge/AlgCheck (sub_perm), hodge/AlgLat (app_nil).
-/
import hodge.AlgStd
import hodge.AlgLat

namespace G479cDbl144C0
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [1, 50, 73, 96, 98, 114, 1, 50, 73, 96, 98, 114] := by
  have g0 : AlgStd 144 [2, 142] := AlgStd.pair 144 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [6, 138] := AlgStd.pair 144 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [30, 114] := AlgStd.pair 144 30 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [18, 90, 108, 72] := (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g6 : AlgStd 144 [126, 54, 36, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 144 [30, 102, 84, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 144 [42, 114, 60, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [6, 54, 102, 126, 96, 48] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g10 : AlgStd 144 [42, 90, 138, 18, 96, 48] := (AlgStd.twist 7 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g11 : AlgStd 144 [2, 50, 98, 138, 96, 48] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g12 : AlgStd 144 [1, 73, 142, 72] := (AlgStd.hd 144 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have g13 : AlgStd 144 [60, 48, 108] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) AlgStd.xi12))
  have g14 : AlgStd 144 [84, 96, 36] := (AlgStd.twist 7 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) AlgStd.xi12))
  have aP : AlgStd 144 [30, 114, 18, 90, 108, 72, 42, 114, 60, 72, 6, 54, 102, 126, 96, 48, 2, 50, 98, 138, 96, 48, 2, 50, 98, 138, 96, 48, 1, 73, 142, 72, 1, 73, 142, 72, 84, 96, 36] := (AlgStd.app g2 (AlgStd.app g5 (AlgStd.app g8 (AlgStd.app g9 (AlgStd.app g11 (AlgStd.app g11 (AlgStd.app g12 (AlgStd.app g12 g14))))))))
  have aN : AlgStd 144 [2, 142, 2, 142, 6, 138, 48, 96, 72, 72, 126, 54, 36, 72, 30, 102, 84, 72, 42, 90, 138, 18, 96, 48, 60, 48, 108] := (AlgStd.app g0 (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g4 (AlgStd.app g6 (AlgStd.app g7 (AlgStd.app g10 g13))))))))
  have p := AlgCheck.sub_perm ([2, 142, 2, 142, 6, 138, 48, 96, 72, 72, 126, 54, 36, 72, 30, 102, 84, 72, 42, 90, 138, 18, 96, 48, 60, 48, 108] ++ [1, 50, 73, 96, 98, 114, 1, 50, 73, 96, 98, 114]) [30, 114, 18, 90, 108, 72, 42, 114, 60, 72, 6, 54, 102, 126, 96, 48, 2, 50, 98, 138, 96, 48, 2, 50, 98, 138, 96, 48, 1, 73, 142, 72, 1, 73, 142, 72, 84, 96, 36] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C0

namespace G479cDbl144C1
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 20, 50, 114, 118, 128, 2, 20, 50, 114, 118, 128] := by
  have g0 : AlgStd 144 [6, 138] := AlgStd.pair 144 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [16, 128] := AlgStd.pair 144 16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [26, 118] := AlgStd.pair 144 26 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [30, 114] := AlgStd.pair 144 30 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [36, 108] := AlgStd.pair 144 36 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [40, 104] := AlgStd.pair 144 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [42, 102] := AlgStd.pair 144 42 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g7 : AlgStd 144 [18, 90, 108, 72] := (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g8 : AlgStd 144 [126, 54, 36, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [16, 64, 112, 96, 96, 48] := (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g10 : AlgStd 144 [40, 112, 64, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g11 : AlgStd 144 [30, 102, 84, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 144 [6, 54, 102, 126, 96, 48] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g13 : AlgStd 144 [42, 90, 138, 18, 96, 48] := (AlgStd.twist 7 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g14 : AlgStd 144 [20, 92, 104, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g15 : AlgStd 144 [26, 98, 92, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g16 : AlgStd 144 [2, 50, 98, 138, 96, 48] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g17 : AlgStd 144 [84, 96, 36] := (AlgStd.twist 7 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) AlgStd.xi12))
  have aP : AlgStd 144 [16, 128, 16, 128, 26, 118, 26, 118, 30, 114, 30, 114, 42, 102, 18, 90, 108, 72, 40, 112, 64, 72, 40, 112, 64, 72, 6, 54, 102, 126, 96, 48, 20, 92, 104, 72, 20, 92, 104, 72, 2, 50, 98, 138, 96, 48, 2, 50, 98, 138, 96, 48, 84, 96, 36, 84, 96, 36] := (AlgStd.app g1 (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g3 (AlgStd.app g6 (AlgStd.app g7 (AlgStd.app g10 (AlgStd.app g10 (AlgStd.app g12 (AlgStd.app g14 (AlgStd.app g14 (AlgStd.app g16 (AlgStd.app g16 (AlgStd.app g17 g17))))))))))))))))
  have aN : AlgStd 144 [6, 138, 36, 108, 40, 104, 40, 104, 126, 54, 36, 72, 16, 64, 112, 96, 96, 48, 16, 64, 112, 96, 96, 48, 30, 102, 84, 72, 30, 102, 84, 72, 42, 90, 138, 18, 96, 48, 26, 98, 92, 72, 26, 98, 92, 72] := (AlgStd.app g0 (AlgStd.app g4 (AlgStd.app g5 (AlgStd.app g5 (AlgStd.app g8 (AlgStd.app g9 (AlgStd.app g9 (AlgStd.app g11 (AlgStd.app g11 (AlgStd.app g13 (AlgStd.app g15 g15)))))))))))
  have p := AlgCheck.sub_perm ([6, 138, 36, 108, 40, 104, 40, 104, 126, 54, 36, 72, 16, 64, 112, 96, 96, 48, 16, 64, 112, 96, 96, 48, 30, 102, 84, 72, 30, 102, 84, 72, 42, 90, 138, 18, 96, 48, 26, 98, 92, 72, 26, 98, 92, 72] ++ [2, 20, 50, 114, 118, 128, 2, 20, 50, 114, 118, 128]) [16, 128, 16, 128, 26, 118, 26, 118, 30, 114, 30, 114, 42, 102, 18, 90, 108, 72, 40, 112, 64, 72, 40, 112, 64, 72, 6, 54, 102, 126, 96, 48, 20, 92, 104, 72, 20, 92, 104, 72, 2, 50, 98, 138, 96, 48, 2, 50, 98, 138, 96, 48, 84, 96, 36, 84, 96, 36] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C1

namespace G479cDbl144C2
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 20, 74, 100, 108, 128, 2, 20, 74, 100, 108, 128] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [12, 132] := AlgStd.pair 144 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [16, 128] := AlgStd.pair 144 16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [20, 124] := AlgStd.pair 144 20 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [120, 48, 48, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 144 [16, 64, 112, 96, 96, 48] := (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g8 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g10 : AlgStd 144 [40, 112, 64, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g11 : AlgStd 144 [52, 124, 40, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g13 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [16, 128, 16, 128, 20, 124, 20, 124, 24, 120, 48, 96, 12, 60, 108, 108, 96, 48, 40, 112, 64, 72, 40, 112, 64, 72, 4, 52, 100, 132, 96, 48, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72, 2, 74, 140, 72] := (AlgStd.app g2 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g3 (AlgStd.app g4 (AlgStd.app g5 (AlgStd.app g9 (AlgStd.app g10 (AlgStd.app g10 (AlgStd.app g12 (AlgStd.app g12 (AlgStd.app g13 g13))))))))))))
  have aN : AlgStd 144 [4, 140, 4, 140, 12, 132, 120, 48, 48, 72, 16, 64, 112, 96, 96, 48, 16, 64, 112, 96, 96, 48, 60, 132, 24, 72, 52, 124, 40, 72, 52, 124, 40, 72] := (AlgStd.app g0 (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g6 (AlgStd.app g7 (AlgStd.app g7 (AlgStd.app g8 (AlgStd.app g11 g11))))))))
  have p := AlgCheck.sub_perm ([4, 140, 4, 140, 12, 132, 120, 48, 48, 72, 16, 64, 112, 96, 96, 48, 16, 64, 112, 96, 96, 48, 60, 132, 24, 72, 52, 124, 40, 72, 52, 124, 40, 72] ++ [2, 20, 74, 100, 108, 128, 2, 20, 74, 100, 108, 128]) [16, 128, 16, 128, 20, 124, 20, 124, 24, 120, 48, 96, 12, 60, 108, 108, 96, 48, 40, 112, 64, 72, 40, 112, 64, 72, 4, 52, 100, 132, 96, 48, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72, 2, 74, 140, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C2

namespace G479cDbl144C3
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 20, 74, 108, 112, 116, 2, 20, 74, 108, 112, 116] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [8, 136] := AlgStd.pair 144 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [20, 124] := AlgStd.pair 144 20 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [28, 116] := AlgStd.pair 144 28 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g8 : AlgStd 144 [40, 112, 64, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [88, 16, 112, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 144 [136, 64, 16, 72] := (AlgStd.twist 17 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g11 : AlgStd 144 [8, 56, 104, 120, 96, 48] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g12 : AlgStd 144 [20, 92, 104, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g13 : AlgStd 144 [28, 100, 88, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g14 : AlgStd 144 [44, 116, 56, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g15 : AlgStd 144 [52, 124, 40, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g16 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g17 : AlgStd 144 [44, 140, 92, 12, 48, 96] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g18 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [8, 136, 20, 124, 24, 120, 28, 116, 12, 60, 108, 108, 96, 48, 40, 112, 64, 72, 88, 16, 112, 72, 20, 92, 104, 72, 44, 116, 56, 72, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72, 2, 74, 140, 72] := (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g4 (AlgStd.app g7 (AlgStd.app g8 (AlgStd.app g9 (AlgStd.app g12 (AlgStd.app g14 (AlgStd.app g16 (AlgStd.app g18 g18)))))))))))
  have aN : AlgStd 144 [4, 140, 72, 72, 60, 132, 24, 72, 136, 64, 16, 72, 8, 56, 104, 120, 96, 48, 28, 100, 88, 72, 52, 124, 40, 72, 44, 140, 92, 12, 48, 96] := (AlgStd.app g0 (AlgStd.app g5 (AlgStd.app g6 (AlgStd.app g10 (AlgStd.app g11 (AlgStd.app g13 (AlgStd.app g15 g17)))))))
  have p := AlgCheck.sub_perm ([4, 140, 72, 72, 60, 132, 24, 72, 136, 64, 16, 72, 8, 56, 104, 120, 96, 48, 28, 100, 88, 72, 52, 124, 40, 72, 44, 140, 92, 12, 48, 96] ++ [2, 20, 74, 108, 112, 116, 2, 20, 74, 108, 112, 116]) [8, 136, 20, 124, 24, 120, 28, 116, 12, 60, 108, 108, 96, 48, 40, 112, 64, 72, 88, 16, 112, 72, 20, 92, 104, 72, 44, 116, 56, 72, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72, 2, 74, 140, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C3

namespace G479cDbl144C4
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 22, 48, 102, 118, 140, 2, 22, 48, 102, 118, 140] := by
  have g0 : AlgStd 144 [18, 126] := AlgStd.pair 144 18 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [22, 122] := AlgStd.pair 144 22 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [26, 118] := AlgStd.pair 144 26 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [42, 102] := AlgStd.pair 144 42 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [54, 90] := AlgStd.pair 144 54 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [70, 74] := AlgStd.pair 144 70 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [24, 96, 96, 72] := (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g7 : AlgStd 144 [18, 90, 108, 72] := (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g8 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g10 : AlgStd 144 [6, 78, 132, 72] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g11 : AlgStd 144 [6, 54, 102, 126, 96, 48] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g12 : AlgStd 144 [42, 90, 138, 18, 96, 48] := (AlgStd.twist 7 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g13 : AlgStd 144 [44, 140, 92, 12, 48, 96] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g14 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g15 : AlgStd 144 [26, 98, 92, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g16 : AlgStd 144 [50, 122, 44, 72] := (AlgStd.twist 25 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g17 : AlgStd 144 [2, 50, 98, 138, 96, 48] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g18 : AlgStd 144 [22, 118, 70, 78, 48, 96] := (AlgStd.twist 11 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [22, 122, 26, 118, 42, 102, 18, 90, 108, 72, 18, 90, 108, 72, 60, 132, 24, 72, 6, 54, 102, 126, 96, 48, 44, 140, 92, 12, 48, 96, 2, 74, 140, 72, 2, 50, 98, 138, 96, 48, 22, 118, 70, 78, 48, 96] := (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g7 (AlgStd.app g7 (AlgStd.app g8 (AlgStd.app g11 (AlgStd.app g13 (AlgStd.app g14 (AlgStd.app g17 g18))))))))))
  have aN : AlgStd 144 [18, 126, 54, 90, 70, 74, 24, 96, 96, 72, 12, 60, 108, 108, 96, 48, 6, 78, 132, 72, 42, 90, 138, 18, 96, 48, 26, 98, 92, 72, 50, 122, 44, 72] := (AlgStd.app g0 (AlgStd.app g4 (AlgStd.app g5 (AlgStd.app g6 (AlgStd.app g9 (AlgStd.app g10 (AlgStd.app g12 (AlgStd.app g15 g16))))))))
  have p := AlgCheck.sub_perm ([18, 126, 54, 90, 70, 74, 24, 96, 96, 72, 12, 60, 108, 108, 96, 48, 6, 78, 132, 72, 42, 90, 138, 18, 96, 48, 26, 98, 92, 72, 50, 122, 44, 72] ++ [2, 22, 48, 102, 118, 140, 2, 22, 48, 102, 118, 140]) [22, 122, 26, 118, 42, 102, 18, 90, 108, 72, 18, 90, 108, 72, 60, 132, 24, 72, 6, 54, 102, 126, 96, 48, 44, 140, 92, 12, 48, 96, 2, 74, 140, 72, 2, 50, 98, 138, 96, 48, 22, 118, 70, 78, 48, 96] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C4

namespace G479cDbl144C5
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 52, 74, 80, 108, 116, 2, 52, 74, 80, 108, 116] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [28, 116] := AlgStd.pair 144 28 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [52, 92] := AlgStd.pair 144 52 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [64, 80] := AlgStd.pair 144 64 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [120, 48, 48, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [16, 64, 112, 96, 96, 48] := (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g7 : AlgStd 144 [80, 32, 128, 48, 48, 96] := (AlgStd.twist 5 rfl (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g10 : AlgStd 144 [56, 128, 32, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g11 : AlgStd 144 [88, 16, 112, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 144 [28, 100, 88, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g13 : AlgStd 144 [44, 116, 56, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g14 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g15 : AlgStd 144 [44, 140, 92, 12, 48, 96] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g16 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [24, 120, 28, 116, 52, 92, 64, 80, 80, 32, 128, 48, 48, 96, 12, 60, 108, 108, 96, 48, 88, 16, 112, 72, 44, 116, 56, 72, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72, 2, 74, 140, 72] := (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g4 (AlgStd.app g7 (AlgStd.app g9 (AlgStd.app g11 (AlgStd.app g13 (AlgStd.app g14 (AlgStd.app g16 g16))))))))))
  have aN : AlgStd 144 [4, 140, 120, 48, 48, 72, 16, 64, 112, 96, 96, 48, 60, 132, 24, 72, 56, 128, 32, 72, 28, 100, 88, 72, 44, 140, 92, 12, 48, 96] := (AlgStd.app g0 (AlgStd.app g5 (AlgStd.app g6 (AlgStd.app g8 (AlgStd.app g10 (AlgStd.app g12 g15))))))
  have p := AlgCheck.sub_perm ([4, 140, 120, 48, 48, 72, 16, 64, 112, 96, 96, 48, 60, 132, 24, 72, 56, 128, 32, 72, 28, 100, 88, 72, 44, 140, 92, 12, 48, 96] ++ [2, 52, 74, 80, 108, 116, 2, 52, 74, 80, 108, 116]) [24, 120, 28, 116, 52, 92, 64, 80, 80, 32, 128, 48, 48, 96, 12, 60, 108, 108, 96, 48, 88, 16, 112, 72, 44, 116, 56, 72, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72, 2, 74, 140, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C5

namespace G479cDbl144C6
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [2, 52, 74, 96, 100, 108, 2, 52, 74, 96, 100, 108] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [12, 132] := AlgStd.pair 144 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [120, 48, 48, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g7 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g8 : AlgStd 144 [2, 74, 140, 72] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 72 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [24, 120, 12, 60, 108, 108, 96, 48, 4, 52, 100, 132, 96, 48, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72, 2, 74, 140, 72] := (AlgStd.app g2 (AlgStd.app g6 (AlgStd.app g7 (AlgStd.app g7 (AlgStd.app g8 g8)))))
  have aN : AlgStd 144 [4, 140, 4, 140, 12, 132, 48, 96, 120, 48, 48, 72, 60, 132, 24, 72] := (AlgStd.app g0 (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g4 g5)))))
  have p := AlgCheck.sub_perm ([4, 140, 4, 140, 12, 132, 48, 96, 120, 48, 48, 72, 60, 132, 24, 72] ++ [2, 52, 74, 96, 100, 108, 2, 52, 74, 96, 100, 108]) [24, 120, 12, 60, 108, 108, 96, 48, 4, 52, 100, 132, 96, 48, 4, 52, 100, 132, 96, 48, 2, 74, 140, 72, 2, 74, 140, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C6

namespace G479cDbl144C7
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [3, 32, 57, 75, 129, 136, 3, 32, 57, 75, 129, 136] := by
  have g0 : AlgStd 144 [6, 138] := AlgStd.pair 144 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [8, 136] := AlgStd.pair 144 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [15, 129] := AlgStd.pair 144 15 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [32, 112] := AlgStd.pair 144 32 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [36, 108] := AlgStd.pair 144 36 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [42, 102] := AlgStd.pair 144 42 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g7 : AlgStd 144 [57, 87] := AlgStd.pair 144 57 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g8 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g9 : AlgStd 144 [120, 48, 48, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 144 [16, 64, 112, 96, 96, 48] := (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g11 : AlgStd 144 [80, 32, 128, 48, 48, 96] := (AlgStd.twist 5 rfl (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 144 [8, 80, 128, 72] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g13 : AlgStd 144 [136, 64, 16, 72] := (AlgStd.twist 17 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g14 : AlgStd 144 [6, 54, 102, 126, 96, 48] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g15 : AlgStd 144 [30, 126, 78, 54, 48, 96] := (AlgStd.twist 5 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g16 : AlgStd 144 [6, 42, 78, 114, 120, 108, 72, 36] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 4 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g17 : AlgStd 144 [3, 75, 138, 72] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g18 : AlgStd 144 [15, 87, 114, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g19 : AlgStd 144 [57, 129, 30, 72] := (AlgStd.twist 19 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [8, 136, 15, 129, 32, 112, 48, 96, 57, 87, 80, 32, 128, 48, 48, 96, 136, 64, 16, 72, 6, 54, 102, 126, 96, 48, 6, 42, 78, 114, 120, 108, 72, 36, 3, 75, 138, 72, 3, 75, 138, 72, 57, 129, 30, 72] := (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g6 (AlgStd.app g7 (AlgStd.app g11 (AlgStd.app g13 (AlgStd.app g14 (AlgStd.app g16 (AlgStd.app g17 (AlgStd.app g17 g19)))))))))))
  have aN : AlgStd 144 [6, 138, 6, 138, 36, 108, 42, 102, 72, 72, 120, 48, 48, 72, 16, 64, 112, 96, 96, 48, 8, 80, 128, 72, 30, 126, 78, 54, 48, 96, 15, 87, 114, 72] := (AlgStd.app g0 (AlgStd.app g0 (AlgStd.app g4 (AlgStd.app g5 (AlgStd.app g8 (AlgStd.app g9 (AlgStd.app g10 (AlgStd.app g12 (AlgStd.app g15 g18)))))))))
  have p := AlgCheck.sub_perm ([6, 138, 6, 138, 36, 108, 42, 102, 72, 72, 120, 48, 48, 72, 16, 64, 112, 96, 96, 48, 8, 80, 128, 72, 30, 126, 78, 54, 48, 96, 15, 87, 114, 72] ++ [3, 32, 57, 75, 129, 136, 3, 32, 57, 75, 129, 136]) [8, 136, 15, 129, 32, 112, 48, 96, 57, 87, 80, 32, 128, 48, 48, 96, 136, 64, 16, 72, 6, 54, 102, 126, 96, 48, 6, 42, 78, 114, 120, 108, 72, 36, 3, 75, 138, 72, 3, 75, 138, 72, 57, 129, 30, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C7

namespace G479cDbl144C8
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [3, 48, 51, 81, 117, 132, 3, 48, 51, 81, 117, 132] := by
  have g0 : AlgStd 144 [9, 135] := AlgStd.pair 144 9 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [12, 132] := AlgStd.pair 144 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [18, 126] := AlgStd.pair 144 18 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [27, 117] := AlgStd.pair 144 27 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [45, 99] := AlgStd.pair 144 45 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g7 : AlgStd 144 [54, 90] := AlgStd.pair 144 54 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g8 : AlgStd 144 [63, 81] := AlgStd.pair 144 63 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g9 : AlgStd 144 [120, 48, 48, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 144 [126, 54, 36, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g11 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g13 : AlgStd 144 [63, 135, 18, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g14 : AlgStd 144 [99, 27, 90, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g15 : AlgStd 144 [9, 45, 81, 117, 108, 108, 72, 36] := (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 4 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g16 : AlgStd 144 [3, 51, 99, 135, 96, 48] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [12, 132, 18, 126, 27, 117, 54, 90, 63, 81, 120, 48, 48, 72, 60, 132, 24, 72, 9, 45, 81, 117, 108, 108, 72, 36, 3, 51, 99, 135, 96, 48, 3, 51, 99, 135, 96, 48] := (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g4 (AlgStd.app g7 (AlgStd.app g8 (AlgStd.app g9 (AlgStd.app g11 (AlgStd.app g15 (AlgStd.app g16 g16)))))))))
  have aN : AlgStd 144 [9, 135, 24, 120, 45, 99, 48, 96, 126, 54, 36, 72, 12, 60, 108, 108, 96, 48, 63, 135, 18, 72, 99, 27, 90, 72] := (AlgStd.app g0 (AlgStd.app g3 (AlgStd.app g5 (AlgStd.app g6 (AlgStd.app g10 (AlgStd.app g12 (AlgStd.app g13 g14)))))))
  have p := AlgCheck.sub_perm ([9, 135, 24, 120, 45, 99, 48, 96, 126, 54, 36, 72, 12, 60, 108, 108, 96, 48, 63, 135, 18, 72, 99, 27, 90, 72] ++ [3, 48, 51, 81, 117, 132, 3, 48, 51, 81, 117, 132]) [12, 132, 18, 126, 27, 117, 54, 90, 63, 81, 120, 48, 48, 72, 60, 132, 24, 72, 9, 45, 81, 117, 108, 108, 72, 36, 3, 51, 99, 135, 96, 48, 3, 51, 99, 135, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C8

namespace G479cDbl144C9
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [3, 48, 57, 75, 120, 129, 3, 48, 57, 75, 120, 129] := by
  have g0 : AlgStd 144 [6, 138] := AlgStd.pair 144 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [15, 129] := AlgStd.pair 144 15 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [36, 108] := AlgStd.pair 144 36 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [42, 102] := AlgStd.pair 144 42 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [57, 87] := AlgStd.pair 144 57 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [120, 48, 48, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 144 [6, 54, 102, 126, 96, 48] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g8 : AlgStd 144 [30, 126, 78, 54, 48, 96] := (AlgStd.twist 5 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [6, 42, 78, 114, 120, 108, 72, 36] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 4 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g10 : AlgStd 144 [3, 75, 138, 72] := (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g11 : AlgStd 144 [15, 87, 114, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 144 [57, 129, 30, 72] := (AlgStd.twist 19 rfl (AlgStd.scale 3 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [15, 129, 57, 87, 120, 48, 48, 72, 6, 54, 102, 126, 96, 48, 6, 42, 78, 114, 120, 108, 72, 36, 3, 75, 138, 72, 3, 75, 138, 72, 57, 129, 30, 72] := (AlgStd.app g1 (AlgStd.app g4 (AlgStd.app g6 (AlgStd.app g7 (AlgStd.app g9 (AlgStd.app g10 (AlgStd.app g10 g12)))))))
  have aN : AlgStd 144 [6, 138, 6, 138, 36, 108, 42, 102, 72, 72, 72, 72, 30, 126, 78, 54, 48, 96, 15, 87, 114, 72] := (AlgStd.app g0 (AlgStd.app g0 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g5 (AlgStd.app g5 (AlgStd.app g8 g11)))))))
  have p := AlgCheck.sub_perm ([6, 138, 6, 138, 36, 108, 42, 102, 72, 72, 72, 72, 30, 126, 78, 54, 48, 96, 15, 87, 114, 72] ++ [3, 48, 57, 75, 120, 129, 3, 48, 57, 75, 120, 129]) [15, 129, 57, 87, 120, 48, 48, 72, 6, 54, 102, 126, 96, 48, 6, 42, 78, 114, 120, 108, 72, 36, 3, 75, 138, 72, 3, 75, 138, 72, 57, 129, 30, 72] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C9

namespace G479cDbl144C10
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 16, 52, 108, 116, 136, 4, 16, 52, 108, 116, 136] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [8, 136] := AlgStd.pair 144 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [28, 116] := AlgStd.pair 144 28 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [40, 104] := AlgStd.pair 144 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [52, 92] := AlgStd.pair 144 52 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g8 : AlgStd 144 [40, 112, 64, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [88, 16, 112, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 144 [136, 64, 16, 72] := (AlgStd.twist 17 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g11 : AlgStd 144 [8, 56, 104, 120, 96, 48] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g12 : AlgStd 144 [28, 100, 88, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g13 : AlgStd 144 [44, 116, 56, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g14 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g15 : AlgStd 144 [44, 140, 92, 12, 48, 96] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [4, 140, 8, 136, 24, 120, 28, 116, 40, 104, 52, 92, 12, 60, 108, 108, 96, 48, 88, 16, 112, 72, 136, 64, 16, 72, 44, 116, 56, 72, 4, 52, 100, 132, 96, 48] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g4 (AlgStd.app g5 (AlgStd.app g7 (AlgStd.app g9 (AlgStd.app g10 (AlgStd.app g13 g14))))))))))
  have aN : AlgStd 144 [60, 132, 24, 72, 40, 112, 64, 72, 8, 56, 104, 120, 96, 48, 28, 100, 88, 72, 44, 140, 92, 12, 48, 96] := (AlgStd.app g6 (AlgStd.app g8 (AlgStd.app g11 (AlgStd.app g12 g15))))
  have p := AlgCheck.sub_perm ([60, 132, 24, 72, 40, 112, 64, 72, 8, 56, 104, 120, 96, 48, 28, 100, 88, 72, 44, 140, 92, 12, 48, 96] ++ [4, 16, 52, 108, 116, 136, 4, 16, 52, 108, 116, 136]) [4, 140, 8, 136, 24, 120, 28, 116, 40, 104, 52, 92, 12, 60, 108, 108, 96, 48, 88, 16, 112, 72, 136, 64, 16, 72, 44, 116, 56, 72, 4, 52, 100, 132, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C10

namespace G479cDbl144C11
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 20, 42, 100, 128, 138, 4, 20, 42, 100, 128, 138] := by
  have g0 : AlgStd 144 [4, 140] := AlgStd.pair 144 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [20, 124] := AlgStd.pair 144 20 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [32, 112] := AlgStd.pair 144 32 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [44, 100] := AlgStd.pair 144 44 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [64, 80] := AlgStd.pair 144 64 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g7 : AlgStd 144 [18, 90, 108, 72] := (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g8 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g10 : AlgStd 144 [8, 80, 128, 72] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g11 : AlgStd 144 [40, 112, 64, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 144 [56, 128, 32, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g13 : AlgStd 144 [8, 56, 104, 120, 96, 48] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g14 : AlgStd 144 [42, 90, 138, 18, 96, 48] := (AlgStd.twist 7 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g15 : AlgStd 144 [20, 92, 104, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g16 : AlgStd 144 [52, 124, 40, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g17 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g18 : AlgStd 144 [44, 140, 92, 12, 48, 96] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [4, 140, 20, 124, 24, 120, 44, 100, 12, 60, 108, 108, 96, 48, 8, 80, 128, 72, 40, 112, 64, 72, 56, 128, 32, 72, 42, 90, 138, 18, 96, 48, 42, 90, 138, 18, 96, 48, 20, 92, 104, 72, 4, 52, 100, 132, 96, 48] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g4 (AlgStd.app g9 (AlgStd.app g10 (AlgStd.app g11 (AlgStd.app g12 (AlgStd.app g14 (AlgStd.app g14 (AlgStd.app g15 g17)))))))))))
  have aN : AlgStd 144 [32, 112, 48, 96, 48, 96, 64, 80, 18, 90, 108, 72, 18, 90, 108, 72, 60, 132, 24, 72, 8, 56, 104, 120, 96, 48, 52, 124, 40, 72, 44, 140, 92, 12, 48, 96] := (AlgStd.app g3 (AlgStd.app g5 (AlgStd.app g5 (AlgStd.app g6 (AlgStd.app g7 (AlgStd.app g7 (AlgStd.app g8 (AlgStd.app g13 (AlgStd.app g16 g18)))))))))
  have p := AlgCheck.sub_perm ([32, 112, 48, 96, 48, 96, 64, 80, 18, 90, 108, 72, 18, 90, 108, 72, 60, 132, 24, 72, 8, 56, 104, 120, 96, 48, 52, 124, 40, 72, 44, 140, 92, 12, 48, 96] ++ [4, 20, 42, 100, 128, 138, 4, 20, 42, 100, 128, 138]) [4, 140, 20, 124, 24, 120, 44, 100, 12, 60, 108, 108, 96, 48, 8, 80, 128, 72, 40, 112, 64, 72, 56, 128, 32, 72, 42, 90, 138, 18, 96, 48, 42, 90, 138, 18, 96, 48, 20, 92, 104, 72, 4, 52, 100, 132, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C11

namespace G479cDbl144C12
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 20, 48, 108, 116, 136, 4, 20, 48, 108, 116, 136] := by
  have g0 : AlgStd 144 [8, 136] := AlgStd.pair 144 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [12, 132] := AlgStd.pair 144 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [20, 124] := AlgStd.pair 144 20 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [40, 104] := AlgStd.pair 144 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [44, 100] := AlgStd.pair 144 44 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [60, 84] := AlgStd.pair 144 60 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g7 : AlgStd 144 [68, 76] := AlgStd.pair 144 68 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g8 : AlgStd 144 [24, 96, 96, 72] := (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g9 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g10 : AlgStd 144 [8, 56, 104, 120, 96, 48] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g11 : AlgStd 144 [4, 76, 136, 72] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g12 : AlgStd 144 [44, 116, 56, 72] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g13 : AlgStd 144 [52, 124, 40, 72] := (AlgStd.twist 13 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g14 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g15 : AlgStd 144 [20, 116, 68, 84, 48, 96] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 144 [8, 136, 20, 124, 24, 120, 40, 104, 12, 60, 108, 108, 96, 48, 4, 76, 136, 72, 44, 116, 56, 72, 4, 52, 100, 132, 96, 48, 20, 116, 68, 84, 48, 96] := (AlgStd.app g0 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g4 (AlgStd.app g9 (AlgStd.app g11 (AlgStd.app g12 (AlgStd.app g14 g15))))))))
  have aN : AlgStd 144 [12, 132, 44, 100, 60, 84, 68, 76, 24, 96, 96, 72, 8, 56, 104, 120, 96, 48, 52, 124, 40, 72] := (AlgStd.app g1 (AlgStd.app g5 (AlgStd.app g6 (AlgStd.app g7 (AlgStd.app g8 (AlgStd.app g10 g13))))))
  have p := AlgCheck.sub_perm ([12, 132, 44, 100, 60, 84, 68, 76, 24, 96, 96, 72, 8, 56, 104, 120, 96, 48, 52, 124, 40, 72] ++ [4, 20, 48, 108, 116, 136, 4, 20, 48, 108, 116, 136]) [8, 136, 20, 124, 24, 120, 40, 104, 12, 60, 108, 108, 96, 48, 4, 76, 136, 72, 44, 116, 56, 72, 4, 52, 100, 132, 96, 48, 20, 116, 68, 84, 48, 96] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C12

namespace G479cDbl144C13
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 20, 54, 100, 126, 128, 4, 20, 54, 100, 126, 128] := by
  have g0 : AlgStd 144 [12, 132] := AlgStd.pair 144 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [16, 128] := AlgStd.pair 144 16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [18, 126] := AlgStd.pair 144 18 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [40, 104] := AlgStd.pair 144 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [52, 92] := AlgStd.pair 144 52 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g7 : AlgStd 144 [54, 90] := AlgStd.pair 144 54 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g8 : AlgStd 144 [120, 48, 48, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [18, 90, 108, 72] := (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g10 : AlgStd 144 [16, 64, 112, 96, 96, 48] := (AlgStd.scale 16 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g11 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g13 : AlgStd 144 [40, 112, 64, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g14 : AlgStd 144 [20, 92, 104, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g15 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [16, 128, 16, 128, 18, 126, 18, 126, 24, 120, 48, 96, 54, 90, 54, 90, 12, 60, 108, 108, 96, 48, 40, 112, 64, 72, 40, 112, 64, 72, 20, 92, 104, 72, 20, 92, 104, 72, 4, 52, 100, 132, 96, 48, 4, 52, 100, 132, 96, 48] := (AlgStd.app g1 (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g5 (AlgStd.app g7 (AlgStd.app g7 (AlgStd.app g12 (AlgStd.app g13 (AlgStd.app g13 (AlgStd.app g14 (AlgStd.app g14 (AlgStd.app g15 g15))))))))))))))
  have aN : AlgStd 144 [12, 132, 40, 104, 40, 104, 52, 92, 52, 92, 120, 48, 48, 72, 18, 90, 108, 72, 18, 90, 108, 72, 16, 64, 112, 96, 96, 48, 16, 64, 112, 96, 96, 48, 60, 132, 24, 72] := (AlgStd.app g0 (AlgStd.app g4 (AlgStd.app g4 (AlgStd.app g6 (AlgStd.app g6 (AlgStd.app g8 (AlgStd.app g9 (AlgStd.app g9 (AlgStd.app g10 (AlgStd.app g10 g11))))))))))
  have p := AlgCheck.sub_perm ([12, 132, 40, 104, 40, 104, 52, 92, 52, 92, 120, 48, 48, 72, 18, 90, 108, 72, 18, 90, 108, 72, 16, 64, 112, 96, 96, 48, 16, 64, 112, 96, 96, 48, 60, 132, 24, 72] ++ [4, 20, 54, 100, 126, 128, 4, 20, 54, 100, 126, 128]) [16, 128, 16, 128, 18, 126, 18, 126, 24, 120, 48, 96, 54, 90, 54, 90, 12, 60, 108, 108, 96, 48, 40, 112, 64, 72, 40, 112, 64, 72, 20, 92, 104, 72, 20, 92, 104, 72, 4, 52, 100, 132, 96, 48, 4, 52, 100, 132, 96, 48] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C13

namespace G479cDbl144C14
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [4, 20, 56, 108, 116, 128, 4, 20, 56, 108, 116, 128] := by
  have g0 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [28, 116] := AlgStd.pair 144 28 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [32, 112] := AlgStd.pair 144 32 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [40, 104] := AlgStd.pair 144 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 144 [52, 92] := AlgStd.pair 144 52 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 144 [56, 88] := AlgStd.pair 144 56 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g7 : AlgStd 144 [68, 76] := AlgStd.pair 144 68 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g8 : AlgStd 144 [120, 48, 48, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g11 : AlgStd 144 [56, 128, 32, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 144 [20, 92, 104, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g13 : AlgStd 144 [28, 100, 88, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g14 : AlgStd 144 [4, 52, 100, 132, 96, 48] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g15 : AlgStd 144 [20, 116, 68, 84, 48, 96] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g16 : AlgStd 144 [4, 40, 76, 112, 128, 108, 72, 36] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 4 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g17 : AlgStd 144 [12, 96, 108] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) AlgStd.xi12)
  have g18 : AlgStd 144 [84, 96, 36] := (AlgStd.twist 7 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) AlgStd.xi12))
  have aP : AlgStd 144 [24, 120, 28, 116, 56, 88, 12, 60, 108, 108, 96, 48, 56, 128, 32, 72, 20, 92, 104, 72, 4, 52, 100, 132, 96, 48, 20, 116, 68, 84, 48, 96, 4, 40, 76, 112, 128, 108, 72, 36] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g6 (AlgStd.app g10 (AlgStd.app g11 (AlgStd.app g12 (AlgStd.app g14 (AlgStd.app g15 g16))))))))
  have aN : AlgStd 144 [32, 112, 40, 104, 48, 96, 52, 92, 68, 76, 120, 48, 48, 72, 60, 132, 24, 72, 28, 100, 88, 72, 12, 96, 108, 84, 96, 36] := (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g4 (AlgStd.app g5 (AlgStd.app g7 (AlgStd.app g8 (AlgStd.app g9 (AlgStd.app g13 (AlgStd.app g17 g18)))))))))
  have p := AlgCheck.sub_perm ([32, 112, 40, 104, 48, 96, 52, 92, 68, 76, 120, 48, 48, 72, 60, 132, 24, 72, 28, 100, 88, 72, 12, 96, 108, 84, 96, 36] ++ [4, 20, 56, 108, 116, 128, 4, 20, 56, 108, 116, 128]) [24, 120, 28, 116, 56, 88, 12, 60, 108, 108, 96, 48, 56, 128, 32, 72, 20, 92, 104, 72, 4, 52, 100, 132, 96, 48, 20, 116, 68, 84, 48, 96, 4, 40, 76, 112, 128, 108, 72, 36] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C14

namespace G479cDbl144C15
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 144 [9, 45, 48, 81, 117, 132, 9, 45, 48, 81, 117, 132] := by
  have g0 : AlgStd 144 [12, 132] := AlgStd.pair 144 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 144 [24, 120] := AlgStd.pair 144 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 144 [48, 96] := AlgStd.pair 144 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 144 [72, 72] := AlgStd.pair 144 72 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 144 [120, 48, 48, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 24 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 144 [126, 54, 36, 72] := (AlgStd.twist 7 rfl (AlgStd.scale 18 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 144 [60, 132, 24, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 144 [12, 60, 108, 108, 96, 48] := (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g8 : AlgStd 144 [9, 81, 126, 72] := (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g9 : AlgStd 144 [45, 117, 54, 72] := (AlgStd.twist 5 rfl (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 144 [9, 45, 81, 117, 108, 108, 72, 36] := (AlgStd.scale 9 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 16 4 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 144 [12, 132, 48, 96, 120, 48, 48, 72, 60, 132, 24, 72, 9, 81, 126, 72, 45, 117, 54, 72, 9, 45, 81, 117, 108, 108, 72, 36] := (AlgStd.app g0 (AlgStd.app g2 (AlgStd.app g4 (AlgStd.app g6 (AlgStd.app g8 (AlgStd.app g9 g10))))))
  have aN : AlgStd 144 [24, 120, 72, 72, 72, 72, 126, 54, 36, 72, 12, 60, 108, 108, 96, 48] := (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g3 (AlgStd.app g5 g7))))
  have p := AlgCheck.sub_perm ([24, 120, 72, 72, 72, 72, 126, 54, 36, 72, 12, 60, 108, 108, 96, 48] ++ [9, 45, 48, 81, 117, 132, 9, 45, 48, 81, 117, 132]) [12, 132, 48, 96, 120, 48, 48, 72, 60, 132, 24, 72, 9, 81, 126, 72, 45, 117, 54, 72, 9, 45, 81, 117, 108, 108, 72, 36] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl144C15

#print axioms G479cDbl144C0.mem
#print axioms G479cDbl144C1.mem
#print axioms G479cDbl144C2.mem
#print axioms G479cDbl144C3.mem
#print axioms G479cDbl144C4.mem
#print axioms G479cDbl144C5.mem
#print axioms G479cDbl144C6.mem
#print axioms G479cDbl144C7.mem
#print axioms G479cDbl144C8.mem
#print axioms G479cDbl144C9.mem
#print axioms G479cDbl144C10.mem
#print axioms G479cDbl144C11.mem
#print axioms G479cDbl144C12.mem
#print axioms G479cDbl144C13.mem
#print axioms G479cDbl144C14.mem
#print axioms G479cDbl144C15.mem
