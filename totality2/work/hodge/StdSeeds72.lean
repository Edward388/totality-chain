/-
  hodge/StdSeeds72.lean — T41 (Open.Hodge statements): the character [2, 10, 50, 54, 64] of degree 72 is in AlgStd.AlgStd, by an integer
  certificate: target + N = P as multisets, N and P concatenations of generators (pairs, Hasse–Davenport tuples
  with pullbacks and unit twists, ξ₁₂ lifts); 12 generator terms (tools/stdcert.py, tools/std_lean.py).
  Lean 4 core plus hodge/AlgStd, hodge/AlgCheck (sub_perm), hodge/AlgLat (app_nil).
-/
import hodge.AlgStd
import hodge.AlgLat

namespace StdSeeds72
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 72 [2, 10, 50, 54, 64] := by
  have g0 : AlgStd 72 [8, 64] := AlgStd.pair 72 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 72 [12, 60] := AlgStd.pair 72 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 72 [20, 52] := AlgStd.pair 72 20 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 72 [24, 48] := AlgStd.pair 72 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 72 [26, 46] := AlgStd.pair 72 26 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 72 [60, 24, 24, 36] := (AlgStd.twist 5 rfl (AlgStd.scale 12 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 72 [8, 32, 56, 48, 48, 24] := (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 9 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g7 : AlgStd 72 [30, 66, 12, 36] := (AlgStd.twist 5 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 12 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 72 [20, 56, 32, 36] := (AlgStd.twist 5 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 18 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 72 [10, 46, 52, 36] := (AlgStd.twist 5 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 72 [2, 26, 50, 66, 48, 24] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 36 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g11 : AlgStd 72 [30, 24, 54] := (AlgStd.twist 5 rfl (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) AlgStd.xi12))
  have aP : AlgStd 72 [8, 64, 12, 60, 24, 48, 20, 56, 32, 36, 10, 46, 52, 36, 2, 26, 50, 66, 48, 24, 30, 24, 54] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g8 (AlgStd.app g9 (AlgStd.app g10 g11))))))
  have aN : AlgStd 72 [20, 52, 26, 46, 60, 24, 24, 36, 8, 32, 56, 48, 48, 24, 30, 66, 12, 36] := (AlgStd.app g2 (AlgStd.app g4 (AlgStd.app g5 (AlgStd.app g6 g7))))
  have p := AlgCheck.sub_perm ([20, 52, 26, 46, 60, 24, 24, 36, 8, 32, 56, 48, 48, 24, 30, 66, 12, 36] ++ [2, 10, 50, 54, 64]) [8, 64, 12, 60, 24, 48, 20, 56, 32, 36, 10, 46, 52, 36, 2, 26, 50, 66, 48, 24, 30, 24, 54] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end StdSeeds72

#print axioms StdSeeds72.mem
