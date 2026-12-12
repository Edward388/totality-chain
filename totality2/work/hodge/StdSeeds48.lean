/-
  hodge/StdSeeds48.lean — T41 (Open.Hodge statements): the character [1, 16, 25, 38, 40] of degree 48 is in AlgStd.AlgStd, by an integer
  certificate: target + N = P as multisets, N and P concatenations of generators (pairs, Hasse–Davenport tuples
  with pullbacks and unit twists, ξ₁₂ lifts); 7 generator terms (tools/stdcert.py, tools/std_lean.py).
  Lean 4 core plus hodge/AlgStd, hodge/AlgCheck (sub_perm), hodge/AlgLat (app_nil).
-/
import hodge.AlgStd
import hodge.AlgLat

namespace StdSeeds48
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 48 [1, 16, 25, 38, 40] := by
  have g0 : AlgStd 48 [16, 32] := AlgStd.pair 48 16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 48 [40, 16, 16, 24] := (AlgStd.twist 5 rfl (AlgStd.scale 8 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 6 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g2 : AlgStd 48 [6, 30, 36, 24] := (AlgStd.scale 6 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 8 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g3 : AlgStd 48 [22, 46, 4, 24] := (AlgStd.twist 11 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g4 : AlgStd 48 [22, 6, 38, 30, 16, 32] := (AlgStd.twist 11 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 24 3 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 48 [1, 25, 46, 24] := (AlgStd.hd 48 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have g6 : AlgStd 48 [4, 32, 36] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) AlgStd.xi12)
  have aP : AlgStd 48 [40, 16, 16, 24, 22, 6, 38, 30, 16, 32, 1, 25, 46, 24, 4, 32, 36] := (AlgStd.app g1 (AlgStd.app g4 (AlgStd.app g5 g6)))
  have aN : AlgStd 48 [16, 32, 16, 32, 6, 30, 36, 24, 22, 46, 4, 24] := (AlgStd.app g0 (AlgStd.app g0 (AlgStd.app g2 g3)))
  have p := AlgCheck.sub_perm ([16, 32, 16, 32, 6, 30, 36, 24, 22, 46, 4, 24] ++ [1, 16, 25, 38, 40]) [40, 16, 16, 24, 22, 6, 38, 30, 16, 32, 1, 25, 46, 24, 4, 32, 36] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end StdSeeds48

#print axioms StdSeeds48.mem
