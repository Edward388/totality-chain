/-
  hodge/G479cDbl140.lean — T41 (Open.Hodge.G479c): unit-orbit representatives of degree 140 (indices 0 in reps140 of
  stmt/Hodge) lie in AlgStd.AlgStd, by integer certificates over pairs and Hasse–Davenport tuples (with pullbacks
  and unit twists; ξ₁₂ lifts when 12 ∣ m) — tools/stdcert_many.py, tools/std_lean_many.py.
  Lean 4 core plus hodge/AlgStd, hodge/AlgCheck (sub_perm), hodge/AlgLat (app_nil).
-/
import hodge.AlgStd
import hodge.AlgLat

namespace G479cDbl140C0
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 140 [2, 40, 48, 84, 122, 124, 2, 40, 48, 84, 122, 124] := by
  have g0 : AlgStd 140 [2, 138] := AlgStd.pair 140 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 140 [4, 136] := AlgStd.pair 140 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 140 [8, 132] := AlgStd.pair 140 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 140 [18, 122] := AlgStd.pair 140 18 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 140 [24, 116] := AlgStd.pair 140 24 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 140 [28, 112] := AlgStd.pair 140 28 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 140 [40, 100] := AlgStd.pair 140 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g7 : AlgStd 140 [44, 96] := AlgStd.pair 140 44 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g8 : AlgStd 140 [48, 92] := AlgStd.pair 140 48 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g9 : AlgStd 140 [60, 80] := AlgStd.pair 140 60 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g10 : AlgStd 140 [4, 32, 60, 88, 116, 120, 112, 84, 56, 28] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 35 5 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g11 : AlgStd 140 [12, 96, 40, 124, 68, 80, 56, 112, 28, 84] := (AlgStd.twist 3 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 35 5 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 140 [36, 8, 120, 92, 64, 100, 28, 56, 84, 112] := (AlgStd.twist 9 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 35 5 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g13 : AlgStd 140 [4, 24, 44, 64, 84, 104, 124, 112, 120, 100, 80, 60, 40, 20] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 35 7 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g14 : AlgStd 140 [12, 72, 132, 52, 112, 32, 92, 56, 80, 20, 100, 40, 120, 60] := (AlgStd.twist 3 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 35 7 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g15 : AlgStd 140 [2, 72, 136, 70] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g16 : AlgStd 140 [18, 88, 104, 70] := (AlgStd.twist 9 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g17 : AlgStd 140 [122, 52, 36, 70] := (AlgStd.twist 61 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g18 : AlgStd 140 [138, 68, 4, 70] := (AlgStd.twist 69 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 140 [2, 138, 8, 132, 18, 122, 40, 100, 48, 92, 48, 92, 4, 32, 60, 88, 116, 120, 112, 84, 56, 28, 12, 96, 40, 124, 68, 80, 56, 112, 28, 84, 4, 24, 44, 64, 84, 104, 124, 112, 120, 100, 80, 60, 40, 20, 2, 72, 136, 70, 122, 52, 36, 70] := (AlgStd.app g0 (AlgStd.app g2 (AlgStd.app g3 (AlgStd.app g6 (AlgStd.app g8 (AlgStd.app g8 (AlgStd.app g10 (AlgStd.app g11 (AlgStd.app g13 (AlgStd.app g15 g17))))))))))
  have aN : AlgStd 140 [4, 136, 24, 116, 28, 112, 44, 96, 60, 80, 36, 8, 120, 92, 64, 100, 28, 56, 84, 112, 12, 72, 132, 52, 112, 32, 92, 56, 80, 20, 100, 40, 120, 60, 18, 88, 104, 70, 138, 68, 4, 70] := (AlgStd.app g1 (AlgStd.app g4 (AlgStd.app g5 (AlgStd.app g7 (AlgStd.app g9 (AlgStd.app g12 (AlgStd.app g14 (AlgStd.app g16 g18))))))))
  have p := AlgCheck.sub_perm ([4, 136, 24, 116, 28, 112, 44, 96, 60, 80, 36, 8, 120, 92, 64, 100, 28, 56, 84, 112, 12, 72, 132, 52, 112, 32, 92, 56, 80, 20, 100, 40, 120, 60, 18, 88, 104, 70, 138, 68, 4, 70] ++ [2, 40, 48, 84, 122, 124, 2, 40, 48, 84, 122, 124]) [2, 138, 8, 132, 18, 122, 40, 100, 48, 92, 48, 92, 4, 32, 60, 88, 116, 120, 112, 84, 56, 28, 12, 96, 40, 124, 68, 80, 56, 112, 28, 84, 4, 24, 44, 64, 84, 104, 124, 112, 120, 100, 80, 60, 40, 20, 2, 72, 136, 70, 122, 52, 36, 70] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cDbl140C0

#print axioms G479cDbl140C0.mem
