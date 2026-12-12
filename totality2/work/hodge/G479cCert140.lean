/-
  hodge/G479cCert140.lean — T41 (Open.Hodge.G479c): unit-orbit representatives of degree 140 (indices 0, 1, 2, 4, 5 in reps140 of
  stmt/Hodge) lie in AlgStd.AlgStd, by integer certificates over pairs and Hasse–Davenport tuples (with pullbacks
  and unit twists; ξ₁₂ lifts when 12 ∣ m) — tools/stdcert_many.py, tools/std_lean_many.py.
  Lean 4 core plus hodge/AlgStd, hodge/AlgCheck (sub_perm), hodge/AlgLat (app_nil).
-/
import hodge.AlgStd
import hodge.AlgLat

namespace G479cCert140C0
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 140 [1, 36, 71, 74, 106, 132] := by
  have g0 : AlgStd 140 [8, 132] := AlgStd.pair 140 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 140 [35, 105] := AlgStd.pair 140 35 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 140 [66, 74] := AlgStd.pair 140 66 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 140 [66, 136, 8, 70] := (AlgStd.twist 33 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g4 : AlgStd 140 [1, 36, 71, 106, 136, 105, 70, 35] := (AlgStd.hd 140 4 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have aP : AlgStd 140 [8, 132, 66, 74, 1, 36, 71, 106, 136, 105, 70, 35] := (AlgStd.app g0 (AlgStd.app g2 g4))
  have aN : AlgStd 140 [35, 105, 66, 136, 8, 70] := (AlgStd.app g1 g3)
  have p := AlgCheck.sub_perm ([35, 105, 66, 136, 8, 70] ++ [1, 36, 71, 74, 106, 132]) [8, 132, 66, 74, 1, 36, 71, 106, 136, 105, 70, 35] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert140C0

namespace G479cCert140C1
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 140 [1, 58, 71, 86, 90, 114] := by
  have g0 : AlgStd 140 [2, 138] := AlgStd.pair 140 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 140 [14, 126] := AlgStd.pair 140 14 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 140 [40, 100] := AlgStd.pair 140 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 140 [42, 98] := AlgStd.pair 140 42 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 140 [50, 90] := AlgStd.pair 140 50 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 140 [60, 80] := AlgStd.pair 140 60 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 140 [30, 100, 80, 70] := (AlgStd.twist 3 rfl (AlgStd.scale 10 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 14 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 140 [50, 120, 40, 70] := (AlgStd.twist 19 rfl (AlgStd.scale 10 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 14 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 140 [44, 72, 100, 128, 16, 60, 112, 84, 56, 28] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 35 5 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g9 : AlgStd 140 [2, 16, 30, 44, 58, 72, 86, 100, 114, 128, 120, 126, 112, 98, 84, 70, 56, 42, 28, 14] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 10 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g10 : AlgStd 140 [1, 71, 138, 70] := (AlgStd.hd 140 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))
  have aP : AlgStd 140 [40, 100, 50, 90, 60, 80, 2, 16, 30, 44, 58, 72, 86, 100, 114, 128, 120, 126, 112, 98, 84, 70, 56, 42, 28, 14, 1, 71, 138, 70] := (AlgStd.app g2 (AlgStd.app g4 (AlgStd.app g5 (AlgStd.app g9 g10))))
  have aN : AlgStd 140 [2, 138, 14, 126, 42, 98, 30, 100, 80, 70, 50, 120, 40, 70, 44, 72, 100, 128, 16, 60, 112, 84, 56, 28] := (AlgStd.app g0 (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g6 (AlgStd.app g7 g8)))))
  have p := AlgCheck.sub_perm ([2, 138, 14, 126, 42, 98, 30, 100, 80, 70, 50, 120, 40, 70, 44, 72, 100, 128, 16, 60, 112, 84, 56, 28] ++ [1, 58, 71, 86, 90, 114]) [40, 100, 50, 90, 60, 80, 2, 16, 30, 44, 58, 72, 86, 100, 114, 128, 120, 126, 112, 98, 84, 70, 56, 42, 28, 14, 1, 71, 138, 70] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert140C1

namespace G479cCert140C2
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 140 [2, 12, 86, 90, 114, 116] := by
  have g0 : AlgStd 140 [4, 136] := AlgStd.pair 140 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 140 [12, 128] := AlgStd.pair 140 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 140 [16, 124] := AlgStd.pair 140 16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 140 [20, 120] := AlgStd.pair 140 20 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 140 [26, 114] := AlgStd.pair 140 26 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g5 : AlgStd 140 [44, 96] := AlgStd.pair 140 44 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g6 : AlgStd 140 [54, 86] := AlgStd.pair 140 54 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g7 : AlgStd 140 [90, 20, 100, 70] := (AlgStd.twist 9 rfl (AlgStd.scale 10 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 14 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 140 [4, 32, 60, 88, 116, 120, 112, 84, 56, 28] := (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 35 5 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g9 : AlgStd 140 [44, 72, 100, 128, 16, 60, 112, 84, 56, 28] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 35 5 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g10 : AlgStd 140 [2, 72, 136, 70] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have g11 : AlgStd 140 [26, 96, 88, 70] := (AlgStd.twist 13 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g12 : AlgStd 140 [54, 124, 32, 70] := (AlgStd.twist 27 rfl (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have aP : AlgStd 140 [12, 128, 16, 124, 26, 114, 44, 96, 54, 86, 90, 20, 100, 70, 4, 32, 60, 88, 116, 120, 112, 84, 56, 28, 2, 72, 136, 70] := (AlgStd.app g1 (AlgStd.app g2 (AlgStd.app g4 (AlgStd.app g5 (AlgStd.app g6 (AlgStd.app g7 (AlgStd.app g8 g10)))))))
  have aN : AlgStd 140 [4, 136, 20, 120, 44, 72, 100, 128, 16, 60, 112, 84, 56, 28, 26, 96, 88, 70, 54, 124, 32, 70] := (AlgStd.app g0 (AlgStd.app g3 (AlgStd.app g9 (AlgStd.app g11 g12))))
  have p := AlgCheck.sub_perm ([4, 136, 20, 120, 44, 72, 100, 128, 16, 60, 112, 84, 56, 28, 26, 96, 88, 70, 54, 124, 32, 70] ++ [2, 12, 86, 90, 114, 116]) [12, 128, 16, 124, 26, 114, 44, 96, 54, 86, 90, 20, 100, 70, 4, 32, 60, 88, 116, 120, 112, 84, 56, 28, 2, 72, 136, 70] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert140C2

namespace G479cCert140C4
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 140 [2, 40, 58, 86, 114, 120] := by
  have g0 : AlgStd 140 [14, 126] := AlgStd.pair 140 14 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 140 [40, 100] := AlgStd.pair 140 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 140 [42, 98] := AlgStd.pair 140 42 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 140 [60, 80] := AlgStd.pair 140 60 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 140 [30, 100, 80, 70] := (AlgStd.twist 3 rfl (AlgStd.scale 10 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 14 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 140 [44, 72, 100, 128, 16, 60, 112, 84, 56, 28] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 35 5 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 140 [2, 16, 30, 44, 58, 72, 86, 100, 114, 128, 120, 126, 112, 98, 84, 70, 56, 42, 28, 14] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 10 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 140 [40, 100, 60, 80, 2, 16, 30, 44, 58, 72, 86, 100, 114, 128, 120, 126, 112, 98, 84, 70, 56, 42, 28, 14] := (AlgStd.app g1 (AlgStd.app g3 g6))
  have aN : AlgStd 140 [14, 126, 42, 98, 30, 100, 80, 70, 44, 72, 100, 128, 16, 60, 112, 84, 56, 28] := (AlgStd.app g0 (AlgStd.app g2 (AlgStd.app g4 g5)))
  have p := AlgCheck.sub_perm ([14, 126, 42, 98, 30, 100, 80, 70, 44, 72, 100, 128, 16, 60, 112, 84, 56, 28] ++ [2, 40, 58, 86, 114, 120]) [40, 100, 60, 80, 2, 16, 30, 44, 58, 72, 86, 100, 114, 128, 120, 126, 112, 98, 84, 70, 56, 42, 28, 14] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert140C4

namespace G479cCert140C5
open AlgStd

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem mem : AlgStd 140 [2, 45, 58, 86, 114, 115] := by
  have g0 : AlgStd 140 [14, 126] := AlgStd.pair 140 14 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g1 : AlgStd 140 [40, 100] := AlgStd.pair 140 40 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g2 : AlgStd 140 [42, 98] := AlgStd.pair 140 42 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g3 : AlgStd 140 [60, 80] := AlgStd.pair 140 60 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
  have g4 : AlgStd 140 [30, 100, 80, 70] := (AlgStd.twist 3 rfl (AlgStd.scale 10 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 14 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g5 : AlgStd 140 [50, 120, 40, 70] := (AlgStd.twist 19 rfl (AlgStd.scale 10 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 14 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g6 : AlgStd 140 [45, 115, 50, 70] := (AlgStd.twist 9 rfl (AlgStd.scale 5 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 28 2 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g7 : AlgStd 140 [44, 72, 100, 128, 16, 60, 112, 84, 56, 28] := (AlgStd.twist 11 rfl (AlgStd.scale 4 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 35 5 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))))
  have g8 : AlgStd 140 [2, 16, 30, 44, 58, 72, 86, 100, 114, 128, 120, 126, 112, 98, 84, 70, 56, 42, 28, 14] := (AlgStd.scale 2 (Nat.le_of_ble_eq_true rfl) (AlgStd.hd 70 10 1 rfl (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
  have aP : AlgStd 140 [40, 100, 60, 80, 45, 115, 50, 70, 2, 16, 30, 44, 58, 72, 86, 100, 114, 128, 120, 126, 112, 98, 84, 70, 56, 42, 28, 14] := (AlgStd.app g1 (AlgStd.app g3 (AlgStd.app g6 g8)))
  have aN : AlgStd 140 [14, 126, 42, 98, 30, 100, 80, 70, 50, 120, 40, 70, 44, 72, 100, 128, 16, 60, 112, 84, 56, 28] := (AlgStd.app g0 (AlgStd.app g2 (AlgStd.app g4 (AlgStd.app g5 g7))))
  have p := AlgCheck.sub_perm ([14, 126, 42, 98, 30, 100, 80, 70, 50, 120, 40, 70, 44, 72, 100, 128, 16, 60, 112, 84, 56, 28] ++ [2, 45, 58, 86, 114, 115]) [40, 100, 60, 80, 45, 115, 50, 70, 2, 16, 30, 44, 58, 72, 86, 100, 114, 128, 120, 126, 112, 98, 84, 70, 56, 42, 28, 14] [] rfl
  rw [AlgLat.app_nil] at p
  exact AlgStd.cancel aN (AlgStd.perm p aP)

end G479cCert140C5

#print axioms G479cCert140C0.mem
#print axioms G479cCert140C1.mem
#print axioms G479cCert140C2.mem
#print axioms G479cCert140C4.mem
#print axioms G479cCert140C5.mem
