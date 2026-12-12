/-
  ym/GenA7Bp01 — T45, G54: part of the generated base of (A) (GenA7B split by cert/A/gen/split_base.py).
  Lean 4 core only, no axioms.
-/
import ym.GenA7Bp00

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

namespace GenA7

open YMChain QBinom CgWindow A1Ip A2Ip MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R)

section ident

variable (x : Nat → R) (L : Nat) (hz : ∀ t, L ≤ t → x t = K.zero)

include hz in
theorem ip45 : ip K (fun i => x (i + 3)) (pv4 K (fun i => x (i + 3))) (L + 12) = (K.add (K.mul (x 3) (x 7)) (K.add (K.mul (x 4) (K.add (x 6) (x 8))) (K.add (K.mul (x 5) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))) (K.mul (x 6) (x 8))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))) (K.mul (x 4) (x 8))) (K.mul (x 5) (x 9))) (K.mul (x 6) (x 10))))) K.zero))))) K.zero))))) := by
  show ip K (fun i => x (i + 3)) (pv4 K (fun i => x (i + 3))) (L + 12) = _
  rw [show L + 12 = L + 8 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [3, 5, 7, 9, 11]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) (x (i + 9))) (x (i + 11))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) (K.add (x (i + 9)) (K.add (x (i + 11)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 7)) (K.add (K.mul (x 4) (K.add (x 6) (x 8))) (K.add (K.mul (x 5) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (AVs.psum K x L [7] [3, 5, 7, 9, 11]))))) = _; rfl

include hz in
theorem ip46 : ip K x (Zs K (pv3 K (fun i => x (i + 2)))) (L + 12) = (K.add (K.mul (x 1) (x 5)) (K.add (K.mul (x 2) (K.add (x 4) (x 6))) (K.add (K.mul (x 3) (K.add (K.add (x 3) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (pv3 K (fun i => x (i + 2))) (L + 11) = _
  rw [show L + 11 = L + 8 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [2, 4, 6, 8]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 2)) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 5)) (K.add (K.mul (x 2) (K.add (x 4) (x 6))) (K.add (K.mul (x 3) (K.add (K.add (x 3) (x 5)) (x 7))) (AVs.psum K x L [4] [2, 4, 6, 8])))) = _; rfl

include hz in
theorem ip47 : ip K (fun i => x (i + 3)) (fun i => x (i + 7)) (L + 12) = (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 3)) (fun i => x (i + 7)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [7]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [3] [7]) = _; rfl

include hz in
theorem ip48 : ip K (fun i => x (i + 3)) (Zs K (pv3 K (fun i => x (i + 2)))) (L + 12) = (K.add (K.mul (x 4) (x 5)) (K.add (K.mul (x 5) (K.add (x 4) (x 6))) (K.add (K.mul (x 6) (K.add (K.add (x 3) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 4)) (pv3 K (fun i => x (i + 2))) (L + 11) = _
  rw [show L + 11 = L + 8 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [2, 4, 6, 8]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 2)) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 5)) (K.add (K.mul (x 5) (K.add (x 4) (x 6))) (K.add (K.mul (x 6) (K.add (K.add (x 3) (x 5)) (x 7))) (AVs.psum K x L [7] [2, 4, 6, 8])))) = _; rfl

include hz in
theorem ip49 : ip K (fun i => x (i + 1)) (Zs K (pv2 K (fun i => x (i + 3)))) (L + 12) = (K.add (K.mul (x 2) (x 5)) (K.add (K.mul (x 3) (K.add (x 4) (x 6))) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 2)) (pv2 K (fun i => x (i + 3))) (L + 11) = _
  rw [show L + 11 = L + 9 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [3, 5, 7]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (x 5)) (K.add (K.mul (x 3) (K.add (x 4) (x 6))) (AVs.psum K x L [4] [3, 5, 7]))) = _; rfl

include hz in
theorem ip50 : ip K (fun i => x (i + 1)) (fun i => x (i + 6)) (L + 12) = (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add K.zero (K.mul (x 0) (x 5))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 1)) (fun i => x (i + 6)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [1]) _ (AVs.vsum K x [6]) (fun i => by show (x (i + 1)) = (K.add (x (i + 1)) K.zero); lib_ring) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [1] [6]) = _; rfl

include hz in
theorem ip51 : ip K (fun i => x (i + 3)) (Zs K (pv2 K (fun i => x (i + 3)))) (L + 12) = (K.add (K.mul (x 4) (x 5)) (K.add (K.mul (x 5) (K.add (x 4) (x 6))) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 4)) (pv2 K (fun i => x (i + 3))) (L + 11) = _
  rw [show L + 11 = L + 9 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [6]) _ (AVs.vsum K x [3, 5, 7]) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 5)) (K.add (K.mul (x 5) (K.add (x 4) (x 6))) (AVs.psum K x L [6] [3, 5, 7]))) = _; rfl

include hz in
theorem ip52 : ip K (fun i => x (i + 1)) (Zs K (pv3 K (fun i => x (i + 1)))) (L + 12) = (K.add (K.mul (x 2) (x 4)) (K.add (K.mul (x 3) (K.add (x 3) (x 5))) (K.add (K.mul (x 4) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add K.zero (K.mul (x 0) (x 4))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 2)) (pv3 K (fun i => x (i + 1))) (L + 11) = _
  rw [show L + 11 = L + 8 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [1, 3, 5, 7]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 1)) (x (i + 3))) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 1)) (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (x 4)) (K.add (K.mul (x 3) (K.add (x 3) (x 5))) (K.add (K.mul (x 4) (K.add (K.add (x 2) (x 4)) (x 6))) (AVs.psum K x L [5] [1, 3, 5, 7])))) = _; rfl

include hz in
theorem ip53 : ip K (fun i => x (i + 1)) (fun i => x (i + 7)) (L + 12) = (K.add (K.add (K.add (Rk K x L 6) (K.neg (K.add K.zero (K.mul (x 0) (x 6))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 1)) (fun i => x (i + 7)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [1]) _ (AVs.vsum K x [7]) (fun i => by show (x (i + 1)) = (K.add (x (i + 1)) K.zero); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [1] [7]) = _; rfl

include hz in
theorem ip54 : ip K (fun i => x (i + 3)) (Zs K (pv3 K (fun i => x (i + 1)))) (L + 12) = (K.add (K.mul (x 4) (x 4)) (K.add (K.mul (x 5) (K.add (x 3) (x 5))) (K.add (K.mul (x 6) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.add (K.add (Rk K x L 6) (K.neg (K.add K.zero (K.mul (x 0) (x 6))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 4)) (pv3 K (fun i => x (i + 1))) (L + 11) = _
  rw [show L + 11 = L + 8 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [1, 3, 5, 7]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 1)) (x (i + 3))) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 1)) (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 4)) (K.add (K.mul (x 5) (K.add (x 3) (x 5))) (K.add (K.mul (x 6) (K.add (K.add (x 2) (x 4)) (x 6))) (AVs.psum K x L [7] [1, 3, 5, 7])))) = _; rfl

include hz in
theorem ip55 : ip K (fun i => x (i + 1)) (fun i => x (i + 5)) (L + 12) = (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add K.zero (K.mul (x 0) (x 4))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 1)) (fun i => x (i + 5)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [1]) _ (AVs.vsum K x [5]) (fun i => by show (x (i + 1)) = (K.add (x (i + 1)) K.zero); lib_ring) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [1] [5]) = _; rfl

include hz in
theorem ip56 : ip K (fun i => x (i + 4)) (Zs K (pv2 K (fun i => x (i + 3)))) (L + 12) = (K.add (K.mul (x 5) (x 5)) (K.add (K.mul (x 6) (K.add (x 4) (x 6))) (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 5)) (pv2 K (fun i => x (i + 3))) (L + 11) = _
  rw [show L + 11 = L + 9 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [3, 5, 7]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 5)) (K.add (K.mul (x 6) (K.add (x 4) (x 6))) (AVs.psum K x L [7] [3, 5, 7]))) = _; rfl

include hz in
theorem ip57 : ip K (fun i => x (i + 4)) (Zs K (pv3 K (fun i => x (i + 1)))) (L + 12) = (K.add (K.mul (x 5) (x 4)) (K.add (K.mul (x 6) (K.add (x 3) (x 5))) (K.add (K.mul (x 7) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.add (K.add (Rk K x L 7) (K.neg (K.add K.zero (K.mul (x 0) (x 7))))) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 5)) (pv3 K (fun i => x (i + 1))) (L + 11) = _
  rw [show L + 11 = L + 8 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [8]) _ (AVs.vsum K x [1, 3, 5, 7]) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 1)) (x (i + 3))) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 1)) (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 4)) (K.add (K.mul (x 6) (K.add (x 3) (x 5))) (K.add (K.mul (x 7) (K.add (K.add (x 2) (x 4)) (x 6))) (AVs.psum K x L [8] [1, 3, 5, 7])))) = _; rfl

include hz in
theorem ip58 : ip K (fun i => x (i + 1)) (pv3 K (fun i => x (i + 2))) (L + 12) = (K.add (K.mul (x 1) (x 5)) (K.add (K.mul (x 2) (K.add (x 4) (x 6))) (K.add (K.mul (x 3) (K.add (K.add (x 3) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) K.zero)))) K.zero)))) := by
  show ip K (fun i => x (i + 1)) (pv3 K (fun i => x (i + 2))) (L + 12) = _
  rw [show L + 12 = L + 9 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [2, 4, 6, 8]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 2)) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 5)) (K.add (K.mul (x 2) (K.add (x 4) (x 6))) (K.add (K.mul (x 3) (K.add (K.add (x 3) (x 5)) (x 7))) (AVs.psum K x L [4] [2, 4, 6, 8])))) = _; rfl

include hz in
theorem ip59 : ip K (fun i => x (i + 4)) (pv3 K (fun i => x (i + 2))) (L + 12) = (K.add (K.mul (x 4) (x 5)) (K.add (K.mul (x 5) (K.add (x 4) (x 6))) (K.add (K.mul (x 6) (K.add (K.add (x 3) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))))) K.zero)))) K.zero)))) := by
  show ip K (fun i => x (i + 4)) (pv3 K (fun i => x (i + 2))) (L + 12) = _
  rw [show L + 12 = L + 9 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [2, 4, 6, 8]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 2)) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 5)) (K.add (K.mul (x 5) (K.add (x 4) (x 6))) (K.add (K.mul (x 6) (K.add (K.add (x 3) (x 5)) (x 7))) (AVs.psum K x L [7] [2, 4, 6, 8])))) = _; rfl

include hz in
theorem ip60 : ip K (fun i => x (i + 1)) (Zs K (pv1 K (fun i => x (i + 3)))) (L + 12) = (K.add (K.mul (x 2) (x 4)) (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))))) K.zero)) K.zero)) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 2)) (pv1 K (fun i => x (i + 3))) (L + 11) = _
  rw [show L + 11 = L + 10 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [3, 5]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 3)) (x (i + 5))) = (K.add (x (i + 3)) (K.add (x (i + 5)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (x 4)) (AVs.psum K x L [3] [3, 5])) = _; rfl

include hz in
theorem ip61 : ip K (fun i => x (i + 4)) (Zs K (pv1 K (fun i => x (i + 3)))) (L + 12) = (K.add (K.mul (x 5) (x 4)) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))))) K.zero)) K.zero)) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 5)) (pv1 K (fun i => x (i + 3))) (L + 11) = _
  rw [show L + 11 = L + 10 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [6]) _ (AVs.vsum K x [3, 5]) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 3)) (x (i + 5))) = (K.add (x (i + 3)) (K.add (x (i + 5)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 4)) (AVs.psum K x L [6] [3, 5])) = _; rfl

include hz in
theorem ip62 : ip K (fun i => x (i + 1)) (pv2 K (fun i => x (i + 3))) (L + 12) = (K.add (K.mul (x 1) (x 5)) (K.add (K.mul (x 2) (K.add (x 4) (x 6))) (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))))) K.zero))) K.zero))) := by
  show ip K (fun i => x (i + 1)) (pv2 K (fun i => x (i + 3))) (L + 12) = _
  rw [show L + 12 = L + 10 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [3, 5, 7]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 5)) (K.add (K.mul (x 2) (K.add (x 4) (x 6))) (AVs.psum K x L [3] [3, 5, 7]))) = _; rfl

include hz in
theorem ip63 : ip K (fun i => x (i + 4)) (pv2 K (fun i => x (i + 3))) (L + 12) = (K.add (K.mul (x 4) (x 5)) (K.add (K.mul (x 5) (K.add (x 4) (x 6))) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) K.zero))) K.zero))) := by
  show ip K (fun i => x (i + 4)) (pv2 K (fun i => x (i + 3))) (L + 12) = _
  rw [show L + 12 = L + 10 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [6]) _ (AVs.vsum K x [3, 5, 7]) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 5)) (K.add (K.mul (x 5) (K.add (x 4) (x 6))) (AVs.psum K x L [6] [3, 5, 7]))) = _; rfl

include hz in
theorem ip64 : ip K (fun i => x (i + 2)) (Zs K (pv3 K (fun i => x (i + 1)))) (L + 12) = (K.add (K.mul (x 3) (x 4)) (K.add (K.mul (x 4) (K.add (x 3) (x 5))) (K.add (K.mul (x 5) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add K.zero (K.mul (x 0) (x 5))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 3)) (pv3 K (fun i => x (i + 1))) (L + 11) = _
  rw [show L + 11 = L + 8 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [6]) _ (AVs.vsum K x [1, 3, 5, 7]) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 1)) (x (i + 3))) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 1)) (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 4)) (K.add (K.mul (x 4) (K.add (x 3) (x 5))) (K.add (K.mul (x 5) (K.add (K.add (x 2) (x 4)) (x 6))) (AVs.psum K x L [6] [1, 3, 5, 7])))) = _; rfl

include hz in
theorem ip65 : ip K (fun i => x (i + 2)) (fun i => x (i + 6)) (L + 12) = (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 2)) (fun i => x (i + 6)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [2]) _ (AVs.vsum K x [6]) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [2] [6]) = _; rfl

include hz in
theorem ip66 : ip K (fun i => x (i + 2)) (Zs K (pv5 K x)) (L + 12) = (K.add (K.mul (x 3) (x 5)) (K.add (K.mul (x 4) (K.add (x 4) (x 6))) (K.add (K.mul (x 5) (K.add (K.add (x 3) (x 5)) (x 7))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8))) (K.add (K.mul (x 7) (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9))) (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))) (K.mul (x 7) (x 7))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))) (K.mul (x 6) (x 8))) (K.mul (x 7) (x 9))))) K.zero)))))) K.zero)))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 3)) (pv5 K x) (L + 11) = _
  rw [show L + 11 = L + 6 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [8]) _ (AVs.vsum K x [0, 2, 4, 6, 8, 10]) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) K.zero)))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 5)) (K.add (K.mul (x 4) (K.add (x 4) (x 6))) (K.add (K.mul (x 5) (K.add (K.add (x 3) (x 5)) (x 7))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8))) (K.add (K.mul (x 7) (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9))) (AVs.psum K x L [8] [0, 2, 4, 6, 8, 10])))))) = _; rfl

include hz in
theorem ip67 : ip K (fun i => x (i + 3)) (Zs K (pv4 K x)) (L + 12) = (K.add (K.mul (x 4) (x 4)) (K.add (K.mul (x 5) (K.add (x 3) (x 5))) (K.add (K.mul (x 6) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 7) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))) (K.mul (x 7) (x 7))))) K.zero))))) K.zero))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 4)) (pv4 K x) (L + 11) = _
  rw [show L + 11 = L + 7 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [8]) _ (AVs.vsum K x [0, 2, 4, 6, 8]) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 4)) (K.add (K.mul (x 5) (K.add (x 3) (x 5))) (K.add (K.mul (x 6) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 7) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (AVs.psum K x L [8] [0, 2, 4, 6, 8]))))) = _; rfl

include hz in
theorem ip68 : ip K (fun i => x (i + 2)) (Zs K (pv4 K x)) (L + 12) = (K.add (K.mul (x 3) (x 4)) (K.add (K.mul (x 4) (K.add (x 3) (x 5))) (K.add (K.mul (x 5) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))))) K.zero))))) K.zero))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 3)) (pv4 K x) (L + 11) = _
  rw [show L + 11 = L + 7 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [0, 2, 4, 6, 8]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 4)) (K.add (K.mul (x 4) (K.add (x 3) (x 5))) (K.add (K.mul (x 5) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (AVs.psum K x L [7] [0, 2, 4, 6, 8]))))) = _; rfl

include hz in
theorem ip69 : ip K (fun i => x (i + 3)) (Zs K (pv5 K x)) (L + 12) = (K.add (K.mul (x 4) (x 5)) (K.add (K.mul (x 5) (K.add (x 4) (x 6))) (K.add (K.mul (x 6) (K.add (K.add (x 3) (x 5)) (x 7))) (K.add (K.mul (x 7) (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8))) (K.add (K.mul (x 8) (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9))) (K.add (K.add (K.add (Rk K x L 9) (K.neg K.zero)) (K.add (K.add (Rk K x L 7) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 7))) (K.mul (x 1) (x 8))))) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))) (K.mul (x 3) (x 8))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))) (K.mul (x 5) (x 8))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))) (K.mul (x 7) (x 8))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))) (K.mul (x 7) (x 8))) (K.mul (x 8) (x 9))))) K.zero)))))) K.zero)))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 4)) (pv5 K x) (L + 11) = _
  rw [show L + 11 = L + 6 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [9]) _ (AVs.vsum K x [0, 2, 4, 6, 8, 10]) (fun i => by show (x (i + 9)) = (K.add (x (i + 9)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) K.zero)))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 5)) (K.add (K.mul (x 5) (K.add (x 4) (x 6))) (K.add (K.mul (x 6) (K.add (K.add (x 3) (x 5)) (x 7))) (K.add (K.mul (x 7) (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8))) (K.add (K.mul (x 8) (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9))) (AVs.psum K x L [9] [0, 2, 4, 6, 8, 10])))))) = _; rfl

include hz in
theorem ip70 : ip K (fun i => x (i + 2)) (fun i => x (i + 4)) (L + 12) = (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 2)) (fun i => x (i + 4)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [2]) _ (AVs.vsum K x [4]) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [2] [4]) = _; rfl

include hz in
theorem ip71 : ip K (fun i => x (i + 4)) (fun i => x (i + 4)) (L + 12) = (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 4)) (fun i => x (i + 4)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [4]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [4] [4]) = _; rfl

include hz in
theorem ip72 : ip K (fun i => x (i + 2)) (Zs K (pv1 K (fun i => x (i + 3)))) (L + 12) = (K.add (K.mul (x 3) (x 4)) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) K.zero)) K.zero)) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 3)) (pv1 K (fun i => x (i + 3))) (L + 11) = _
  rw [show L + 11 = L + 10 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [3, 5]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 3)) (x (i + 5))) = (K.add (x (i + 3)) (K.add (x (i + 5)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 4)) (AVs.psum K x L [4] [3, 5])) = _; rfl

include hz in
theorem ip73 : ip K (fun i => x (i + 2)) (fun i => x (i + 5)) (L + 12) = (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 2)) (fun i => x (i + 5)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [2]) _ (AVs.vsum K x [5]) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [2] [5]) = _; rfl

include hz in
theorem ip74 : ip K (fun i => x (i + 5)) (fun i => x (i + 5)) (L + 12) = (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 5)) (fun i => x (i + 5)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [5]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [5] [5]) = _; rfl

include hz in
theorem ip75 : ip K (fun i => x (i + 5)) (fun i => x (i + 4)) (L + 12) = (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 5)) (fun i => x (i + 4)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [4]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [5] [4]) = _; rfl

include hz in
theorem ip76 : ip K (fun i => x (i + 2)) (pv3 K (fun i => x (i + 1))) (L + 12) = (K.add (K.mul (x 2) (x 4)) (K.add (K.mul (x 3) (K.add (x 3) (x 5))) (K.add (K.mul (x 4) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add K.zero (K.mul (x 0) (x 4))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))))) K.zero)))) K.zero)))) := by
  show ip K (fun i => x (i + 2)) (pv3 K (fun i => x (i + 1))) (L + 12) = _
  rw [show L + 12 = L + 9 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [1, 3, 5, 7]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 1)) (x (i + 3))) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 1)) (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (x 4)) (K.add (K.mul (x 3) (K.add (x 3) (x 5))) (K.add (K.mul (x 4) (K.add (K.add (x 2) (x 4)) (x 6))) (AVs.psum K x L [5] [1, 3, 5, 7])))) = _; rfl

include hz in
theorem ip77 : ip K (fun i => x (i + 5)) (pv3 K (fun i => x (i + 1))) (L + 12) = (K.add (K.mul (x 5) (x 4)) (K.add (K.mul (x 6) (K.add (x 3) (x 5))) (K.add (K.mul (x 7) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.add (K.add (Rk K x L 7) (K.neg (K.add K.zero (K.mul (x 0) (x 7))))) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))))) K.zero)))) K.zero)))) := by
  show ip K (fun i => x (i + 5)) (pv3 K (fun i => x (i + 1))) (L + 12) = _
  rw [show L + 12 = L + 9 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [8]) _ (AVs.vsum K x [1, 3, 5, 7]) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 1)) (x (i + 3))) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 1)) (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 4)) (K.add (K.mul (x 6) (K.add (x 3) (x 5))) (K.add (K.mul (x 7) (K.add (K.add (x 2) (x 4)) (x 6))) (AVs.psum K x L [8] [1, 3, 5, 7])))) = _; rfl

include hz in
theorem ip78 : ip K (fun i => x (i + 2)) (pv2 K (fun i => x (i + 2))) (L + 12) = (K.add (K.mul (x 2) (x 4)) (K.add (K.mul (x 3) (K.add (x 3) (x 5))) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))))) K.zero))) K.zero))) := by
  show ip K (fun i => x (i + 2)) (pv2 K (fun i => x (i + 2))) (L + 12) = _
  rw [show L + 12 = L + 10 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [2, 4, 6]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 2)) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (x 4)) (K.add (K.mul (x 3) (K.add (x 3) (x 5))) (AVs.psum K x L [4] [2, 4, 6]))) = _; rfl

include hz in
theorem ip79 : ip K (fun i => x (i + 5)) (pv2 K (fun i => x (i + 2))) (L + 12) = (K.add (K.mul (x 5) (x 4)) (K.add (K.mul (x 6) (K.add (x 3) (x 5))) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) K.zero))) K.zero))) := by
  show ip K (fun i => x (i + 5)) (pv2 K (fun i => x (i + 2))) (L + 12) = _
  rw [show L + 12 = L + 10 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [2, 4, 6]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 2)) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 4)) (K.add (K.mul (x 6) (K.add (x 3) (x 5))) (AVs.psum K x L [7] [2, 4, 6]))) = _; rfl

include hz in
theorem ip80 : ip K (fun i => x (i + 3)) (fun i => x (i + 4)) (L + 12) = (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 3)) (fun i => x (i + 4)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [4]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [3] [4]) = _; rfl

include hz in
theorem ip81 : ip K (fun i => x (i + 3)) (fun i => x (i + 5)) (L + 12) = (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 3)) (fun i => x (i + 5)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [5]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [3] [5]) = _; rfl

include hz in
theorem ip82 : ip K (fun i => x (i + 3)) (Zs K (pv2 K (fun i => x (i + 2)))) (L + 12) = (K.add (K.mul (x 4) (x 4)) (K.add (K.mul (x 5) (K.add (x 3) (x 5))) (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 4)) (pv2 K (fun i => x (i + 2))) (L + 11) = _
  rw [show L + 11 = L + 9 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [6]) _ (AVs.vsum K x [2, 4, 6]) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 2)) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 4)) (K.add (K.mul (x 5) (K.add (x 3) (x 5))) (AVs.psum K x L [6] [2, 4, 6]))) = _; rfl

include hz in
theorem ip83 : ip K (fun i => x (i + 4)) (Zs K (pv2 K (fun i => x (i + 2)))) (L + 12) = (K.add (K.mul (x 5) (x 4)) (K.add (K.mul (x 6) (K.add (x 3) (x 5))) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 5)) (pv2 K (fun i => x (i + 2))) (L + 11) = _
  rw [show L + 11 = L + 9 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [2, 4, 6]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 2)) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 4)) (K.add (K.mul (x 6) (K.add (x 3) (x 5))) (AVs.psum K x L [7] [2, 4, 6]))) = _; rfl

include hz in
theorem ip84 : ip K (fun i => x (i + 3)) (pv1 K (fun i => x (i + 3))) (L + 12) = (K.add (K.mul (x 3) (x 4)) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) K.zero)) K.zero)) := by
  show ip K (fun i => x (i + 3)) (pv1 K (fun i => x (i + 3))) (L + 12) = _
  rw [show L + 12 = L + 11 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [3, 5]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 3)) (x (i + 5))) = (K.add (x (i + 3)) (K.add (x (i + 5)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 4)) (AVs.psum K x L [4] [3, 5])) = _; rfl

include hz in
theorem ip85 : ip K (fun i => x (i + 4)) (pv1 K (fun i => x (i + 3))) (L + 12) = (K.add (K.mul (x 4) (x 4)) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))))) K.zero)) K.zero)) := by
  show ip K (fun i => x (i + 4)) (pv1 K (fun i => x (i + 3))) (L + 12) = _
  rw [show L + 12 = L + 11 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [3, 5]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 3)) (x (i + 5))) = (K.add (x (i + 3)) (K.add (x (i + 5)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 4)) (AVs.psum K x L [5] [3, 5])) = _; rfl

include hz in
theorem ip86 : ip K (fun i => x (i + 4)) (Zs K (pv3 K x)) (L + 12) = (K.add (K.mul (x 5) (x 3)) (K.add (K.mul (x 6) (K.add (x 2) (x 4))) (K.add (K.mul (x 7) (K.add (K.add (x 1) (x 3)) (x 5))) (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 5)) (pv3 K x) (L + 11) = _
  rw [show L + 11 = L + 8 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [8]) _ (AVs.vsum K x [0, 2, 4, 6]) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 3)) (K.add (K.mul (x 6) (K.add (x 2) (x 4))) (K.add (K.mul (x 7) (K.add (K.add (x 1) (x 3)) (x 5))) (AVs.psum K x L [8] [0, 2, 4, 6])))) = _; rfl

include hz in
theorem ip87 : ip K (fun i => x (i + 3)) (Zs K (pv3 K x)) (L + 12) = (K.add (K.mul (x 4) (x 3)) (K.add (K.mul (x 5) (K.add (x 2) (x 4))) (K.add (K.mul (x 6) (K.add (K.add (x 1) (x 3)) (x 5))) (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 4)) (pv3 K x) (L + 11) = _
  rw [show L + 11 = L + 8 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [0, 2, 4, 6]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 3)) (K.add (K.mul (x 5) (K.add (x 2) (x 4))) (K.add (K.mul (x 6) (K.add (K.add (x 1) (x 3)) (x 5))) (AVs.psum K x L [7] [0, 2, 4, 6])))) = _; rfl

include hz in
theorem ip88 : ip K (fun i => x (i + 4)) (Zs K (pv4 K x)) (L + 12) = (K.add (K.mul (x 5) (x 4)) (K.add (K.mul (x 6) (K.add (x 3) (x 5))) (K.add (K.mul (x 7) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 8) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 9) (K.neg K.zero)) (K.add (K.add (Rk K x L 7) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 7))) (K.mul (x 1) (x 8))))) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))) (K.mul (x 3) (x 8))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))) (K.mul (x 5) (x 8))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))) (K.mul (x 7) (x 8))))) K.zero))))) K.zero))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 5)) (pv4 K x) (L + 11) = _
  rw [show L + 11 = L + 7 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [9]) _ (AVs.vsum K x [0, 2, 4, 6, 8]) (fun i => by show (x (i + 9)) = (K.add (x (i + 9)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 4)) (K.add (K.mul (x 6) (K.add (x 3) (x 5))) (K.add (K.mul (x 7) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 8) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (AVs.psum K x L [9] [0, 2, 4, 6, 8]))))) = _; rfl

include hz in
theorem ip89 : ip K (fun i => x (i + 4)) (pv4 K x) (L + 12) = (K.add (K.mul (x 4) (x 4)) (K.add (K.mul (x 5) (K.add (x 3) (x 5))) (K.add (K.mul (x 6) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 7) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))) (K.mul (x 7) (x 7))))) K.zero))))) K.zero))))) := by
  show ip K (fun i => x (i + 4)) (pv4 K x) (L + 12) = _
  rw [show L + 12 = L + 8 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [8]) _ (AVs.vsum K x [0, 2, 4, 6, 8]) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 4) (x 4)) (K.add (K.mul (x 5) (K.add (x 3) (x 5))) (K.add (K.mul (x 6) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 7) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (AVs.psum K x L [8] [0, 2, 4, 6, 8]))))) = _; rfl

include hz in
theorem ip90 : ip K (fun i => x (i + 3)) (pv4 K x) (L + 12) = (K.add (K.mul (x 3) (x 4)) (K.add (K.mul (x 4) (K.add (x 3) (x 5))) (K.add (K.mul (x 5) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))))) K.zero))))) K.zero))))) := by
  show ip K (fun i => x (i + 3)) (pv4 K x) (L + 12) = _
  rw [show L + 12 = L + 8 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [0, 2, 4, 6, 8]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 4)) (K.add (K.mul (x 4) (K.add (x 3) (x 5))) (K.add (K.mul (x 5) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (AVs.psum K x L [7] [0, 2, 4, 6, 8]))))) = _; rfl

include hz in
theorem ip91 : ip K (fun i => x (i + 5)) (pv1 K (fun i => x (i + 3))) (L + 12) = (K.add (K.mul (x 5) (x 4)) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))))) K.zero)) K.zero)) := by
  show ip K (fun i => x (i + 5)) (pv1 K (fun i => x (i + 3))) (L + 12) = _
  rw [show L + 12 = L + 11 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [6]) _ (AVs.vsum K x [3, 5]) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 3)) (x (i + 5))) = (K.add (x (i + 3)) (K.add (x (i + 5)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 4)) (AVs.psum K x L [6] [3, 5])) = _; rfl

include hz in
theorem ip92 : ip K (fun i => x (i + 6)) (fun i => x (i + 3)) (L + 12) = (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 6)) (fun i => x (i + 3)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [6]) _ (AVs.vsum K x [3]) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [6] [3]) = _; rfl

include hz in
theorem ip93 : ip K (fun i => x (i + 3)) (fun i => x (i + 3)) (L + 12) = (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 3)) (fun i => x (i + 3)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [3]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [3] [3]) = _; rfl

end ident

end GenA7
