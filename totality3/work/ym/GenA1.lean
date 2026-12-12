/-
  ym/GenA1 — T45, G54: generated c-level identity for (A) at n = 1 (cert/A/gen/gen_ident.py).
  Lean 4 core only, no axioms.
-/
import ym.AVs
import ym.RingZ
import ym.A2

set_option linter.unusedSectionVars false

namespace GenA1

open YMChain QBinom CgWindow A1Ip A2Ip MigdalCone HeatPair

variable {R : Type} (K : DetChain.CRing R)

def pv2 (x : Nat → R) : Nat → R
  | 0 => (x 2)
  | 1 => (K.add (x 1) (x 3))
  | d + 2 => (K.add (K.add (x d) (x (d + 2))) (x (d + 4)))

def pv3 (x : Nat → R) : Nat → R
  | 0 => (x 3)
  | 1 => (K.add (x 2) (x 4))
  | 2 => (K.add (K.add (x 1) (x 3)) (x 5))
  | d + 3 => (K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6)))

theorem psi2 (X : List R) : ∀ j, CgWindow.Psi K X j 2 = pv2 K (HeatPair.co K X) j
  | 0 => by
    have := CgWindow.Psi_lo K X 0 2; rw [show 0 + 2 = 2 from rfl] at this; rw [this]
    show (K.add K.zero (HeatPair.co K X 2)) = (HeatPair.co K X 2)
    lib_ring
  | 1 => by
    have := CgWindow.Psi_lo K X 1 1; rw [show 1 + 1 = 2 from rfl] at this; rw [this]
    show (K.add (K.add K.zero (HeatPair.co K X 1)) (HeatPair.co K X 3)) = (K.add (HeatPair.co K X 1) (HeatPair.co K X 3))
    lib_ring
  | d + 2 => by
    have := CgWindow.Psi_hi K X 2 d; rw [show 2 + d = d + 2 by lib_nat] at this; rw [this]
    show (K.add (K.add (K.add K.zero (HeatPair.co K X (d + 2 * 0))) (HeatPair.co K X (d + 2 * 1))) (HeatPair.co K X (d + 2 * 2))) = (K.add (K.add (HeatPair.co K X d) (HeatPair.co K X (d + 2))) (HeatPair.co K X (d + 4)))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat, show d + 2 * 2 = d + 4 by lib_nat]; lib_ring

theorem psi3 (X : List R) : ∀ j, CgWindow.Psi K X j 3 = pv3 K (HeatPair.co K X) j
  | 0 => by
    have := CgWindow.Psi_lo K X 0 3; rw [show 0 + 3 = 3 from rfl] at this; rw [this]
    show (K.add K.zero (HeatPair.co K X 3)) = (HeatPair.co K X 3)
    lib_ring
  | 1 => by
    have := CgWindow.Psi_lo K X 1 2; rw [show 1 + 2 = 3 from rfl] at this; rw [this]
    show (K.add (K.add K.zero (HeatPair.co K X 2)) (HeatPair.co K X 4)) = (K.add (HeatPair.co K X 2) (HeatPair.co K X 4))
    lib_ring
  | 2 => by
    have := CgWindow.Psi_lo K X 2 1; rw [show 2 + 1 = 3 from rfl] at this; rw [this]
    show (K.add (K.add (K.add K.zero (HeatPair.co K X 1)) (HeatPair.co K X 3)) (HeatPair.co K X 5)) = (K.add (K.add (HeatPair.co K X 1) (HeatPair.co K X 3)) (HeatPair.co K X 5))
    lib_ring
  | d + 3 => by
    have := CgWindow.Psi_hi K X 3 d; rw [show 3 + d = d + 3 by lib_nat] at this; rw [this]
    show (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X (d + 2 * 0))) (HeatPair.co K X (d + 2 * 1))) (HeatPair.co K X (d + 2 * 2))) (HeatPair.co K X (d + 2 * 3))) = (K.add (K.add (K.add (HeatPair.co K X d) (HeatPair.co K X (d + 2))) (HeatPair.co K X (d + 4))) (HeatPair.co K X (d + 6)))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat, show d + 2 * 2 = d + 4 by lib_nat, show d + 2 * 3 = d + 6 by lib_nat]; lib_ring

section ident

variable (x : Nat → R) (L : Nat) (hz : ∀ t, L ≤ t → x t = K.zero)

include hz in
theorem ip0 : ip K (Zs K (Zs K (Zs K x))) (Zs K x) (L + 8) = (K.add (K.add (K.add (Rk K x L 2) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_zz]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 2)) (L + 5) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [2]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [2]) = _; rfl

include hz in
theorem ip1 : ip K (Zs K (Zs K x)) x (L + 8) = (K.add (K.add (K.add (Rk K x L 2) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 2)) (L + 6) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [2]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [2]) = _; rfl

include hz in
theorem ip2 : ip K (Zs K (Zs K (Zs K x))) x (L + 8) = (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 3)) (L + 5) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [3]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [3]) = _; rfl

include hz in
theorem ip3 : ip K (Zs K (Zs K x)) (Zs K x) (L + 8) = (K.add (K.add (K.add (Rk K x L 1) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_zz]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 1)) (L + 6) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [1]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 1)) = (K.add (x (i + 1)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [1]) = _; rfl

include hz in
theorem ip4 : ip K (Zs K (c1v K x)) x (L + 8) = (K.add (K.mul (K.add K.zero (x 1)) (x 1)) (K.add (K.add (K.add (Rk K x L 2) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))))) K.zero) K.zero))) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K (c1v K x) (fun i => x (i + 1)) (L + 7) = _
  rw [show L + 7 = L + 6 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2]) _ (AVs.vsum K x [2]) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (K.add K.zero (x 1)) (x 1)) (AVs.psum K x L [0, 2] [2])) = _; rfl

include hz in
theorem ip5 : ip K (Zs K (c1v K x)) (Zs K x) (L + 8) = (K.add (K.mul (K.add K.zero (x 1)) (x 0)) (K.add (K.add (K.add (Rk K x L 1) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add K.zero (K.mul (x 0) (x 1))))) K.zero) K.zero))) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_zz]
  show ip K (c1v K x) x (L + 7) = _
  rw [show L + 7 = L + 6 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2]) _ (AVs.vsum K x [1]) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring) (fun i => by show (x (i + 1)) = (K.add (x (i + 1)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (K.add K.zero (x 1)) (x 0)) (AVs.psum K x L [0, 2] [1])) = _; rfl

include hz in
theorem ip6 : ip K (Zs K (Zs K (c1v K x))) (Zs K x) (L + 8) = (K.add (K.mul (K.add K.zero (x 1)) (x 1)) (K.add (K.add (K.add (Rk K x L 2) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))))) K.zero) K.zero))) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_zz]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K (c1v K x) (fun i => x (i + 1)) (L + 6) = _
  rw [show L + 6 = L + 5 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2]) _ (AVs.vsum K x [2]) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (K.add K.zero (x 1)) (x 1)) (AVs.psum K x L [0, 2] [2])) = _; rfl

include hz in
theorem ip7 : ip K (Zs K (Zs K (c1v K x))) x (L + 8) = (K.add (K.mul (K.add K.zero (x 1)) (x 2)) (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) K.zero) K.zero))) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K (c1v K x) (fun i => x (i + 2)) (L + 6) = _
  rw [show L + 6 = L + 5 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2]) _ (AVs.vsum K x [3]) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (K.add K.zero (x 1)) (x 2)) (AVs.psum K x L [0, 2] [3])) = _; rfl

include hz in
theorem ip8 : ip K x (Zs K (c1v K x)) (L + 8) = (K.add (K.mul (x 1) (K.add K.zero (x 1))) (K.add (K.add (K.add (Rk K x L 2) (K.neg K.zero)) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))))) K.zero)) K.zero)) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (c1v K x) (L + 7) = _
  rw [show L + 7 = L + 6 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [2]) _ (AVs.vsum K x [0, 2]) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (K.add K.zero (x 1))) (AVs.psum K x L [2] [0, 2])) = _; rfl

include hz in
theorem ip9 : ip K (Zs K x) (Zs K (pv2 K x)) (L + 8) = (K.add (K.mul (x 0) (x 2)) (K.add (K.mul (x 1) (K.add (x 1) (x 3))) (K.add (K.add (K.add (Rk K x L 2) (K.neg K.zero)) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_zz]
  show ip K x (pv2 K x) (L + 7) = _
  rw [show L + 7 = L + 5 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [2]) _ (AVs.vsum K x [0, 2, 4]) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 2)) (K.add (K.mul (x 1) (K.add (x 1) (x 3))) (AVs.psum K x L [2] [0, 2, 4]))) = _; rfl

include hz in
theorem ip10 : ip K x (Zs K (pv2 K x)) (L + 8) = (K.add (K.mul (x 1) (x 2)) (K.add (K.mul (x 2) (K.add (x 1) (x 3))) (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (pv2 K x) (L + 7) = _
  rw [show L + 7 = L + 5 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [0, 2, 4]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 2)) (K.add (K.mul (x 2) (K.add (x 1) (x 3))) (AVs.psum K x L [3] [0, 2, 4]))) = _; rfl

include hz in
theorem ip11 : ip K (Zs K x) (Zs K (c1v K x)) (L + 8) = (K.add (K.mul (x 0) (K.add K.zero (x 1))) (K.add (K.add (K.add (Rk K x L 1) (K.neg K.zero)) (K.add (K.add (Rk K x L 1) (K.neg (K.add K.zero (K.mul (x 0) (x 1))))) K.zero)) K.zero)) := by
  show ip K _ _ (L + 7 + 1) = _; rw [ip_zz]
  show ip K x (c1v K x) (L + 7) = _
  rw [show L + 7 = L + 6 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [1]) _ (AVs.vsum K x [0, 2]) (fun i => by show (x (i + 1)) = (K.add (x (i + 1)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (K.add K.zero (x 1))) (AVs.psum K x L [1] [0, 2])) = _; rfl

include hz in
theorem ip12 : ip K x (c1v K x) (L + 8) = (K.add (K.mul (x 0) (K.add K.zero (x 1))) (K.add (K.add (K.add (Rk K x L 1) (K.neg K.zero)) (K.add (K.add (Rk K x L 1) (K.neg (K.add K.zero (K.mul (x 0) (x 1))))) K.zero)) K.zero)) := by
  show ip K x (c1v K x) (L + 8) = _
  rw [show L + 8 = L + 7 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [1]) _ (AVs.vsum K x [0, 2]) (fun i => by show (x (i + 1)) = (K.add (x (i + 1)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (K.add K.zero (x 1))) (AVs.psum K x L [1] [0, 2])) = _; rfl

include hz in
theorem ip13 : ip K x (pv2 K x) (L + 8) = (K.add (K.mul (x 0) (x 2)) (K.add (K.mul (x 1) (K.add (x 1) (x 3))) (K.add (K.add (K.add (Rk K x L 2) (K.neg K.zero)) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) K.zero))) K.zero))) := by
  show ip K x (pv2 K x) (L + 8) = _
  rw [show L + 8 = L + 6 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [2]) _ (AVs.vsum K x [0, 2, 4]) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 2)) (K.add (K.mul (x 1) (K.add (x 1) (x 3))) (AVs.psum K x L [2] [0, 2, 4]))) = _; rfl

include hz in
theorem ip14 : ip K x (pv3 K x) (L + 8) = (K.add (K.mul (x 0) (x 3)) (K.add (K.mul (x 1) (K.add (x 2) (x 4))) (K.add (K.mul (x 2) (K.add (K.add (x 1) (x 3)) (x 5))) (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))))) K.zero)))) K.zero)))) := by
  show ip K x (pv3 K x) (L + 8) = _
  rw [show L + 8 = L + 5 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [0, 2, 4, 6]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 3)) (K.add (K.mul (x 1) (K.add (x 2) (x 4))) (K.add (K.mul (x 2) (K.add (K.add (x 1) (x 3)) (x 5))) (AVs.psum K x L [3] [0, 2, 4, 6])))) = _; rfl

include hz in
theorem ident : K.add (K.mul (LibRing.castN K 8) (K.mul (ip K x (pv2 K x) (L + 8)) (ip K x (pv2 K x) (L + 8)))) (K.neg (K.mul (LibRing.castN K 9) (K.mul (ip K x (c1v K x) (L + 8)) (ip K x (pv3 K x) (L + 8))))) = (K.add (K.mul (LibRing.castN K 8) (K.add (K.mul (ip K (Zs K (Zs K (Zs K x))) (Zs K x) (L + 8)) (ip K (Zs K (Zs K x)) x (L + 8))) (K.neg (K.mul (ip K (Zs K (Zs K (Zs K x))) x (L + 8)) (ip K (Zs K (Zs K x)) (Zs K x) (L + 8)))))) (K.add (K.mul (LibRing.castN K 4) (K.add (K.mul (ip K (Zs K (Zs K (Zs K x))) (Zs K x) (L + 8)) (ip K (Zs K (c1v K x)) x (L + 8))) (K.neg (K.mul (ip K (Zs K (Zs K (Zs K x))) x (L + 8)) (ip K (Zs K (c1v K x)) (Zs K x) (L + 8)))))) (K.add (K.mul (LibRing.castN K 4) (K.add (K.mul (ip K (Zs K (Zs K x)) x (L + 8)) (ip K (Zs K (Zs K (c1v K x))) (Zs K x) (L + 8))) (K.neg (K.mul (ip K (Zs K (Zs K x)) (Zs K x) (L + 8)) (ip K (Zs K (Zs K (c1v K x))) x (L + 8)))))) (K.add (K.mul (LibRing.castN K 8) (K.add (K.mul (ip K x (Zs K (c1v K x)) (L + 8)) (ip K (Zs K x) (Zs K (pv2 K x)) (L + 8))) (K.neg (K.mul (ip K x (Zs K (pv2 K x)) (L + 8)) (ip K (Zs K x) (Zs K (c1v K x)) (L + 8)))))) K.zero)))) := by
  rw [ip0 K x L hz, ip1 K x L hz, ip2 K x L hz, ip3 K x L hz, ip4 K x L hz, ip5 K x L hz, ip6 K x L hz, ip7 K x L hz, ip8 K x L hz, ip9 K x L hz, ip10 K x L hz, ip11 K x L hz, ip12 K x L hz, ip13 K x L hz, ip14 K x L hz]
  ring_z

end ident

section signs

variable (O : ORing K) (x : Nat → R) (hx : ∀ j, O.le K.zero (x j))
  (hT : ∀ a w, O.le K.zero (K.add (K.mul (Zs K x (a + 1)) (Zs K x (a + w))) (K.neg (K.mul (Zs K x a) (Zs K x (a + w + 1))))))
  (hD : ∀ a k, O.le K.zero (Window.Dl K (Zs K x) a (a + k)))

include hx hT hD in
theorem sg0 (i w : Nat) : O.le K.zero (K.neg (Lagrange.minor K (Zs K (Zs K (Zs K x))) (Zs K (Zs K x)) i (i + w + 1))) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.neg (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero))))
      exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (1))) (K.neg (K.mul K.zero K.zero))))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (2))) (K.neg (K.mul (Zs K x (1)) K.zero))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          rw [show 0 + (w + 1 + 1 + 1) + 1 = w + 4 by lib_nat]
          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 3))) (K.neg (K.mul (Zs K x (w + 2)) K.zero))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (1))) (K.neg (K.mul K.zero K.zero))))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (2))) (K.neg (K.mul (Zs K x (1)) K.zero))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (3))) (K.neg (K.mul (Zs K x (2)) K.zero))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            rw [show 0 + 1 + (w + 1 + 1 + 1) + 1 = w + 5 by lib_nat]
            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 4))) (K.neg (K.mul (Zs K x (w + 3)) K.zero))))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (2))) (K.neg (K.mul (Zs K x (1)) (Zs K x (1))))))
          have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (1))) := O.mul_nonneg _ _ (hx (0)) (hx (0))
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (3))) (K.neg (K.mul (Zs K x (2)) (Zs K x (1))))))
            have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (0)) (hx (1))
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (4))) (K.neg (K.mul (Zs K x (3)) (Zs K x (1))))))
              have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (0)) (hx (2))
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              rw [show 0 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 6 by lib_nat]
              show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 5))) (K.neg (K.mul (Zs K x (w + 4)) (Zs K x (1))))))
              have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (w + 4))) := O.mul_nonneg _ _ (hx (0)) (hx (w + 3))
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (3))) (K.neg (K.mul (Zs K x (2)) (Zs K x (2))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (3))) (K.neg (K.mul (Zs K x (2)) (Zs K x (2)))))) := by
              have h := A2.mk K O x hT 1 (0) (0)
              try rw [show (0) + (0) + 1 + 1 = 2 by lib_nat] at h
              try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
              try rw [show (0) + 1 = 1 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (4))) (K.neg (K.mul (Zs K x (3)) (Zs K x (2))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (4))) (K.neg (K.mul (Zs K x (2)) (Zs K x (3)))))) := by
                have h := A2.mk K O x hT 2 (0) (0)
                try rw [show (0) + (0) + 1 + 2 = 3 by lib_nat] at h
                try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                try rw [show (0) + 2 = 2 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (5))) (K.neg (K.mul (Zs K x (4)) (Zs K x (2))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (5))) (K.neg (K.mul (Zs K x (2)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT 3 (0) (0)
                  try rw [show (0) + (0) + 1 + 3 = 4 by lib_nat] at h
                  try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                  try rw [show (0) + 3 = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 7 by lib_nat]
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 6))) (K.neg (K.mul (Zs K x (w + 5)) (Zs K x (2))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 6))) (K.neg (K.mul (Zs K x (w + 5)) (Zs K x (2)))))) := by
                  have h := A2.mk K O x hT 1 (0) (w + 3)
                  try rw [show (0) + (w + 3) + 1 + 1 = w + 5 by lib_nat] at h
                  try rw [show (0) + (w + 3) + 1 = w + 4 by lib_nat] at h
                  try rw [show (0) + 1 = 1 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ a =>
          cases w with
          | zero =>
            rw [show a + 1 + 1 + 1 + 1 + 0 + 1 = a + 5 by lib_nat]
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 4))) (K.neg (K.mul (Zs K x (a + 3)) (Zs K x (a + 3))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 4))) (K.neg (K.mul (Zs K x (a + 3)) (Zs K x (a + 3)))))) := by
              have h := A2.mk K O x hT 1 (a + 1) (0)
              try rw [show (a + 1) + (0) + 1 + 1 = a + 3 by lib_nat] at h
              try rw [show (a + 1) + (0) + 1 = a + 2 by lib_nat] at h
              try rw [show (a + 1) + 1 = a + 2 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              rw [show a + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 6 by lib_nat]
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 5))) (K.neg (K.mul (Zs K x (a + 4)) (Zs K x (a + 3))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 5))) (K.neg (K.mul (Zs K x (a + 3)) (Zs K x (a + 4)))))) := by
                have h := A2.mk K O x hT 2 (a + 1) (0)
                try rw [show (a + 1) + (0) + 1 + 2 = a + 4 by lib_nat] at h
                try rw [show (a + 1) + (0) + 1 = a + 2 by lib_nat] at h
                try rw [show (a + 1) + 2 = a + 3 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                rw [show a + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 7 by lib_nat]
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 6))) (K.neg (K.mul (Zs K x (a + 5)) (Zs K x (a + 3))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 6))) (K.neg (K.mul (Zs K x (a + 3)) (Zs K x (a + 5)))))) := by
                  have h := A2.mk K O x hT 3 (a + 1) (0)
                  try rw [show (a + 1) + (0) + 1 + 3 = a + 5 by lib_nat] at h
                  try rw [show (a + 1) + (0) + 1 = a + 2 by lib_nat] at h
                  try rw [show (a + 1) + 3 = a + 4 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                rw [show a + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = a + w + 8 by lib_nat]
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + w + 7))) (K.neg (K.mul (Zs K x (a + w + 6)) (Zs K x (a + 3))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + w + 7))) (K.neg (K.mul (Zs K x (a + w + 6)) (Zs K x (a + 3)))))) := by
                  have h := A2.mk K O x hT 1 (a + 1) (w + 3)
                  try rw [show (a + 1) + (w + 3) + 1 + 1 = a + w + 6 by lib_nat] at h
                  try rw [show (a + 1) + (w + 3) + 1 = a + w + 5 by lib_nat] at h
                  try rw [show (a + 1) + 1 = a + 2 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)

include hx hT hD in
theorem sg1 (i w : Nat) : O.le K.zero (K.neg (Lagrange.minor K (Zs K x) x i (i + w + 1))) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (2))) (K.neg (K.mul (Zs K x (1)) (Zs K x (1))))))
      have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (1))) := O.mul_nonneg _ _ (hx (0)) (hx (0))
      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (3))) (K.neg (K.mul (Zs K x (2)) (Zs K x (1))))))
        have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (0)) (hx (1))
        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (4))) (K.neg (K.mul (Zs K x (3)) (Zs K x (1))))))
          have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (0)) (hx (2))
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          rw [show 0 + (w + 1 + 1 + 1) + 1 = w + 4 by lib_nat]
          show O.le K.zero (K.neg (K.add (K.mul K.zero (Zs K x (w + 5))) (K.neg (K.mul (Zs K x (w + 4)) (Zs K x (1))))))
          have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (w + 4))) := O.mul_nonneg _ _ (hx (0)) (hx (w + 3))
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (3))) (K.neg (K.mul (Zs K x (2)) (Zs K x (2))))))
        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (3))) (K.neg (K.mul (Zs K x (2)) (Zs K x (2)))))) := by
          have h := A2.mk K O x hT 1 (0) (0)
          try rw [show (0) + (0) + 1 + 1 = 2 by lib_nat] at h
          try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
          try rw [show (0) + 1 = 1 by lib_nat] at h
          exact A2.nn_of_nonpos_neg K O _ h
        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (4))) (K.neg (K.mul (Zs K x (3)) (Zs K x (2))))))
          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (4))) (K.neg (K.mul (Zs K x (2)) (Zs K x (3)))))) := by
            have h := A2.mk K O x hT 2 (0) (0)
            try rw [show (0) + (0) + 1 + 2 = 3 by lib_nat] at h
            try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
            try rw [show (0) + 2 = 2 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (5))) (K.neg (K.mul (Zs K x (4)) (Zs K x (2))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (5))) (K.neg (K.mul (Zs K x (2)) (Zs K x (4)))))) := by
              have h := A2.mk K O x hT 3 (0) (0)
              try rw [show (0) + (0) + 1 + 3 = 4 by lib_nat] at h
              try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
              try rw [show (0) + 3 = 3 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            rw [show 0 + 1 + (w + 1 + 1 + 1) + 1 = w + 5 by lib_nat]
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 6))) (K.neg (K.mul (Zs K x (w + 5)) (Zs K x (2))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 6))) (K.neg (K.mul (Zs K x (w + 5)) (Zs K x (2)))))) := by
              have h := A2.mk K O x hT 1 (0) (w + 3)
              try rw [show (0) + (w + 3) + 1 + 1 = w + 5 by lib_nat] at h
              try rw [show (0) + (w + 3) + 1 = w + 4 by lib_nat] at h
              try rw [show (0) + 1 = 1 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (4))) (K.neg (K.mul (Zs K x (3)) (Zs K x (3))))))
          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (4))) (K.neg (K.mul (Zs K x (3)) (Zs K x (3)))))) := by
            have h := A2.mk K O x hT 1 (1) (0)
            try rw [show (1) + (0) + 1 + 1 = 3 by lib_nat] at h
            try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
            try rw [show (1) + 1 = 2 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (5))) (K.neg (K.mul (Zs K x (4)) (Zs K x (3))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (5))) (K.neg (K.mul (Zs K x (3)) (Zs K x (4)))))) := by
              have h := A2.mk K O x hT 2 (1) (0)
              try rw [show (1) + (0) + 1 + 2 = 4 by lib_nat] at h
              try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
              try rw [show (1) + 2 = 3 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (6))) (K.neg (K.mul (Zs K x (5)) (Zs K x (3))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (6))) (K.neg (K.mul (Zs K x (3)) (Zs K x (5)))))) := by
                have h := A2.mk K O x hT 3 (1) (0)
                try rw [show (1) + (0) + 1 + 3 = 5 by lib_nat] at h
                try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
                try rw [show (1) + 3 = 4 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              rw [show 0 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 6 by lib_nat]
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 7))) (K.neg (K.mul (Zs K x (w + 6)) (Zs K x (3))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 7))) (K.neg (K.mul (Zs K x (w + 6)) (Zs K x (3)))))) := by
                have h := A2.mk K O x hT 1 (1) (w + 3)
                try rw [show (1) + (w + 3) + 1 + 1 = w + 6 by lib_nat] at h
                try rw [show (1) + (w + 3) + 1 = w + 5 by lib_nat] at h
                try rw [show (1) + 1 = 2 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (5))) (K.neg (K.mul (Zs K x (4)) (Zs K x (4))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (5))) (K.neg (K.mul (Zs K x (4)) (Zs K x (4)))))) := by
              have h := A2.mk K O x hT 1 (2) (0)
              try rw [show (2) + (0) + 1 + 1 = 4 by lib_nat] at h
              try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
              try rw [show (2) + 1 = 3 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (6))) (K.neg (K.mul (Zs K x (5)) (Zs K x (4))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (6))) (K.neg (K.mul (Zs K x (4)) (Zs K x (5)))))) := by
                have h := A2.mk K O x hT 2 (2) (0)
                try rw [show (2) + (0) + 1 + 2 = 5 by lib_nat] at h
                try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                try rw [show (2) + 2 = 4 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (7))) (K.neg (K.mul (Zs K x (6)) (Zs K x (4))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (7))) (K.neg (K.mul (Zs K x (4)) (Zs K x (6)))))) := by
                  have h := A2.mk K O x hT 3 (2) (0)
                  try rw [show (2) + (0) + 1 + 3 = 6 by lib_nat] at h
                  try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                  try rw [show (2) + 3 = 5 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 7 by lib_nat]
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 8))) (K.neg (K.mul (Zs K x (w + 7)) (Zs K x (4))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 8))) (K.neg (K.mul (Zs K x (w + 7)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT 1 (2) (w + 3)
                  try rw [show (2) + (w + 3) + 1 + 1 = w + 7 by lib_nat] at h
                  try rw [show (2) + (w + 3) + 1 = w + 6 by lib_nat] at h
                  try rw [show (2) + 1 = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ a =>
          cases w with
          | zero =>
            rw [show a + 1 + 1 + 1 + 1 + 0 + 1 = a + 5 by lib_nat]
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + 6))) (K.neg (K.mul (Zs K x (a + 5)) (Zs K x (a + 5))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + 6))) (K.neg (K.mul (Zs K x (a + 5)) (Zs K x (a + 5)))))) := by
              have h := A2.mk K O x hT 1 (a + 3) (0)
              try rw [show (a + 3) + (0) + 1 + 1 = a + 5 by lib_nat] at h
              try rw [show (a + 3) + (0) + 1 = a + 4 by lib_nat] at h
              try rw [show (a + 3) + 1 = a + 4 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              rw [show a + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 6 by lib_nat]
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + 7))) (K.neg (K.mul (Zs K x (a + 6)) (Zs K x (a + 5))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + 7))) (K.neg (K.mul (Zs K x (a + 5)) (Zs K x (a + 6)))))) := by
                have h := A2.mk K O x hT 2 (a + 3) (0)
                try rw [show (a + 3) + (0) + 1 + 2 = a + 6 by lib_nat] at h
                try rw [show (a + 3) + (0) + 1 = a + 4 by lib_nat] at h
                try rw [show (a + 3) + 2 = a + 5 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                rw [show a + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 7 by lib_nat]
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + 8))) (K.neg (K.mul (Zs K x (a + 7)) (Zs K x (a + 5))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + 8))) (K.neg (K.mul (Zs K x (a + 5)) (Zs K x (a + 7)))))) := by
                  have h := A2.mk K O x hT 3 (a + 3) (0)
                  try rw [show (a + 3) + (0) + 1 + 3 = a + 7 by lib_nat] at h
                  try rw [show (a + 3) + (0) + 1 = a + 4 by lib_nat] at h
                  try rw [show (a + 3) + 3 = a + 6 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                rw [show a + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = a + w + 8 by lib_nat]
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + w + 9))) (K.neg (K.mul (Zs K x (a + w + 8)) (Zs K x (a + 5))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + w + 9))) (K.neg (K.mul (Zs K x (a + w + 8)) (Zs K x (a + 5)))))) := by
                  have h := A2.mk K O x hT 1 (a + 3) (w + 3)
                  try rw [show (a + 3) + (w + 3) + 1 + 1 = a + w + 8 by lib_nat] at h
                  try rw [show (a + 3) + (w + 3) + 1 = a + w + 7 by lib_nat] at h
                  try rw [show (a + 3) + 1 = a + 4 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)

include hx hT hD in
theorem sg2 (i w : Nat) : O.le K.zero (K.neg (Lagrange.minor K (Zs K (Zs K (Zs K x))) (Zs K (c1v K x)) i (i + w + 1))) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add K.zero (Zs K x (2)))) (K.neg (K.mul K.zero K.zero))))
      exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (1)) (Zs K x (3)))) (K.neg (K.mul K.zero K.zero))))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (1)) K.zero))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          rw [show 0 + (w + 1 + 1 + 1) + 1 = w + 4 by lib_nat]
          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (w + 3)) (Zs K x (w + 5)))) (K.neg (K.mul (Zs K x (w + 2)) K.zero))))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (1)) (Zs K x (3)))) (K.neg (K.mul K.zero (K.add K.zero (Zs K x (2)))))))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (1)) (K.add K.zero (Zs K x (2)))))))
          have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (0)) (hx (1))
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (2)) (K.add K.zero (Zs K x (2)))))))
            have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (1)) (hx (1))
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            rw [show 0 + 1 + (w + 1 + 1 + 1) + 1 = w + 5 by lib_nat]
            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (w + 4)) (Zs K x (w + 6)))) (K.neg (K.mul (Zs K x (w + 3)) (K.add K.zero (Zs K x (2)))))))
            have t0 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (w + 3))) := O.mul_nonneg _ _ (hx (1)) (hx (w + 2))
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (1)) (K.add (Zs K x (1)) (Zs K x (3)))))))
          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (2))))) := A1.Dn K O x hD (0) (1) (0) (1) (2) (1) (2) (3) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (1)) (hx (1))
          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (2)) (K.add (Zs K x (1)) (Zs K x (3)))))))
            have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (0)) (hx (1))
            have t1 : O.le K.zero (K.mul (Zs K x (2)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (1)) (hx (2))
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (3)) (K.add (Zs K x (1)) (Zs K x (3)))))))
              have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (0)) (hx (2))
              have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (2)) (hx (2))
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
            | succ w =>
              rw [show 0 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 6 by lib_nat]
              show O.le K.zero (K.neg (K.add (K.mul K.zero (K.add (Zs K x (w + 5)) (Zs K x (w + 7)))) (K.neg (K.mul (Zs K x (w + 4)) (K.add (Zs K x (1)) (Zs K x (3)))))))
              have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (w + 4))) := O.mul_nonneg _ _ (hx (0)) (hx (w + 3))
              have t1 : O.le K.zero (K.mul (Zs K x (3)) (Zs K x (w + 4))) := O.mul_nonneg _ _ (hx (2)) (hx (w + 3))
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (2)) (K.add (Zs K x (2)) (Zs K x (4)))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (5))) (K.neg (K.mul (Zs K x (3)) (Zs K x (3)))))) := by
              have h := A2.mk K O x hT 2 (0) (1)
              try rw [show (0) + (1) + 1 + 2 = 4 by lib_nat] at h
              try rw [show (0) + (1) + 1 = 2 by lib_nat] at h
              try rw [show (0) + 2 = 2 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (3))))) := A1.Dn K O x hD (1) (1) (1) (2) (3) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (3)) (K.add (Zs K x (2)) (Zs K x (4)))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (4))) (K.neg (K.mul (Zs K x (2)) (Zs K x (3)))))) := by
                have h := A2.mk K O x hT 2 (0) (0)
                try rw [show (0) + (0) + 1 + 2 = 3 by lib_nat] at h
                try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                try rw [show (0) + 2 = 2 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (6))) (K.neg (K.mul (Zs K x (3)) (Zs K x (4)))))) := by
                have h := A2.mk K O x hT 3 (0) (1)
                try rw [show (0) + (1) + 1 + 3 = 5 by lib_nat] at h
                try rw [show (0) + (1) + 1 = 2 by lib_nat] at h
                try rw [show (0) + 3 = 3 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (5)) (Zs K x (7)))) (K.neg (K.mul (Zs K x (4)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (5))) (K.neg (K.mul (Zs K x (2)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT 3 (0) (0)
                  try rw [show (0) + (0) + 1 + 3 = 4 by lib_nat] at h
                  try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
                  try rw [show (0) + 3 = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (7))) (K.neg (K.mul (Zs K x (4)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT 3 (0) (2)
                  try rw [show (0) + (2) + 1 + 3 = 6 by lib_nat] at h
                  try rw [show (0) + (2) + 1 = 3 by lib_nat] at h
                  try rw [show (0) + 3 = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
              | succ w =>
                rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 7 by lib_nat]
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (w + 6)) (Zs K x (w + 8)))) (K.neg (K.mul (Zs K x (w + 5)) (K.add (Zs K x (2)) (Zs K x (4)))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 6))) (K.neg (K.mul (Zs K x (w + 5)) (Zs K x (2)))))) := by
                  have h := A2.mk K O x hT 1 (0) (w + 3)
                  try rw [show (0) + (w + 3) + 1 + 1 = w + 5 by lib_nat] at h
                  try rw [show (0) + (w + 3) + 1 = w + 4 by lib_nat] at h
                  try rw [show (0) + 1 = 1 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 8))) (K.neg (K.mul (Zs K x (w + 5)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT 3 (0) (w + 3)
                  try rw [show (0) + (w + 3) + 1 + 3 = w + 7 by lib_nat] at h
                  try rw [show (0) + (w + 3) + 1 = w + 4 by lib_nat] at h
                  try rw [show (0) + 3 = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
        | succ a =>
          cases w with
          | zero =>
            rw [show a + 1 + 1 + 1 + 1 + 0 + 1 = a + 5 by lib_nat]
            show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (K.add (Zs K x (a + 4)) (Zs K x (a + 6)))) (K.neg (K.mul (Zs K x (a + 3)) (K.add (Zs K x (a + 3)) (Zs K x (a + 5)))))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 6))) (K.neg (K.mul (Zs K x (a + 4)) (Zs K x (a + 4)))))) := by
              have h := A2.mk K O x hT 2 (a + 1) (1)
              try rw [show (a + 1) + (1) + 1 + 2 = a + 5 by lib_nat] at h
              try rw [show (a + 1) + (1) + 1 = a + 3 by lib_nat] at h
              try rw [show (a + 1) + 2 = a + 3 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 4))))) := A1.Dn K O x hD (a + 2) (1) (a + 2) (a + 3) (a + 4) (a + 3) (a + 4) (a + 5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              rw [show a + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 6 by lib_nat]
              show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (K.add (Zs K x (a + 5)) (Zs K x (a + 7)))) (K.neg (K.mul (Zs K x (a + 4)) (K.add (Zs K x (a + 3)) (Zs K x (a + 5)))))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 5))) (K.neg (K.mul (Zs K x (a + 3)) (Zs K x (a + 4)))))) := by
                have h := A2.mk K O x hT 2 (a + 1) (0)
                try rw [show (a + 1) + (0) + 1 + 2 = a + 4 by lib_nat] at h
                try rw [show (a + 1) + (0) + 1 = a + 2 by lib_nat] at h
                try rw [show (a + 1) + 2 = a + 3 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 7))) (K.neg (K.mul (Zs K x (a + 4)) (Zs K x (a + 5)))))) := by
                have h := A2.mk K O x hT 3 (a + 1) (1)
                try rw [show (a + 1) + (1) + 1 + 3 = a + 6 by lib_nat] at h
                try rw [show (a + 1) + (1) + 1 = a + 3 by lib_nat] at h
                try rw [show (a + 1) + 3 = a + 4 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                rw [show a + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 7 by lib_nat]
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (K.add (Zs K x (a + 6)) (Zs K x (a + 8)))) (K.neg (K.mul (Zs K x (a + 5)) (K.add (Zs K x (a + 3)) (Zs K x (a + 5)))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 6))) (K.neg (K.mul (Zs K x (a + 3)) (Zs K x (a + 5)))))) := by
                  have h := A2.mk K O x hT 3 (a + 1) (0)
                  try rw [show (a + 1) + (0) + 1 + 3 = a + 5 by lib_nat] at h
                  try rw [show (a + 1) + (0) + 1 = a + 2 by lib_nat] at h
                  try rw [show (a + 1) + 3 = a + 4 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + 8))) (K.neg (K.mul (Zs K x (a + 5)) (Zs K x (a + 5)))))) := by
                  have h := A2.mk K O x hT 3 (a + 1) (2)
                  try rw [show (a + 1) + (2) + 1 + 3 = a + 7 by lib_nat] at h
                  try rw [show (a + 1) + (2) + 1 = a + 4 by lib_nat] at h
                  try rw [show (a + 1) + 3 = a + 4 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
              | succ w =>
                rw [show a + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = a + w + 8 by lib_nat]
                show O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (K.add (Zs K x (a + w + 7)) (Zs K x (a + w + 9)))) (K.neg (K.mul (Zs K x (a + w + 6)) (K.add (Zs K x (a + 3)) (Zs K x (a + 5)))))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + w + 7))) (K.neg (K.mul (Zs K x (a + w + 6)) (Zs K x (a + 3)))))) := by
                  have h := A2.mk K O x hT 1 (a + 1) (w + 3)
                  try rw [show (a + 1) + (w + 3) + 1 + 1 = a + w + 6 by lib_nat] at h
                  try rw [show (a + 1) + (w + 3) + 1 = a + w + 5 by lib_nat] at h
                  try rw [show (a + 1) + 1 = a + 2 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                have t1 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 2)) (Zs K x (a + w + 9))) (K.neg (K.mul (Zs K x (a + w + 6)) (Zs K x (a + 5)))))) := by
                  have h := A2.mk K O x hT 3 (a + 1) (w + 3)
                  try rw [show (a + 1) + (w + 3) + 1 + 3 = a + w + 8 by lib_nat] at h
                  try rw [show (a + 1) + (w + 3) + 1 = a + w + 5 by lib_nat] at h
                  try rw [show (a + 1) + 3 = a + 4 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)

include hx hT hD in
theorem sg3 (i w : Nat) : O.le K.zero (Lagrange.minor K (Zs K (Zs K x)) (Zs K (Zs K (c1v K x))) i (i + w + 1)) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)))
      exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.add (K.mul K.zero (K.add K.zero (Zs K x (2)))) (K.neg (K.mul (Zs K x (1)) K.zero)))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (1)) (Zs K x (3)))) (K.neg (K.mul (Zs K x (2)) K.zero)))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          rw [show 0 + (w + 1 + 1 + 1) + 1 = w + 4 by lib_nat]
          show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (w + 2)) (Zs K x (w + 4)))) (K.neg (K.mul (Zs K x (w + 3)) K.zero)))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.add (K.mul K.zero (K.add K.zero (Zs K x (2)))) (K.neg (K.mul (Zs K x (1)) K.zero)))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (1)) (Zs K x (3)))) (K.neg (K.mul (Zs K x (2)) K.zero)))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (3)) K.zero)))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
          | succ w =>
            rw [show 0 + 1 + (w + 1 + 1 + 1) + 1 = w + 5 by lib_nat]
            show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (w + 3)) (Zs K x (w + 5)))) (K.neg (K.mul (Zs K x (w + 4)) K.zero)))
            exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (1)) (Zs K x (3)))) (K.neg (K.mul (Zs K x (2)) (K.add K.zero (Zs K x (2))))))
          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (2))))) := A1.Dn K O x hD (0) (1) (0) (1) (2) (1) (2) (3) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (3)) (K.add K.zero (Zs K x (2))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (3))))) := A1.Dn K O x hD (0) (2) (0) (1) (2) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (4)) (K.add K.zero (Zs K x (2))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (4))))) := A1.Dn K O x hD (0) (3) (0) (1) (2) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              rw [show 0 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 6 by lib_nat]
              show O.le K.zero (K.add (K.mul (Zs K x (1)) (K.add (Zs K x (w + 4)) (Zs K x (w + 6)))) (K.neg (K.mul (Zs K x (w + 5)) (K.add K.zero (Zs K x (2))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 4)) (Zs K x (w + 6))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (w + 5))))) := A1.Dn K O x hD (0) (w + 4) (0) (1) (2) (w + 4) (w + 5) (w + 6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (Zs K x (3)) (K.add (Zs K x (1)) (Zs K x (3))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (3))))) := A1.Dn K O x hD (1) (1) (1) (2) (3) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (3)) (Zs K x (5)))) (K.neg (K.mul (Zs K x (4)) (K.add (Zs K x (1)) (Zs K x (3))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (4))))) := A1.Dn K O x hD (1) (2) (1) (2) (3) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (4)) (Zs K x (6)))) (K.neg (K.mul (Zs K x (5)) (K.add (Zs K x (1)) (Zs K x (3))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))))) := A1.Dn K O x hD (1) (3) (1) (2) (3) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 7 by lib_nat]
                show O.le K.zero (K.add (K.mul (Zs K x (2)) (K.add (Zs K x (w + 5)) (Zs K x (w + 7)))) (K.neg (K.mul (Zs K x (w + 6)) (K.add (Zs K x (1)) (Zs K x (3))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 5)) (Zs K x (w + 7))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (w + 6))))) := A1.Dn K O x hD (1) (w + 4) (1) (2) (3) (w + 5) (w + 6) (w + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ a =>
          cases w with
          | zero =>
            rw [show a + 1 + 1 + 1 + 1 + 0 + 1 = a + 5 by lib_nat]
            show O.le K.zero (K.add (K.mul (Zs K x (a + 3)) (K.add (Zs K x (a + 3)) (Zs K x (a + 5)))) (K.neg (K.mul (Zs K x (a + 4)) (K.add (Zs K x (a + 2)) (Zs K x (a + 4))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 4))))) := A1.Dn K O x hD (a + 2) (1) (a + 2) (a + 3) (a + 4) (a + 3) (a + 4) (a + 5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              rw [show a + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 6 by lib_nat]
              show O.le K.zero (K.add (K.mul (Zs K x (a + 3)) (K.add (Zs K x (a + 4)) (Zs K x (a + 6)))) (K.neg (K.mul (Zs K x (a + 5)) (K.add (Zs K x (a + 2)) (Zs K x (a + 4))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 4)) (Zs K x (a + 6))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 5))))) := A1.Dn K O x hD (a + 2) (2) (a + 2) (a + 3) (a + 4) (a + 4) (a + 5) (a + 6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                rw [show a + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 7 by lib_nat]
                show O.le K.zero (K.add (K.mul (Zs K x (a + 3)) (K.add (Zs K x (a + 5)) (Zs K x (a + 7)))) (K.neg (K.mul (Zs K x (a + 6)) (K.add (Zs K x (a + 2)) (Zs K x (a + 4))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 5)) (Zs K x (a + 7))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 6))))) := A1.Dn K O x hD (a + 2) (3) (a + 2) (a + 3) (a + 4) (a + 5) (a + 6) (a + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                rw [show a + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = a + w + 8 by lib_nat]
                show O.le K.zero (K.add (K.mul (Zs K x (a + 3)) (K.add (Zs K x (a + w + 6)) (Zs K x (a + w + 8)))) (K.neg (K.mul (Zs K x (a + w + 7)) (K.add (Zs K x (a + 2)) (Zs K x (a + 4))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + w + 6)) (Zs K x (a + w + 8))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + w + 7))))) := A1.Dn K O x hD (a + 2) (w + 4) (a + 2) (a + 3) (a + 4) (a + w + 6) (a + w + 7) (a + w + 8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)

include hx hT hD in
theorem sg4 (i w : Nat) : O.le K.zero (Lagrange.minor K x (Zs K x) i (i + w + 1)) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.add (K.mul (Zs K x (1)) (Zs K x (1))) (K.neg (K.mul (Zs K x (2)) K.zero)))
      have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (1))) := O.mul_nonneg _ _ (hx (0)) (hx (0))
      exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.add (K.mul (Zs K x (1)) (Zs K x (2))) (K.neg (K.mul (Zs K x (3)) K.zero)))
        have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (2))) := O.mul_nonneg _ _ (hx (0)) (hx (1))
        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul (Zs K x (1)) (Zs K x (3))) (K.neg (K.mul (Zs K x (4)) K.zero)))
          have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (3))) := O.mul_nonneg _ _ (hx (0)) (hx (2))
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          rw [show 0 + (w + 1 + 1 + 1) + 1 = w + 4 by lib_nat]
          show O.le K.zero (K.add (K.mul (Zs K x (1)) (Zs K x (w + 4))) (K.neg (K.mul (Zs K x (w + 5)) K.zero)))
          have t0 : O.le K.zero (K.mul (Zs K x (1)) (Zs K x (w + 4))) := O.mul_nonneg _ _ (hx (0)) (hx (w + 3))
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.add (K.mul (Zs K x (2)) (Zs K x (2))) (K.neg (K.mul (Zs K x (3)) (Zs K x (1)))))
        have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (3))) (K.neg (K.mul (Zs K x (2)) (Zs K x (2)))))) := by
          have h := A2.mk K O x hT 1 (0) (0)
          try rw [show (0) + (0) + 1 + 1 = 2 by lib_nat] at h
          try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
          try rw [show (0) + 1 = 1 by lib_nat] at h
          exact A2.nn_of_nonpos_neg K O _ h
        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul (Zs K x (2)) (Zs K x (3))) (K.neg (K.mul (Zs K x (4)) (Zs K x (1)))))
          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (4))) (K.neg (K.mul (Zs K x (2)) (Zs K x (3)))))) := by
            have h := A2.mk K O x hT 2 (0) (0)
            try rw [show (0) + (0) + 1 + 2 = 3 by lib_nat] at h
            try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
            try rw [show (0) + 2 = 2 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (Zs K x (2)) (Zs K x (4))) (K.neg (K.mul (Zs K x (5)) (Zs K x (1)))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (5))) (K.neg (K.mul (Zs K x (2)) (Zs K x (4)))))) := by
              have h := A2.mk K O x hT 3 (0) (0)
              try rw [show (0) + (0) + 1 + 3 = 4 by lib_nat] at h
              try rw [show (0) + (0) + 1 = 1 by lib_nat] at h
              try rw [show (0) + 3 = 3 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            rw [show 0 + 1 + (w + 1 + 1 + 1) + 1 = w + 5 by lib_nat]
            show O.le K.zero (K.add (K.mul (Zs K x (2)) (Zs K x (w + 5))) (K.neg (K.mul (Zs K x (w + 6)) (Zs K x (1)))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (1)) (Zs K x (w + 6))) (K.neg (K.mul (Zs K x (w + 5)) (Zs K x (2)))))) := by
              have h := A2.mk K O x hT 1 (0) (w + 3)
              try rw [show (0) + (w + 3) + 1 + 1 = w + 5 by lib_nat] at h
              try rw [show (0) + (w + 3) + 1 = w + 4 by lib_nat] at h
              try rw [show (0) + 1 = 1 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul (Zs K x (3)) (Zs K x (3))) (K.neg (K.mul (Zs K x (4)) (Zs K x (2)))))
          have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (4))) (K.neg (K.mul (Zs K x (3)) (Zs K x (3)))))) := by
            have h := A2.mk K O x hT 1 (1) (0)
            try rw [show (1) + (0) + 1 + 1 = 3 by lib_nat] at h
            try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
            try rw [show (1) + 1 = 2 by lib_nat] at h
            exact A2.nn_of_nonpos_neg K O _ h
          exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (Zs K x (3)) (Zs K x (4))) (K.neg (K.mul (Zs K x (5)) (Zs K x (2)))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (5))) (K.neg (K.mul (Zs K x (3)) (Zs K x (4)))))) := by
              have h := A2.mk K O x hT 2 (1) (0)
              try rw [show (1) + (0) + 1 + 2 = 4 by lib_nat] at h
              try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
              try rw [show (1) + 2 = 3 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul (Zs K x (3)) (Zs K x (5))) (K.neg (K.mul (Zs K x (6)) (Zs K x (2)))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (6))) (K.neg (K.mul (Zs K x (3)) (Zs K x (5)))))) := by
                have h := A2.mk K O x hT 3 (1) (0)
                try rw [show (1) + (0) + 1 + 3 = 5 by lib_nat] at h
                try rw [show (1) + (0) + 1 = 2 by lib_nat] at h
                try rw [show (1) + 3 = 4 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              rw [show 0 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 6 by lib_nat]
              show O.le K.zero (K.add (K.mul (Zs K x (3)) (Zs K x (w + 6))) (K.neg (K.mul (Zs K x (w + 7)) (Zs K x (2)))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (2)) (Zs K x (w + 7))) (K.neg (K.mul (Zs K x (w + 6)) (Zs K x (3)))))) := by
                have h := A2.mk K O x hT 1 (1) (w + 3)
                try rw [show (1) + (w + 3) + 1 + 1 = w + 6 by lib_nat] at h
                try rw [show (1) + (w + 3) + 1 = w + 5 by lib_nat] at h
                try rw [show (1) + 1 = 2 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (Zs K x (4)) (Zs K x (4))) (K.neg (K.mul (Zs K x (5)) (Zs K x (3)))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (5))) (K.neg (K.mul (Zs K x (4)) (Zs K x (4)))))) := by
              have h := A2.mk K O x hT 1 (2) (0)
              try rw [show (2) + (0) + 1 + 1 = 4 by lib_nat] at h
              try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
              try rw [show (2) + 1 = 3 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul (Zs K x (4)) (Zs K x (5))) (K.neg (K.mul (Zs K x (6)) (Zs K x (3)))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (6))) (K.neg (K.mul (Zs K x (4)) (Zs K x (5)))))) := by
                have h := A2.mk K O x hT 2 (2) (0)
                try rw [show (2) + (0) + 1 + 2 = 5 by lib_nat] at h
                try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                try rw [show (2) + 2 = 4 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.add (K.mul (Zs K x (4)) (Zs K x (6))) (K.neg (K.mul (Zs K x (7)) (Zs K x (3)))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (7))) (K.neg (K.mul (Zs K x (4)) (Zs K x (6)))))) := by
                  have h := A2.mk K O x hT 3 (2) (0)
                  try rw [show (2) + (0) + 1 + 3 = 6 by lib_nat] at h
                  try rw [show (2) + (0) + 1 = 3 by lib_nat] at h
                  try rw [show (2) + 3 = 5 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 7 by lib_nat]
                show O.le K.zero (K.add (K.mul (Zs K x (4)) (Zs K x (w + 7))) (K.neg (K.mul (Zs K x (w + 8)) (Zs K x (3)))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (3)) (Zs K x (w + 8))) (K.neg (K.mul (Zs K x (w + 7)) (Zs K x (4)))))) := by
                  have h := A2.mk K O x hT 1 (2) (w + 3)
                  try rw [show (2) + (w + 3) + 1 + 1 = w + 7 by lib_nat] at h
                  try rw [show (2) + (w + 3) + 1 = w + 6 by lib_nat] at h
                  try rw [show (2) + 1 = 3 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
        | succ a =>
          cases w with
          | zero =>
            rw [show a + 1 + 1 + 1 + 1 + 0 + 1 = a + 5 by lib_nat]
            show O.le K.zero (K.add (K.mul (Zs K x (a + 5)) (Zs K x (a + 5))) (K.neg (K.mul (Zs K x (a + 6)) (Zs K x (a + 4)))))
            have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + 6))) (K.neg (K.mul (Zs K x (a + 5)) (Zs K x (a + 5)))))) := by
              have h := A2.mk K O x hT 1 (a + 3) (0)
              try rw [show (a + 3) + (0) + 1 + 1 = a + 5 by lib_nat] at h
              try rw [show (a + 3) + (0) + 1 = a + 4 by lib_nat] at h
              try rw [show (a + 3) + 1 = a + 4 by lib_nat] at h
              exact A2.nn_of_nonpos_neg K O _ h
            exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              rw [show a + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 6 by lib_nat]
              show O.le K.zero (K.add (K.mul (Zs K x (a + 5)) (Zs K x (a + 6))) (K.neg (K.mul (Zs K x (a + 7)) (Zs K x (a + 4)))))
              have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + 7))) (K.neg (K.mul (Zs K x (a + 5)) (Zs K x (a + 6)))))) := by
                have h := A2.mk K O x hT 2 (a + 3) (0)
                try rw [show (a + 3) + (0) + 1 + 2 = a + 6 by lib_nat] at h
                try rw [show (a + 3) + (0) + 1 = a + 4 by lib_nat] at h
                try rw [show (a + 3) + 2 = a + 5 by lib_nat] at h
                exact A2.nn_of_nonpos_neg K O _ h
              exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                rw [show a + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 7 by lib_nat]
                show O.le K.zero (K.add (K.mul (Zs K x (a + 5)) (Zs K x (a + 7))) (K.neg (K.mul (Zs K x (a + 8)) (Zs K x (a + 4)))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + 8))) (K.neg (K.mul (Zs K x (a + 5)) (Zs K x (a + 7)))))) := by
                  have h := A2.mk K O x hT 3 (a + 3) (0)
                  try rw [show (a + 3) + (0) + 1 + 3 = a + 7 by lib_nat] at h
                  try rw [show (a + 3) + (0) + 1 = a + 4 by lib_nat] at h
                  try rw [show (a + 3) + 3 = a + 6 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
              | succ w =>
                rw [show a + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = a + w + 8 by lib_nat]
                show O.le K.zero (K.add (K.mul (Zs K x (a + 5)) (Zs K x (a + w + 8))) (K.neg (K.mul (Zs K x (a + w + 9)) (Zs K x (a + 4)))))
                have t0 : O.le K.zero (K.neg (K.add (K.mul (Zs K x (a + 4)) (Zs K x (a + w + 9))) (K.neg (K.mul (Zs K x (a + w + 8)) (Zs K x (a + 5)))))) := by
                  have h := A2.mk K O x hT 1 (a + 3) (w + 3)
                  try rw [show (a + 3) + (w + 3) + 1 + 1 = a + w + 8 by lib_nat] at h
                  try rw [show (a + 3) + (w + 3) + 1 = a + w + 7 by lib_nat] at h
                  try rw [show (a + 3) + 1 = a + 4 by lib_nat] at h
                  exact A2.nn_of_nonpos_neg K O _ h
                exact A1.nn_of_eq K O _ _ t0 (by lib_ring)

include hx hT hD in
theorem sg5 (i w : Nat) : O.le K.zero (Lagrange.minor K (Zs K (c1v K x)) (Zs K (pv2 K x)) i (i + w + 1)) := by
  unfold Lagrange.minor
  cases i with
  | zero =>
    cases w with
    | zero =>
      show O.le K.zero (K.add (K.mul K.zero (Zs K x (3))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) K.zero)))
      exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
    | succ w =>
      cases w with
      | zero =>
        show O.le K.zero (K.add (K.mul K.zero (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) K.zero)))
        exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul K.zero (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5)))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) K.zero)))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
        | succ w =>
          rw [show 0 + (w + 1 + 1 + 1) + 1 = w + 4 by lib_nat]
          show O.le K.zero (K.add (K.mul K.zero (K.add (K.add (Zs K x (w + 2)) (Zs K x (w + 4))) (Zs K x (w + 6)))) (K.neg (K.mul (K.add (Zs K x (w + 3)) (Zs K x (w + 5))) K.zero)))
          exact A1.nn_of_eq K O _ _ (O.le_refl K.zero) (by lib_ring)
  | succ i =>
    cases i with
    | zero =>
      cases w with
      | zero =>
        show O.le K.zero (K.add (K.mul (K.add K.zero (Zs K x (2))) (K.add (Zs K x (2)) (Zs K x (4)))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (3)))))
        have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (3))))) := A1.Dn K O x hD (1) (1) (1) (2) (3) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
        exact A1.nn_of_eq K O _ _ t0 (by lib_ring)
      | succ w =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul (K.add K.zero (Zs K x (2))) (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5)))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (3)))))
          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (3))))) := A1.Dn K O x hD (0) (2) (0) (1) (2) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (4))))) := A1.Dn K O x hD (1) (2) (1) (2) (3) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ t0 t1) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (K.add K.zero (Zs K x (2))) (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6)))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (3)))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (4))))) := A1.Dn K O x hD (0) (3) (0) (1) (2) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (3))))) := A1.Dn K O x hD (1) (1) (1) (2) (3) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))))) := A1.Dn K O x hD (1) (3) (1) (2) (3) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
          | succ w =>
            rw [show 0 + 1 + (w + 1 + 1 + 1) + 1 = w + 5 by lib_nat]
            show O.le K.zero (K.add (K.mul (K.add K.zero (Zs K x (2))) (K.add (K.add (Zs K x (w + 3)) (Zs K x (w + 5))) (Zs K x (w + 7)))) (K.neg (K.mul (K.add (Zs K x (w + 4)) (Zs K x (w + 6))) (Zs K x (3)))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 4)) (Zs K x (w + 6))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (w + 5))))) := A1.Dn K O x hD (0) (w + 4) (0) (1) (2) (w + 4) (w + 5) (w + 6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 3)) (Zs K x (w + 5))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (w + 4))))) := A1.Dn K O x hD (1) (w + 2) (1) (2) (3) (w + 3) (w + 4) (w + 5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 5)) (Zs K x (w + 7))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (w + 6))))) := A1.Dn K O x hD (1) (w + 4) (1) (2) (3) (w + 5) (w + 6) (w + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
    | succ i =>
      cases i with
      | zero =>
        cases w with
        | zero =>
          show O.le K.zero (K.add (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5)))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (K.add (Zs K x (2)) (Zs K x (4))))))
          have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (2))))) := A1.Dn K O x hD (0) (1) (0) (1) (2) (1) (2) (3) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (4))))) := A1.Dn K O x hD (0) (3) (0) (1) (2) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (4))))) := A1.Dn K O x hD (2) (1) (2) (3) (4) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
          exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
        | succ w =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6)))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (K.add (Zs K x (2)) (Zs K x (4))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (3))))) := A1.Dn K O x hD (0) (2) (0) (1) (2) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (5))))) := A1.Dn K O x hD (0) (4) (0) (1) (2) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (4))))) := A1.Dn K O x hD (1) (2) (1) (2) (3) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (5))))) := A1.Dn K O x hD (2) (2) (2) (3) (4) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7)))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (K.add (Zs K x (2)) (Zs K x (4))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (4))))) := A1.Dn K O x hD (0) (3) (0) (1) (2) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (6))))) := A1.Dn K O x hD (0) (5) (0) (1) (2) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))))) := A1.Dn K O x hD (1) (3) (1) (2) (3) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (4))))) := A1.Dn K O x hD (2) (1) (2) (3) (4) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))))) := A1.Dn K O x hD (2) (3) (2) (3) (4) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
            | succ w =>
              rw [show 0 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 6 by lib_nat]
              show O.le K.zero (K.add (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (K.add (K.add (Zs K x (w + 4)) (Zs K x (w + 6))) (Zs K x (w + 8)))) (K.neg (K.mul (K.add (Zs K x (w + 5)) (Zs K x (w + 7))) (K.add (Zs K x (2)) (Zs K x (4))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 4)) (Zs K x (w + 6))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (w + 5))))) := A1.Dn K O x hD (0) (w + 4) (0) (1) (2) (w + 4) (w + 5) (w + 6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 6)) (Zs K x (w + 8))) (Zs K x (1))) (K.neg (K.mul (K.add K.zero (Zs K x (2))) (Zs K x (w + 7))))) := A1.Dn K O x hD (0) (w + 6) (0) (1) (2) (w + 6) (w + 7) (w + 8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 5)) (Zs K x (w + 7))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (w + 6))))) := A1.Dn K O x hD (1) (w + 4) (1) (2) (3) (w + 5) (w + 6) (w + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 4)) (Zs K x (w + 6))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (w + 5))))) := A1.Dn K O x hD (2) (w + 2) (2) (3) (4) (w + 4) (w + 5) (w + 6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 6)) (Zs K x (w + 8))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (w + 7))))) := A1.Dn K O x hD (2) (w + 4) (2) (3) (4) (w + 6) (w + 7) (w + 8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
      | succ i =>
        cases i with
        | zero =>
          cases w with
          | zero =>
            show O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (K.add (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6)))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (3))))) := A1.Dn K O x hD (1) (1) (1) (2) (3) (2) (3) (4) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))))) := A1.Dn K O x hD (1) (3) (1) (2) (3) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (5))))) := A1.Dn K O x hD (3) (1) (3) (4) (5) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              show O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (K.add (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7)))) (K.neg (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (4))))) := A1.Dn K O x hD (1) (2) (1) (2) (3) (3) (4) (5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (6))))) := A1.Dn K O x hD (1) (4) (1) (2) (3) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (5))))) := A1.Dn K O x hD (2) (2) (2) (3) (4) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (6))))) := A1.Dn K O x hD (3) (2) (3) (4) (5) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                show O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (K.add (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (8)))) (K.neg (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))))) := A1.Dn K O x hD (1) (3) (1) (2) (3) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (7))))) := A1.Dn K O x hD (1) (5) (1) (2) (3) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (5)) (Zs K x (7))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (6))))) := A1.Dn K O x hD (2) (3) (2) (3) (4) (5) (6) (7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (4)) (Zs K x (6))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (5))))) := A1.Dn K O x hD (3) (1) (3) (4) (5) (4) (5) (6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (6)) (Zs K x (8))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (7))))) := A1.Dn K O x hD (3) (3) (3) (4) (5) (6) (7) (8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
              | succ w =>
                rw [show 0 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = w + 7 by lib_nat]
                show O.le K.zero (K.add (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (K.add (K.add (Zs K x (w + 5)) (Zs K x (w + 7))) (Zs K x (w + 9)))) (K.neg (K.mul (K.add (Zs K x (w + 6)) (Zs K x (w + 8))) (K.add (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (5))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 5)) (Zs K x (w + 7))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (w + 6))))) := A1.Dn K O x hD (1) (w + 4) (1) (2) (3) (w + 5) (w + 6) (w + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 7)) (Zs K x (w + 9))) (Zs K x (2))) (K.neg (K.mul (K.add (Zs K x (1)) (Zs K x (3))) (Zs K x (w + 8))))) := A1.Dn K O x hD (1) (w + 6) (1) (2) (3) (w + 7) (w + 8) (w + 9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 6)) (Zs K x (w + 8))) (Zs K x (3))) (K.neg (K.mul (K.add (Zs K x (2)) (Zs K x (4))) (Zs K x (w + 7))))) := A1.Dn K O x hD (2) (w + 4) (2) (3) (4) (w + 6) (w + 7) (w + 8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 5)) (Zs K x (w + 7))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (w + 6))))) := A1.Dn K O x hD (3) (w + 2) (3) (4) (5) (w + 5) (w + 6) (w + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (w + 7)) (Zs K x (w + 9))) (Zs K x (4))) (K.neg (K.mul (K.add (Zs K x (3)) (Zs K x (5))) (Zs K x (w + 8))))) := A1.Dn K O x hD (3) (w + 4) (3) (4) (5) (w + 7) (w + 8) (w + 9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
        | succ a =>
          cases w with
          | zero =>
            rw [show a + 1 + 1 + 1 + 1 + 0 + 1 = a + 5 by lib_nat]
            show O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (K.add (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (Zs K x (a + 7)))) (K.neg (K.mul (K.add (Zs K x (a + 4)) (Zs K x (a + 6))) (K.add (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 6))))))
            have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 4))))) := A1.Dn K O x hD (a + 2) (1) (a + 2) (a + 3) (a + 4) (a + 3) (a + 4) (a + 5) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 5)) (Zs K x (a + 7))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 6))))) := A1.Dn K O x hD (a + 2) (3) (a + 2) (a + 3) (a + 4) (a + 5) (a + 6) (a + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 5)) (Zs K x (a + 7))) (Zs K x (a + 5))) (K.neg (K.mul (K.add (Zs K x (a + 4)) (Zs K x (a + 6))) (Zs K x (a + 6))))) := A1.Dn K O x hD (a + 4) (1) (a + 4) (a + 5) (a + 6) (a + 5) (a + 6) (a + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
            exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) (by lib_ring)
          | succ w =>
            cases w with
            | zero =>
              rw [show a + 1 + 1 + 1 + 1 + (0 + 1) + 1 = a + 6 by lib_nat]
              show O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (K.add (K.add (Zs K x (a + 4)) (Zs K x (a + 6))) (Zs K x (a + 8)))) (K.neg (K.mul (K.add (Zs K x (a + 5)) (Zs K x (a + 7))) (K.add (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 6))))))
              have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 4)) (Zs K x (a + 6))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 5))))) := A1.Dn K O x hD (a + 2) (2) (a + 2) (a + 3) (a + 4) (a + 4) (a + 5) (a + 6) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 6)) (Zs K x (a + 8))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 7))))) := A1.Dn K O x hD (a + 2) (4) (a + 2) (a + 3) (a + 4) (a + 6) (a + 7) (a + 8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 5)) (Zs K x (a + 7))) (Zs K x (a + 4))) (K.neg (K.mul (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (Zs K x (a + 6))))) := A1.Dn K O x hD (a + 3) (2) (a + 3) (a + 4) (a + 5) (a + 5) (a + 6) (a + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 6)) (Zs K x (a + 8))) (Zs K x (a + 5))) (K.neg (K.mul (K.add (Zs K x (a + 4)) (Zs K x (a + 6))) (Zs K x (a + 7))))) := A1.Dn K O x hD (a + 4) (2) (a + 4) (a + 5) (a + 6) (a + 6) (a + 7) (a + 8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
              exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) (by lib_ring)
            | succ w =>
              cases w with
              | zero =>
                rw [show a + 1 + 1 + 1 + 1 + (0 + 1 + 1) + 1 = a + 7 by lib_nat]
                show O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (K.add (K.add (Zs K x (a + 5)) (Zs K x (a + 7))) (Zs K x (a + 9)))) (K.neg (K.mul (K.add (Zs K x (a + 6)) (Zs K x (a + 8))) (K.add (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 6))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 5)) (Zs K x (a + 7))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 6))))) := A1.Dn K O x hD (a + 2) (3) (a + 2) (a + 3) (a + 4) (a + 5) (a + 6) (a + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 7)) (Zs K x (a + 9))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 8))))) := A1.Dn K O x hD (a + 2) (5) (a + 2) (a + 3) (a + 4) (a + 7) (a + 8) (a + 9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 6)) (Zs K x (a + 8))) (Zs K x (a + 4))) (K.neg (K.mul (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (Zs K x (a + 7))))) := A1.Dn K O x hD (a + 3) (3) (a + 3) (a + 4) (a + 5) (a + 6) (a + 7) (a + 8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 5)) (Zs K x (a + 7))) (Zs K x (a + 5))) (K.neg (K.mul (K.add (Zs K x (a + 4)) (Zs K x (a + 6))) (Zs K x (a + 6))))) := A1.Dn K O x hD (a + 4) (1) (a + 4) (a + 5) (a + 6) (a + 5) (a + 6) (a + 7) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 7)) (Zs K x (a + 9))) (Zs K x (a + 5))) (K.neg (K.mul (K.add (Zs K x (a + 4)) (Zs K x (a + 6))) (Zs K x (a + 8))))) := A1.Dn K O x hD (a + 4) (3) (a + 4) (a + 5) (a + 6) (a + 7) (a + 8) (a + 9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)
              | succ w =>
                rw [show a + 1 + 1 + 1 + 1 + (w + 1 + 1 + 1) + 1 = a + w + 8 by lib_nat]
                show O.le K.zero (K.add (K.mul (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (K.add (K.add (Zs K x (a + w + 6)) (Zs K x (a + w + 8))) (Zs K x (a + w + 10)))) (K.neg (K.mul (K.add (Zs K x (a + w + 7)) (Zs K x (a + w + 9))) (K.add (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + 6))))))
                have t0 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + w + 6)) (Zs K x (a + w + 8))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + w + 7))))) := A1.Dn K O x hD (a + 2) (w + 4) (a + 2) (a + 3) (a + 4) (a + w + 6) (a + w + 7) (a + w + 8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t1 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + w + 8)) (Zs K x (a + w + 10))) (Zs K x (a + 3))) (K.neg (K.mul (K.add (Zs K x (a + 2)) (Zs K x (a + 4))) (Zs K x (a + w + 9))))) := A1.Dn K O x hD (a + 2) (w + 6) (a + 2) (a + 3) (a + 4) (a + w + 8) (a + w + 9) (a + w + 10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t2 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + w + 7)) (Zs K x (a + w + 9))) (Zs K x (a + 4))) (K.neg (K.mul (K.add (Zs K x (a + 3)) (Zs K x (a + 5))) (Zs K x (a + w + 8))))) := A1.Dn K O x hD (a + 3) (w + 4) (a + 3) (a + 4) (a + 5) (a + w + 7) (a + w + 8) (a + w + 9) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t3 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + w + 6)) (Zs K x (a + w + 8))) (Zs K x (a + 5))) (K.neg (K.mul (K.add (Zs K x (a + 4)) (Zs K x (a + 6))) (Zs K x (a + w + 7))))) := A1.Dn K O x hD (a + 4) (w + 2) (a + 4) (a + 5) (a + 6) (a + w + 6) (a + w + 7) (a + w + 8) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                have t4 : O.le K.zero (K.add (K.mul (K.add (Zs K x (a + w + 8)) (Zs K x (a + w + 10))) (Zs K x (a + 5))) (K.neg (K.mul (K.add (Zs K x (a + 4)) (Zs K x (a + 6))) (Zs K x (a + w + 9))))) := A1.Dn K O x hD (a + 4) (w + 4) (a + 4) (a + 5) (a + 6) (a + w + 8) (a + w + 9) (a + w + 10) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat) (by lib_nat)
                exact A1.nn_of_eq K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ (A1.nn_add K O _ _ t0 t1) t2) t3) t4) (by lib_ring)

end signs

section final

variable (O : ORing K)

/-- **(A) at n = 1 for every length** (generated): a v-good X gives 9 c_1 c_3 ≤ 8 c_2² -/
theorem prod_lc (F : OField.OF K O) (h1 : O.le K.zero K.one) (X : List R) (hXg : L1Full.Good K O X) (M : Nat) (hX : X.length = M + 2) :
    O.le (K.mul (LibRing.castN K 9) (K.mul (cgc K X X 1) (cgc K X X 3)))
      (K.mul (LibRing.castN K 8) (K.mul (cgc K X X 2) (cgc K X X 2))) := by
  have ⟨hb, hpos, hv, h0⟩ := hXg
  let x := co K X
  have hzY : ∀ t, M + 3 ≤ t → Zs K x t = K.zero := fun t ht => by
    cases t with
    | zero => exact absurd ht (Nat.not_succ_le_zero _)
    | succ t => exact HeatLR.co_out K X t (by rw [hX]; exact Nat.le_of_succ_le_succ ht)
  have hY : ∀ j, O.le K.zero (Zs K x j) := fun j => by cases j with
    | zero => exact O.le_refl _
    | succ j => exact hb j
  have hD : ∀ a k, O.le K.zero (Window.Dl K (Zs K x) a (a + k)) := fun a k =>
    Window.dl_nn_t K O F (Zs K x) hY (M + 3)
      (fun j hj => hpos j (by rw [hX]; exact Nat.lt_of_succ_lt_succ hj))
      hzY (CgWindow.VV_Zs K O x hv h0) a k
  have hT : ∀ a w, O.le K.zero (K.add (K.mul (Zs K x (a + 1)) (Zs K x (a + w))) (K.neg (K.mul (Zs K x a) (Zs K x (a + w + 1))))) := by
    intro a w
    rw [← Lagrange.tail_minor K (Zs K x) (M + 3) hzY a w (M + 3) (by lib_nat_le)]
    exact CauchyBinet2.sum_nn K O _ (fun i => by rw [show a + w + i = a + i + w by lib_nat]; exact hD (a + i) w) _
  have hxz : ∀ t, M + 1 + 1 ≤ t → x t = K.zero := A1C.hzX K X (M + 1) hX
  have cb0 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K x))) (Zs K (Zs K x)) (Zs K x) x (M + 1 + 1 + 8) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg0 K O x hb hT hD i w)) (A1.nn_neg K O _ (sg1 K O x hb hT hD i w))))
  have cn0 := SU2CharExp.cN_nn K O h1 8
  have cb1 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K (Zs K x))) (Zs K (c1v K x)) (Zs K x) x (M + 1 + 1 + 8) (A1.split_lt _ (fun i w => A1.prod_np K O _ _ (A1.nn_neg K O _ (sg2 K O x hb hT hD i w)) (A1.nn_neg K O _ (sg1 K O x hb hT hD i w))))
  have cn1 := SU2CharExp.cN_nn K O h1 4
  have cb2 := CauchyBinet2.cb_nonneg K O (Zs K (Zs K x)) (Zs K (Zs K (c1v K x))) x (Zs K x) (M + 1 + 1 + 8) (A1.split_lt _ (fun i w => O.mul_nonneg _ _ (sg3 K O x hb hT hD i w) (sg4 K O x hb hT hD i w)))
  have cn2 := SU2CharExp.cN_nn K O h1 4
  have cb3 := CauchyBinet2.cb_nonneg K O x (Zs K x) (Zs K (c1v K x)) (Zs K (pv2 K x)) (M + 1 + 1 + 8) (A1.split_lt _ (fun i w => O.mul_nonneg _ _ (sg4 K O x hb hT hD i w) (sg5 K O x hb hT hD i w)))
  have cn3 := SU2CharExp.cN_nn K O h1 8
  have tot := (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn0 cb0) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn1 cb1) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn2 cb2) (A1.nn_add K O _ _ (A1.pos_mul K O _ _ cn3 cb3) (O.le_refl K.zero)))))
  have id := ident K x (M + 1 + 1) hxz
  apply A1.le_of_sub_nn K O
  rw [A1C.cgc_ip K X (M + 1) 1 hX (c1v K (co K X)) (fun j => by rw [LC0.psi1]; cases j with
      | zero => show co K X 1 = K.add K.zero (co K X 1); lib_ring
      | succ j => rfl) 8]
  rw [A1C.cgc_ip K X (M + 1) 2 hX (pv2 K (co K X)) (psi2 K X) 8]
  rw [A1C.cgc_ip K X (M + 1) 3 hX (pv3 K (co K X)) (psi3 K X) 8]
  show O.le K.zero _
  rw [id]; exact tot

end final

end GenA1

#print axioms GenA1.ident
#print axioms GenA1.prod_lc
