/-
  ym/GenSplit3 — T45, G54: generated c-level identity for (A) at n = 3 (cert/A/gen/gen_ident.py).
  Lean 4 core only, no axioms.
-/
import ym.AVs
import ym.RingZ

namespace GenSplit3

open YMChain QBinom CgWindow A1Ip A2Ip

variable {R : Type} (K : DetChain.CRing R)

def pv1 (x : Nat → R) : Nat → R
  | 0 => (x 1)
  | d + 1 => (K.add (x d) (x (d + 2)))

def pv2 (x : Nat → R) : Nat → R
  | 0 => (x 2)
  | 1 => (K.add (x 1) (x 3))
  | d + 2 => (K.add (K.add (x d) (x (d + 2))) (x (d + 4)))

def pv3 (x : Nat → R) : Nat → R
  | 0 => (x 3)
  | 1 => (K.add (x 2) (x 4))
  | 2 => (K.add (K.add (x 1) (x 3)) (x 5))
  | d + 3 => (K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6)))

def pv4 (x : Nat → R) : Nat → R
  | 0 => (x 4)
  | 1 => (K.add (x 3) (x 5))
  | 2 => (K.add (K.add (x 2) (x 4)) (x 6))
  | 3 => (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))
  | d + 4 => (K.add (K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))) (x (d + 8)))

def pv5 (x : Nat → R) : Nat → R
  | 0 => (x 5)
  | 1 => (K.add (x 4) (x 6))
  | 2 => (K.add (K.add (x 3) (x 5)) (x 7))
  | 3 => (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8))
  | 4 => (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9))
  | d + 5 => (K.add (K.add (K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))) (x (d + 8))) (x (d + 10)))

theorem psi1 (X : List R) : ∀ j, CgWindow.Psi K X j 1 = pv1 K (HeatPair.co K X) j
  | 0 => by
    have := CgWindow.Psi_lo K X 0 1; rw [show 0 + 1 = 1 from rfl] at this; rw [this]
    show (K.add K.zero (HeatPair.co K X 1)) = (HeatPair.co K X 1)
    lib_ring
  | d + 1 => by
    have := CgWindow.Psi_hi K X 1 d; rw [show 1 + d = d + 1 by lib_nat] at this; rw [this]
    show (K.add (K.add K.zero (HeatPair.co K X (d + 2 * 0))) (HeatPair.co K X (d + 2 * 1))) = (K.add (HeatPair.co K X d) (HeatPair.co K X (d + 2)))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat]; lib_ring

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

theorem psi4 (X : List R) : ∀ j, CgWindow.Psi K X j 4 = pv4 K (HeatPair.co K X) j
  | 0 => by
    have := CgWindow.Psi_lo K X 0 4; rw [show 0 + 4 = 4 from rfl] at this; rw [this]
    show (K.add K.zero (HeatPair.co K X 4)) = (HeatPair.co K X 4)
    lib_ring
  | 1 => by
    have := CgWindow.Psi_lo K X 1 3; rw [show 1 + 3 = 4 from rfl] at this; rw [this]
    show (K.add (K.add K.zero (HeatPair.co K X 3)) (HeatPair.co K X 5)) = (K.add (HeatPair.co K X 3) (HeatPair.co K X 5))
    lib_ring
  | 2 => by
    have := CgWindow.Psi_lo K X 2 2; rw [show 2 + 2 = 4 from rfl] at this; rw [this]
    show (K.add (K.add (K.add K.zero (HeatPair.co K X 2)) (HeatPair.co K X 4)) (HeatPair.co K X 6)) = (K.add (K.add (HeatPair.co K X 2) (HeatPair.co K X 4)) (HeatPair.co K X 6))
    lib_ring
  | 3 => by
    have := CgWindow.Psi_lo K X 3 1; rw [show 3 + 1 = 4 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 1)) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) = (K.add (K.add (K.add (HeatPair.co K X 1) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7))
    lib_ring
  | d + 4 => by
    have := CgWindow.Psi_hi K X 4 d; rw [show 4 + d = d + 4 by lib_nat] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X (d + 2 * 0))) (HeatPair.co K X (d + 2 * 1))) (HeatPair.co K X (d + 2 * 2))) (HeatPair.co K X (d + 2 * 3))) (HeatPair.co K X (d + 2 * 4))) = (K.add (K.add (K.add (K.add (HeatPair.co K X d) (HeatPair.co K X (d + 2))) (HeatPair.co K X (d + 4))) (HeatPair.co K X (d + 6))) (HeatPair.co K X (d + 8)))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat, show d + 2 * 2 = d + 4 by lib_nat, show d + 2 * 3 = d + 6 by lib_nat, show d + 2 * 4 = d + 8 by lib_nat]; lib_ring

theorem psi5 (X : List R) : ∀ j, CgWindow.Psi K X j 5 = pv5 K (HeatPair.co K X) j
  | 0 => by
    have := CgWindow.Psi_lo K X 0 5; rw [show 0 + 5 = 5 from rfl] at this; rw [this]
    show (K.add K.zero (HeatPair.co K X 5)) = (HeatPair.co K X 5)
    lib_ring
  | 1 => by
    have := CgWindow.Psi_lo K X 1 4; rw [show 1 + 4 = 5 from rfl] at this; rw [this]
    show (K.add (K.add K.zero (HeatPair.co K X 4)) (HeatPair.co K X 6)) = (K.add (HeatPair.co K X 4) (HeatPair.co K X 6))
    lib_ring
  | 2 => by
    have := CgWindow.Psi_lo K X 2 3; rw [show 2 + 3 = 5 from rfl] at this; rw [this]
    show (K.add (K.add (K.add K.zero (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) = (K.add (K.add (HeatPair.co K X 3) (HeatPair.co K X 5)) (HeatPair.co K X 7))
    lib_ring
  | 3 => by
    have := CgWindow.Psi_lo K X 3 2; rw [show 3 + 2 = 5 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 2)) (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) = (K.add (K.add (K.add (HeatPair.co K X 2) (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8))
    lib_ring
  | 4 => by
    have := CgWindow.Psi_lo K X 4 1; rw [show 4 + 1 = 5 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 1)) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) = (K.add (K.add (K.add (K.add (HeatPair.co K X 1) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9))
    lib_ring
  | d + 5 => by
    have := CgWindow.Psi_hi K X 5 d; rw [show 5 + d = d + 5 by lib_nat] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X (d + 2 * 0))) (HeatPair.co K X (d + 2 * 1))) (HeatPair.co K X (d + 2 * 2))) (HeatPair.co K X (d + 2 * 3))) (HeatPair.co K X (d + 2 * 4))) (HeatPair.co K X (d + 2 * 5))) = (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X d) (HeatPair.co K X (d + 2))) (HeatPair.co K X (d + 4))) (HeatPair.co K X (d + 6))) (HeatPair.co K X (d + 8))) (HeatPair.co K X (d + 10)))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat, show d + 2 * 2 = d + 4 by lib_nat, show d + 2 * 3 = d + 6 by lib_nat, show d + 2 * 4 = d + 8 by lib_nat, show d + 2 * 5 = d + 10 by lib_nat]; lib_ring

section ident

variable (x : Nat → R) (L : Nat) (hz : ∀ t, L ≤ t → x t = K.zero)

include hz in
theorem ip0 : ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 1)) (L + 7) = (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 4)) (L + 4) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [4]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [4]) = _; rfl

include hz in
theorem ip1 : ip K (Zs K (Zs K x)) (fun i => x (i + 2)) (L + 7) = (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 4)) (L + 5) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [4]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [4]) = _; rfl

include hz in
theorem ip2 : ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 2)) (L + 7) = (K.add (K.add (K.add (Rk K x L 5) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 5)) (L + 4) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [5]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [5]) = _; rfl

include hz in
theorem ip3 : ip K (Zs K (Zs K x)) (fun i => x (i + 1)) (L + 7) = (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 3)) (L + 5) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [3]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [3]) = _; rfl

include hz in
theorem ip4 : ip K (Zs K (Zs K (Zs K x))) x (L + 7) = (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 4 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 3)) (L + 4) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [3]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [3]) = _; rfl

include hz in
theorem ip5 : ip K (fun i => x (i + 3)) (fun i => x (i + 2)) (L + 7) = (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 3)) (fun i => x (i + 2)) (L + 7) = _
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [2]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [3] [2]) = _; rfl

include hz in
theorem ip6 : ip K (fun i => x (i + 3)) x (L + 7) = (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K (fun i => x (i + 3)) x (L + 7) = _
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [0]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [3] [0]) = _; rfl

include hz in
theorem ip7 : ip K (Zs K (c1v K x)) (fun i => x (i + 2)) (L + 7) = (K.add (K.mul (K.add K.zero (x 1)) (x 3)) (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) K.zero) K.zero))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K (c1v K x) (fun i => x (i + 3)) (L + 6) = _
  rw [show L + 6 = L + 5 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2]) _ (AVs.vsum K x [4]) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (K.add K.zero (x 1)) (x 3)) (AVs.psum K x L [0, 2] [4])) = _; rfl

include hz in
theorem ip8 : ip K (Zs K (c1v K x)) (fun i => x (i + 1)) (L + 7) = (K.add (K.mul (K.add K.zero (x 1)) (x 2)) (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) K.zero) K.zero))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K (c1v K x) (fun i => x (i + 2)) (L + 6) = _
  rw [show L + 6 = L + 5 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2]) _ (AVs.vsum K x [3]) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (K.add K.zero (x 1)) (x 2)) (AVs.psum K x L [0, 2] [3])) = _; rfl

include hz in
theorem ip9 : ip K (pv2 K x) (fun i => x (i + 2)) (L + 7) = (K.add (K.mul (x 2) (x 2)) (K.add (K.mul (K.add (x 1) (x 3)) (x 3)) (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) K.zero) (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))))) K.zero) K.zero))))) := by
  show ip K (pv2 K x) (fun i => x (i + 2)) (L + 7) = _
  rw [show L + 7 = L + 5 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2, 4]) _ (AVs.vsum K x [4]) (fun i => by show (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) K.zero))); lib_ring) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (x 2)) (K.add (K.mul (K.add (x 1) (x 3)) (x 3)) (AVs.psum K x L [0, 2, 4] [4]))) = _; rfl

include hz in
theorem ip10 : ip K (pv2 K x) (fun i => x (i + 1)) (L + 7) = (K.add (K.mul (x 2) (x 1)) (K.add (K.mul (K.add (x 1) (x 3)) (x 2)) (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) K.zero) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) K.zero) K.zero))))) := by
  show ip K (pv2 K x) (fun i => x (i + 1)) (L + 7) = _
  rw [show L + 7 = L + 5 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2, 4]) _ (AVs.vsum K x [3]) (fun i => by show (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) K.zero))); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (x 1)) (K.add (K.mul (K.add (x 1) (x 3)) (x 2)) (AVs.psum K x L [0, 2, 4] [3]))) = _; rfl

include hz in
theorem ip11 : ip K (Zs K x) (Zs K (pv4 K x)) (L + 7) = (K.add (K.mul (x 0) (x 4)) (K.add (K.mul (x 1) (K.add (x 3) (x 5))) (K.add (K.mul (x 2) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) K.zero))))) K.zero))))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_zz]
  show ip K x (pv4 K x) (L + 6) = _
  rw [show L + 6 = L + 2 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [0, 2, 4, 6, 8]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 4)) (K.add (K.mul (x 1) (K.add (x 3) (x 5))) (K.add (K.mul (x 2) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (AVs.psum K x L [4] [0, 2, 4, 6, 8]))))) = _; rfl

include hz in
theorem ip12 : ip K x (Zs K (pv3 K x)) (L + 7) = (K.add (K.mul (x 1) (x 3)) (K.add (K.mul (x 2) (K.add (x 2) (x 4))) (K.add (K.mul (x 3) (K.add (K.add (x 1) (x 3)) (x 5))) (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (pv3 K x) (L + 6) = _
  rw [show L + 6 = L + 3 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [0, 2, 4, 6]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 3)) (K.add (K.mul (x 2) (K.add (x 2) (x 4))) (K.add (K.mul (x 3) (K.add (K.add (x 1) (x 3)) (x 5))) (AVs.psum K x L [4] [0, 2, 4, 6])))) = _; rfl

include hz in
theorem ip13 : ip K (Zs K x) (Zs K (pv3 K x)) (L + 7) = (K.add (K.mul (x 0) (x 3)) (K.add (K.mul (x 1) (K.add (x 2) (x 4))) (K.add (K.mul (x 2) (K.add (K.add (x 1) (x 3)) (x 5))) (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_zz]
  show ip K x (pv3 K x) (L + 6) = _
  rw [show L + 6 = L + 3 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [0, 2, 4, 6]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 3)) (K.add (K.mul (x 1) (K.add (x 2) (x 4))) (K.add (K.mul (x 2) (K.add (K.add (x 1) (x 3)) (x 5))) (AVs.psum K x L [3] [0, 2, 4, 6])))) = _; rfl

include hz in
theorem ip14 : ip K x (Zs K (pv4 K x)) (L + 7) = (K.add (K.mul (x 1) (x 4)) (K.add (K.mul (x 2) (K.add (x 3) (x 5))) (K.add (K.mul (x 3) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 4) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 5) (K.neg K.zero)) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))))) K.zero))))) K.zero))))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (pv4 K x) (L + 6) = _
  rw [show L + 6 = L + 2 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [0, 2, 4, 6, 8]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 4)) (K.add (K.mul (x 2) (K.add (x 3) (x 5))) (K.add (K.mul (x 3) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 4) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (AVs.psum K x L [5] [0, 2, 4, 6, 8]))))) = _; rfl

include hz in
theorem ip15 : ip K (Zs K x) (fun i => x (i + 3)) (L + 7) = (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 4)) (L + 6) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [4]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [4]) = _; rfl

include hz in
theorem ip16 : ip K (Zs K x) (fun i => x (i + 2)) (L + 7) = (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 3)) (L + 6) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [3]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [3]) = _; rfl

include hz in
theorem ip17 : ip K (Zs K (c1v K x)) (fun i => x (i + 3)) (L + 7) = (K.add (K.mul (K.add K.zero (x 1)) (x 4)) (K.add (K.add (K.add (Rk K x L 5) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))))) K.zero) K.zero))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K (c1v K x) (fun i => x (i + 4)) (L + 6) = _
  rw [show L + 6 = L + 5 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2]) _ (AVs.vsum K x [5]) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (K.add K.zero (x 1)) (x 4)) (AVs.psum K x L [0, 2] [5])) = _; rfl

include hz in
theorem ip18 : ip K (fun i => x (i + 1)) (Zs K (pv2 K x)) (L + 7) = (K.add (K.mul (x 2) (x 2)) (K.add (K.mul (x 3) (K.add (x 1) (x 3))) (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 2)) (pv2 K x) (L + 6) = _
  rw [show L + 6 = L + 4 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [0, 2, 4]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (x 2)) (K.add (K.mul (x 3) (K.add (x 1) (x 3))) (AVs.psum K x L [4] [0, 2, 4]))) = _; rfl

include hz in
theorem ip19 : ip K x (Zs K (pv2 K x)) (L + 7) = (K.add (K.mul (x 1) (x 2)) (K.add (K.mul (x 2) (K.add (x 1) (x 3))) (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (pv2 K x) (L + 6) = _
  rw [show L + 6 = L + 4 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [0, 2, 4]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 2)) (K.add (K.mul (x 2) (K.add (x 1) (x 3))) (AVs.psum K x L [3] [0, 2, 4]))) = _; rfl

include hz in
theorem ip20 : ip K (fun i => x (i + 1)) (Zs K (pv3 K x)) (L + 7) = (K.add (K.mul (x 2) (x 3)) (K.add (K.mul (x 3) (K.add (x 2) (x 4))) (K.add (K.mul (x 4) (K.add (K.add (x 1) (x 3)) (x 5))) (K.add (K.add (K.add (Rk K x L 5) (K.neg K.zero)) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))))) K.zero)))) K.zero)))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 2)) (pv3 K x) (L + 6) = _
  rw [show L + 6 = L + 3 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [0, 2, 4, 6]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (x 3)) (K.add (K.mul (x 3) (K.add (x 2) (x 4))) (K.add (K.mul (x 4) (K.add (K.add (x 1) (x 3)) (x 5))) (AVs.psum K x L [5] [0, 2, 4, 6])))) = _; rfl

include hz in
theorem ip21 : ip K (fun i => x (i + 1)) (pv3 K x) (L + 7) = (K.add (K.mul (x 1) (x 3)) (K.add (K.mul (x 2) (K.add (x 2) (x 4))) (K.add (K.mul (x 3) (K.add (K.add (x 1) (x 3)) (x 5))) (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))))) K.zero)))) K.zero)))) := by
  show ip K (fun i => x (i + 1)) (pv3 K x) (L + 7) = _
  rw [show L + 7 = L + 4 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [0, 2, 4, 6]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 3)) (K.add (K.mul (x 2) (K.add (x 2) (x 4))) (K.add (K.mul (x 3) (K.add (K.add (x 1) (x 3)) (x 5))) (AVs.psum K x L [4] [0, 2, 4, 6])))) = _; rfl

include hz in
theorem ip22 : ip K x (pv3 K x) (L + 7) = (K.add (K.mul (x 0) (x 3)) (K.add (K.mul (x 1) (K.add (x 2) (x 4))) (K.add (K.mul (x 2) (K.add (K.add (x 1) (x 3)) (x 5))) (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))))) K.zero)))) K.zero)))) := by
  show ip K x (pv3 K x) (L + 7) = _
  rw [show L + 7 = L + 4 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [0, 2, 4, 6]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero)))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 3)) (K.add (K.mul (x 1) (K.add (x 2) (x 4))) (K.add (K.mul (x 2) (K.add (K.add (x 1) (x 3)) (x 5))) (AVs.psum K x L [3] [0, 2, 4, 6])))) = _; rfl

include hz in
theorem ip23 : ip K (fun i => x (i + 1)) (fun i => x (i + 2)) (L + 7) = (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add K.zero (K.mul (x 0) (x 1))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 1)) (fun i => x (i + 2)) (L + 7) = _
  rw [ip_ext K _ (AVs.vsum K x [1]) _ (AVs.vsum K x [2]) (fun i => by show (x (i + 1)) = (K.add (x (i + 1)) K.zero); lib_ring) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [1] [2]) = _; rfl

include hz in
theorem ip24 : ip K (fun i => x (i + 2)) (fun i => x (i + 3)) (L + 7) = (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 2)) (fun i => x (i + 3)) (L + 7) = _
  rw [ip_ext K _ (AVs.vsum K x [2]) _ (AVs.vsum K x [3]) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [2] [3]) = _; rfl

include hz in
theorem ip25 : ip K (fun i => x (i + 1)) (fun i => x (i + 3)) (L + 7) = (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add K.zero (K.mul (x 0) (x 2))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 1)) (fun i => x (i + 3)) (L + 7) = _
  rw [ip_ext K _ (AVs.vsum K x [1]) _ (AVs.vsum K x [3]) (fun i => by show (x (i + 1)) = (K.add (x (i + 1)) K.zero); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [1] [3]) = _; rfl

include hz in
theorem ip26 : ip K (fun i => x (i + 2)) (fun i => x (i + 2)) (L + 7) = (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 2)) (fun i => x (i + 2)) (L + 7) = _
  rw [ip_ext K _ (AVs.vsum K x [2]) _ (AVs.vsum K x [2]) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [2] [2]) = _; rfl

include hz in
theorem ip27 : ip K (fun i => x (i + 1)) (pv1 K (fun i => x (i + 1))) (L + 7) = (K.add (K.mul (x 1) (x 2)) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add K.zero (K.mul (x 0) (x 1))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) K.zero)) K.zero)) := by
  show ip K (fun i => x (i + 1)) (pv1 K (fun i => x (i + 1))) (L + 7) = _
  rw [show L + 7 = L + 6 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [2]) _ (AVs.vsum K x [1, 3]) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 1)) (x (i + 3))) = (K.add (x (i + 1)) (K.add (x (i + 3)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 2)) (AVs.psum K x L [2] [1, 3])) = _; rfl

include hz in
theorem ip28 : ip K (fun i => x (i + 2)) (pv1 K (fun i => x (i + 1))) (L + 7) = (K.add (K.mul (x 2) (x 2)) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add K.zero (K.mul (x 0) (x 2))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))))) K.zero)) K.zero)) := by
  show ip K (fun i => x (i + 2)) (pv1 K (fun i => x (i + 1))) (L + 7) = _
  rw [show L + 7 = L + 6 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [1, 3]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 1)) (x (i + 3))) = (K.add (x (i + 1)) (K.add (x (i + 3)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (x 2)) (AVs.psum K x L [3] [1, 3])) = _; rfl

include hz in
theorem ip29 : ip K (fun i => x (i + 2)) (Zs K (c1v K x)) (L + 7) = (K.add (K.mul (x 3) (K.add K.zero (x 1))) (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) K.zero)) K.zero)) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 3)) (c1v K x) (L + 6) = _
  rw [show L + 6 = L + 5 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [0, 2]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (K.add K.zero (x 1))) (AVs.psum K x L [4] [0, 2])) = _; rfl

include hz in
theorem ip30 : ip K (fun i => x (i + 1)) (Zs K (c1v K x)) (L + 7) = (K.add (K.mul (x 2) (K.add K.zero (x 1))) (K.add (K.add (K.add (Rk K x L 3) (K.neg K.zero)) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))))) K.zero)) K.zero)) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 2)) (c1v K x) (L + 6) = _
  rw [show L + 6 = L + 5 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [0, 2]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 2) (K.add K.zero (x 1))) (AVs.psum K x L [3] [0, 2])) = _; rfl

include hz in
theorem ip31 : ip K (fun i => x (i + 2)) (Zs K (pv2 K x)) (L + 7) = (K.add (K.mul (x 3) (x 2)) (K.add (K.mul (x 4) (K.add (x 1) (x 3))) (K.add (K.add (K.add (Rk K x L 5) (K.neg K.zero)) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 6 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 3)) (pv2 K x) (L + 6) = _
  rw [show L + 6 = L + 4 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [0, 2, 4]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 2)) (K.add (K.mul (x 4) (K.add (x 1) (x 3))) (AVs.psum K x L [5] [0, 2, 4]))) = _; rfl

include hz in
theorem ip32 : ip K x (pv4 K x) (L + 7) = (K.add (K.mul (x 0) (x 4)) (K.add (K.mul (x 1) (K.add (x 3) (x 5))) (K.add (K.mul (x 2) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (K.add (K.add (K.add (Rk K x L 4) (K.neg K.zero)) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) K.zero))))) K.zero))))) := by
  show ip K x (pv4 K x) (L + 7) = _
  rw [show L + 7 = L + 3 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [0, 2, 4, 6, 8]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 4)) (K.add (K.mul (x 1) (K.add (x 3) (x 5))) (K.add (K.mul (x 2) (K.add (K.add (x 2) (x 4)) (x 6))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7))) (AVs.psum K x L [4] [0, 2, 4, 6, 8]))))) = _; rfl

include hz in
theorem ip33 : ip K x (pv5 K x) (L + 7) = (K.add (K.mul (x 0) (x 5)) (K.add (K.mul (x 1) (K.add (x 4) (x 6))) (K.add (K.mul (x 2) (K.add (K.add (x 3) (x 5)) (x 7))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8))) (K.add (K.mul (x 4) (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9))) (K.add (K.add (K.add (Rk K x L 5) (K.neg K.zero)) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))))) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))) (K.mul (x 3) (x 8))) (K.mul (x 4) (x 9))))) K.zero)))))) K.zero)))))) := by
  show ip K x (pv5 K x) (L + 7) = _
  rw [show L + 7 = L + 2 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [0, 2, 4, 6, 8, 10]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) K.zero)))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 5)) (K.add (K.mul (x 1) (K.add (x 4) (x 6))) (K.add (K.mul (x 2) (K.add (K.add (x 3) (x 5)) (x 7))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8))) (K.add (K.mul (x 4) (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9))) (AVs.psum K x L [5] [0, 2, 4, 6, 8, 10])))))) = _; rfl

set_option maxRecDepth 2000000 in
include hz in
theorem cb0 : (K.mul (LibRing.castN K 16) (K.add (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 1)) (L + 7)) (ip K (Zs K (Zs K x)) (fun i => x (i + 2)) (L + 7))) (K.neg (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 2)) (L + 7)) (ip K (Zs K (Zs K x)) (fun i => x (i + 1)) (L + 7)))))) = (K.add (K.neg (K.mul (LibRing.castN K 16) (K.mul (Rk K x L 3) (Rk K x L 5)))) (K.mul (LibRing.castN K 16) (K.mul (Rk K x L 4) (Rk K x L 4)))) := by
  rw [ip0 K x L hz, ip1 K x L hz, ip2 K x L hz, ip3 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem cb1 : (K.mul (LibRing.castN K 8) (K.add (K.mul (ip K (Zs K (Zs K (Zs K x))) x (L + 7)) (ip K (fun i => x (i + 3)) (fun i => x (i + 2)) (L + 7))) (K.neg (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 2)) (L + 7)) (ip K (fun i => x (i + 3)) x (L + 7)))))) = (K.add (K.add (K.add (K.mul (LibRing.castN K 8) (K.mul (Rk K x L 1) (Rk K x L 3))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (Rk K x L 3) (Rk K x L 5))))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 1))))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (K.mul (Rk K x L 3) (x 1)) (x 2))))) := by
  rw [ip4 K x L hz, ip5 K x L hz, ip2 K x L hz, ip6 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem cb2 : (K.mul (LibRing.castN K 24) (K.add (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 1)) (L + 7)) (ip K (Zs K (c1v K x)) (fun i => x (i + 2)) (L + 7))) (K.neg (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 2)) (L + 7)) (ip K (Zs K (c1v K x)) (fun i => x (i + 1)) (L + 7)))))) = (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (LibRing.castN K 24) (K.mul (Rk K x L 1) (Rk K x L 5)))) (K.mul (LibRing.castN K 24) (K.mul (Rk K x L 2) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 24) (K.mul (Rk K x L 3) (Rk K x L 5))))) (K.mul (LibRing.castN K 24) (K.mul (Rk K x L 4) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 24) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 2))))) (K.mul (LibRing.castN K 24) (K.mul (K.mul (Rk K x L 5) (x 0)) (x 1)))) := by
  rw [ip0 K x L hz, ip7 K x L hz, ip2 K x L hz, ip8 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem cb3 : (K.mul (LibRing.castN K 24) (K.add (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 1)) (L + 7)) (ip K (pv2 K x) (fun i => x (i + 2)) (L + 7))) (K.neg (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 2)) (L + 7)) (ip K (pv2 K x) (fun i => x (i + 1)) (L + 7)))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 24) (K.mul (Rk K x L 0) (Rk K x L 4))) (K.neg (K.mul (LibRing.castN K 48) (K.mul (Rk K x L 1) (Rk K x L 5))))) (K.mul (LibRing.castN K 24) (K.mul (Rk K x L 2) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 24) (K.mul (Rk K x L 3) (Rk K x L 5))))) (K.mul (LibRing.castN K 24) (K.mul (Rk K x L 4) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 24) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 24) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 24) (K.mul (K.mul (Rk K x L 4) (x 1)) (x 1))))) (K.mul (LibRing.castN K 48) (K.mul (K.mul (Rk K x L 5) (x 0)) (x 1)))) := by
  rw [ip0 K x L hz, ip9 K x L hz, ip2 K x L hz, ip10 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem cb4 : (K.mul (LibRing.castN K 36) (K.add (K.mul (ip K (Zs K x) (Zs K (pv4 K x)) (L + 7)) (ip K x (Zs K (pv3 K x)) (L + 7))) (K.neg (K.mul (ip K (Zs K x) (Zs K (pv3 K x)) (L + 7)) (ip K x (Zs K (pv4 K x)) (L + 7)))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 36) (K.mul (Rk K x L 0) (Rk K x L 0))) (K.mul (LibRing.castN K 144) (K.mul (Rk K x L 0) (Rk K x L 2)))) (K.mul (LibRing.castN K 108) (K.mul (Rk K x L 0) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 72) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 144) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 72) (K.mul (K.mul (Rk K x L 0) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 144) (K.mul (Rk K x L 1) (Rk K x L 1))))) (K.neg (K.mul (LibRing.castN K 288) (K.mul (Rk K x L 1) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 72) (K.mul (Rk K x L 1) (Rk K x L 5))))) (K.mul (LibRing.castN K 288) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 1)))) (K.mul (LibRing.castN K 144) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 3)))) (K.mul (LibRing.castN K 144) (K.mul (K.mul (Rk K x L 1) (x 1)) (x 2)))) (K.mul (LibRing.castN K 144) (K.mul (Rk K x L 2) (Rk K x L 2)))) (K.mul (LibRing.castN K 216) (K.mul (Rk K x L 2) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 144) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 288) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 144) (K.mul (K.mul (Rk K x L 2) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 144) (K.mul (Rk K x L 3) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 72) (K.mul (Rk K x L 3) (Rk K x L 5))))) (K.mul (LibRing.castN K 288) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 1)))) (K.mul (LibRing.castN K 144) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 3)))) (K.mul (LibRing.castN K 144) (K.mul (K.mul (Rk K x L 3) (x 1)) (x 2)))) (K.mul (LibRing.castN K 72) (K.mul (Rk K x L 4) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 108) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 216) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 108) (K.mul (K.mul (Rk K x L 4) (x 1)) (x 1))))) (K.mul (LibRing.castN K 72) (K.mul (K.mul (Rk K x L 5) (x 0)) (x 1)))) (K.neg (K.mul (LibRing.castN K 72) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 144) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 3))))) (K.mul (LibRing.castN K 144) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 2)) (x 2)))) (K.mul (LibRing.castN K 144) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 2)))) (K.mul (LibRing.castN K 36) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 0)))) (K.mul (LibRing.castN K 36) (K.mul (K.mul (K.mul (x 1) (x 1)) (x 1)) (x 1)))) := by
  rw [ip11 K x L hz, ip12 K x L hz, ip13 K x L hz, ip14 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem cb5 : (K.mul (LibRing.castN K 32) (K.add (K.mul (ip K (Zs K x) (fun i => x (i + 3)) (L + 7)) (ip K (Zs K (c1v K x)) (fun i => x (i + 2)) (L + 7))) (K.neg (K.mul (ip K (Zs K x) (fun i => x (i + 2)) (L + 7)) (ip K (Zs K (c1v K x)) (fun i => x (i + 3)) (L + 7)))))) = (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 32) (K.mul (Rk K x L 2) (Rk K x L 4))) (K.neg (K.mul (LibRing.castN K 32) (K.mul (Rk K x L 3) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 32) (K.mul (Rk K x L 3) (Rk K x L 5))))) (K.mul (LibRing.castN K 32) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 3)))) (K.mul (LibRing.castN K 32) (K.mul (Rk K x L 4) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 32) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 2))))) := by
  rw [ip15 K x L hz, ip7 K x L hz, ip16 K x L hz, ip17 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem cb6 : (K.mul (LibRing.castN K 32) (K.add (K.mul (ip K x (Zs K (pv3 K x)) (L + 7)) (ip K (fun i => x (i + 1)) (Zs K (pv2 K x)) (L + 7))) (K.neg (K.mul (ip K x (Zs K (pv2 K x)) (L + 7)) (ip K (fun i => x (i + 1)) (Zs K (pv3 K x)) (L + 7)))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 32) (K.mul (Rk K x L 0) (Rk K x L 0))) (K.mul (LibRing.castN K 96) (K.mul (Rk K x L 0) (Rk K x L 2)))) (K.mul (LibRing.castN K 64) (K.mul (Rk K x L 0) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 64) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 96) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 64) (K.mul (K.mul (Rk K x L 0) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 128) (K.mul (Rk K x L 1) (Rk K x L 1))))) (K.neg (K.mul (LibRing.castN K 128) (K.mul (Rk K x L 1) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 64) (K.mul (Rk K x L 1) (Rk K x L 5))))) (K.mul (LibRing.castN K 256) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 1)))) (K.mul (LibRing.castN K 64) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 3)))) (K.mul (LibRing.castN K 128) (K.mul (K.mul (Rk K x L 1) (x 1)) (x 2)))) (K.mul (LibRing.castN K 64) (K.mul (Rk K x L 2) (Rk K x L 2)))) (K.mul (LibRing.castN K 96) (K.mul (Rk K x L 2) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 96) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 128) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 96) (K.mul (K.mul (Rk K x L 2) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 32) (K.mul (Rk K x L 3) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 32) (K.mul (Rk K x L 3) (Rk K x L 5))))) (K.mul (LibRing.castN K 128) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 1)))) (K.mul (LibRing.castN K 32) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 3)))) (K.mul (LibRing.castN K 64) (K.mul (K.mul (Rk K x L 3) (x 1)) (x 2)))) (K.mul (LibRing.castN K 32) (K.mul (Rk K x L 4) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 64) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 96) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 64) (K.mul (K.mul (Rk K x L 4) (x 1)) (x 1))))) (K.mul (LibRing.castN K 64) (K.mul (K.mul (Rk K x L 5) (x 0)) (x 1)))) (K.neg (K.mul (LibRing.castN K 64) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 64) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 3))))) (K.mul (LibRing.castN K 64) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 2)) (x 2)))) (K.mul (LibRing.castN K 96) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 2)))) (K.mul (LibRing.castN K 32) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 0)))) (K.neg (K.mul (LibRing.castN K 32) (K.mul (K.mul (K.mul (x 0) (x 1)) (x 1)) (x 2))))) (K.mul (LibRing.castN K 32) (K.mul (K.mul (K.mul (x 1) (x 1)) (x 1)) (x 1)))) := by
  rw [ip12 K x L hz, ip18 K x L hz, ip19 K x L hz, ip20 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem cb7 : (K.mul (LibRing.castN K 4) (K.add (K.mul (ip K x (Zs K (pv3 K x)) (L + 7)) (ip K (fun i => x (i + 1)) (pv3 K x) (L + 7))) (K.neg (K.mul (ip K x (pv3 K x) (L + 7)) (ip K (fun i => x (i + 1)) (Zs K (pv3 K x)) (L + 7)))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 4) (K.mul (Rk K x L 0) (Rk K x L 0))) (K.mul (LibRing.castN K 16) (K.mul (Rk K x L 0) (Rk K x L 2)))) (K.mul (LibRing.castN K 8) (K.mul (Rk K x L 0) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 16) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (K.mul (Rk K x L 0) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 16) (K.mul (Rk K x L 1) (Rk K x L 1))))) (K.neg (K.mul (LibRing.castN K 24) (K.mul (Rk K x L 1) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (Rk K x L 1) (Rk K x L 5))))) (K.mul (LibRing.castN K 32) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 1)))) (K.mul (LibRing.castN K 8) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 3)))) (K.mul (LibRing.castN K 16) (K.mul (K.mul (Rk K x L 1) (x 1)) (x 2)))) (K.mul (LibRing.castN K 16) (K.mul (Rk K x L 2) (Rk K x L 2)))) (K.mul (LibRing.castN K 16) (K.mul (Rk K x L 2) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 16) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 32) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 16) (K.mul (K.mul (Rk K x L 2) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (Rk K x L 3) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (Rk K x L 3) (Rk K x L 5))))) (K.mul (LibRing.castN K 24) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 1)))) (K.mul (LibRing.castN K 8) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 3)))) (K.mul (LibRing.castN K 16) (K.mul (K.mul (Rk K x L 3) (x 1)) (x 2)))) (K.mul (LibRing.castN K 4) (K.mul (Rk K x L 4) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 16) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (K.mul (Rk K x L 4) (x 1)) (x 1))))) (K.mul (LibRing.castN K 8) (K.mul (K.mul (Rk K x L 5) (x 0)) (x 1)))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 8) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 3))))) (K.mul (LibRing.castN K 16) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 2)) (x 2)))) (K.mul (LibRing.castN K 16) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 2)))) (K.mul (LibRing.castN K 4) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 0)))) (K.mul (LibRing.castN K 4) (K.mul (K.mul (K.mul (x 1) (x 1)) (x 1)) (x 1)))) := by
  rw [ip12 K x L hz, ip21 K x L hz, ip22 K x L hz, ip20 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem cb8 : (K.mul (LibRing.castN K 32) (K.add (K.mul (ip K (fun i => x (i + 1)) (fun i => x (i + 2)) (L + 7)) (ip K (fun i => x (i + 2)) (fun i => x (i + 3)) (L + 7))) (K.neg (K.mul (ip K (fun i => x (i + 1)) (fun i => x (i + 3)) (L + 7)) (ip K (fun i => x (i + 2)) (fun i => x (i + 2)) (L + 7)))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (LibRing.castN K 32) (K.mul (Rk K x L 0) (Rk K x L 2)))) (K.mul (LibRing.castN K 32) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 2)))) (K.mul (LibRing.castN K 32) (K.mul (Rk K x L 1) (Rk K x L 1)))) (K.neg (K.mul (LibRing.castN K 64) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 1))))) (K.neg (K.mul (LibRing.castN K 32) (K.mul (K.mul (Rk K x L 1) (x 1)) (x 2))))) (K.mul (LibRing.castN K 32) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 0)))) (K.mul (LibRing.castN K 32) (K.mul (K.mul (Rk K x L 2) (x 1)) (x 1)))) (K.mul (LibRing.castN K 32) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 1)))) (K.neg (K.mul (LibRing.castN K 32) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 2))))) := by
  rw [ip23 K x L hz, ip24 K x L hz, ip25 K x L hz, ip26 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem cb9 : (K.mul (LibRing.castN K 20) (K.add (K.mul (ip K (fun i => x (i + 1)) (pv1 K (fun i => x (i + 1))) (L + 7)) (ip K (fun i => x (i + 2)) (fun i => x (i + 3)) (L + 7))) (K.neg (K.mul (ip K (fun i => x (i + 1)) (fun i => x (i + 3)) (L + 7)) (ip K (fun i => x (i + 2)) (pv1 K (fun i => x (i + 1))) (L + 7)))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.neg (K.mul (LibRing.castN K 20) (K.mul (Rk K x L 0) (Rk K x L 2)))) (K.mul (LibRing.castN K 20) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 2)))) (K.mul (LibRing.castN K 40) (K.mul (Rk K x L 1) (Rk K x L 1)))) (K.neg (K.mul (LibRing.castN K 80) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 1))))) (K.neg (K.mul (LibRing.castN K 40) (K.mul (K.mul (Rk K x L 1) (x 1)) (x 2))))) (K.neg (K.mul (LibRing.castN K 20) (K.mul (Rk K x L 2) (Rk K x L 2))))) (K.mul (LibRing.castN K 20) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 0)))) (K.mul (LibRing.castN K 40) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 2)))) (K.mul (LibRing.castN K 20) (K.mul (K.mul (Rk K x L 2) (x 1)) (x 1)))) (K.mul (LibRing.castN K 40) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 1)))) (K.neg (K.mul (LibRing.castN K 20) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 2)) (x 2))))) (K.neg (K.mul (LibRing.castN K 20) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 2))))) (K.mul (LibRing.castN K 20) (K.mul (K.mul (K.mul (x 0) (x 1)) (x 1)) (x 2)))) := by
  rw [ip27 K x L hz, ip24 K x L hz, ip25 K x L hz, ip28 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem cb10 : (K.mul (LibRing.castN K 84) (K.add (K.mul (ip K (fun i => x (i + 1)) (Zs K (pv2 K x)) (L + 7)) (ip K (fun i => x (i + 2)) (Zs K (c1v K x)) (L + 7))) (K.neg (K.mul (ip K (fun i => x (i + 1)) (Zs K (c1v K x)) (L + 7)) (ip K (fun i => x (i + 2)) (Zs K (pv2 K x)) (L + 7)))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 84) (K.mul (Rk K x L 0) (Rk K x L 2))) (K.mul (LibRing.castN K 84) (K.mul (Rk K x L 0) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (Rk K x L 1) (Rk K x L 1))))) (K.neg (K.mul (LibRing.castN K 168) (K.mul (Rk K x L 1) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (Rk K x L 1) (Rk K x L 5))))) (K.mul (LibRing.castN K 168) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 1)))) (K.mul (LibRing.castN K 84) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 3)))) (K.mul (LibRing.castN K 84) (K.mul (K.mul (Rk K x L 1) (x 1)) (x 2)))) (K.mul (LibRing.castN K 84) (K.mul (Rk K x L 2) (Rk K x L 2)))) (K.mul (LibRing.castN K 168) (K.mul (Rk K x L 2) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 168) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (K.mul (Rk K x L 2) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (Rk K x L 3) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (Rk K x L 3) (Rk K x L 5))))) (K.mul (LibRing.castN K 168) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 1)))) (K.mul (LibRing.castN K 84) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 3)))) (K.mul (LibRing.castN K 84) (K.mul (K.mul (Rk K x L 3) (x 1)) (x 2)))) (K.mul (LibRing.castN K 84) (K.mul (Rk K x L 4) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 168) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (K.mul (Rk K x L 4) (x 1)) (x 1))))) (K.mul (LibRing.castN K 84) (K.mul (K.mul (Rk K x L 5) (x 0)) (x 1)))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 84) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 3))))) (K.mul (LibRing.castN K 84) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 2)) (x 2)))) (K.mul (LibRing.castN K 84) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 2)))) := by
  rw [ip18 K x L hz, ip29 K x L hz, ip30 K x L hz, ip31 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem lhsP : K.add (K.mul (LibRing.castN K 72) (K.mul (ip K x (pv4 K x) (L + 7)) (ip K x (pv4 K x) (L + 7)))) (K.neg (K.mul (LibRing.castN K 75) (K.mul (ip K x (pv3 K x) (L + 7)) (ip K x (pv5 K x) (L + 7))))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (LibRing.castN K 72) (K.mul (Rk K x L 0) (Rk K x L 0))) (K.mul (LibRing.castN K 288) (K.mul (Rk K x L 0) (Rk K x L 2)))) (K.mul (LibRing.castN K 288) (K.mul (Rk K x L 0) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 144) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 288) (K.mul (K.mul (Rk K x L 0) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 144) (K.mul (K.mul (Rk K x L 0) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 300) (K.mul (Rk K x L 1) (Rk K x L 1))))) (K.neg (K.mul (LibRing.castN K 600) (K.mul (Rk K x L 1) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 300) (K.mul (Rk K x L 1) (Rk K x L 5))))) (K.mul (LibRing.castN K 600) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 1)))) (K.mul (LibRing.castN K 300) (K.mul (K.mul (Rk K x L 1) (x 0)) (x 3)))) (K.mul (LibRing.castN K 300) (K.mul (K.mul (Rk K x L 1) (x 1)) (x 2)))) (K.mul (LibRing.castN K 288) (K.mul (Rk K x L 2) (Rk K x L 2)))) (K.mul (LibRing.castN K 576) (K.mul (Rk K x L 2) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 288) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 576) (K.mul (K.mul (Rk K x L 2) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 288) (K.mul (K.mul (Rk K x L 2) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 300) (K.mul (Rk K x L 3) (Rk K x L 3))))) (K.neg (K.mul (LibRing.castN K 300) (K.mul (Rk K x L 3) (Rk K x L 5))))) (K.mul (LibRing.castN K 600) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 1)))) (K.mul (LibRing.castN K 300) (K.mul (K.mul (Rk K x L 3) (x 0)) (x 3)))) (K.mul (LibRing.castN K 300) (K.mul (K.mul (Rk K x L 3) (x 1)) (x 2)))) (K.mul (LibRing.castN K 288) (K.mul (Rk K x L 4) (Rk K x L 4)))) (K.neg (K.mul (LibRing.castN K 288) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 0))))) (K.neg (K.mul (LibRing.castN K 576) (K.mul (K.mul (Rk K x L 4) (x 0)) (x 2))))) (K.neg (K.mul (LibRing.castN K 288) (K.mul (K.mul (Rk K x L 4) (x 1)) (x 1))))) (K.mul (LibRing.castN K 300) (K.mul (K.mul (Rk K x L 5) (x 0)) (x 1)))) (K.neg (K.mul (LibRing.castN K 156) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 1))))) (K.neg (K.mul (LibRing.castN K 300) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 1)) (x 3))))) (K.mul (LibRing.castN K 288) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 2)) (x 2)))) (K.mul (LibRing.castN K 288) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 2)))) (K.mul (LibRing.castN K 72) (K.mul (K.mul (K.mul (x 0) (x 0)) (x 0)) (x 0)))) (K.neg (K.mul (LibRing.castN K 12) (K.mul (K.mul (K.mul (x 0) (x 1)) (x 1)) (x 2))))) (K.mul (LibRing.castN K 72) (K.mul (K.mul (K.mul (x 1) (x 1)) (x 1)) (x 1)))) := by
  rw [ip32 K x L hz, ip22 K x L hz, ip33 K x L hz]
  ring_z

set_option maxRecDepth 2000000 in
include hz in
theorem ident : K.add (K.mul (LibRing.castN K 72) (K.mul (ip K x (pv4 K x) (L + 7)) (ip K x (pv4 K x) (L + 7)))) (K.neg (K.mul (LibRing.castN K 75) (K.mul (ip K x (pv3 K x) (L + 7)) (ip K x (pv5 K x) (L + 7))))) = (K.add (K.mul (LibRing.castN K 16) (K.add (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 1)) (L + 7)) (ip K (Zs K (Zs K x)) (fun i => x (i + 2)) (L + 7))) (K.neg (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 2)) (L + 7)) (ip K (Zs K (Zs K x)) (fun i => x (i + 1)) (L + 7)))))) (K.add (K.mul (LibRing.castN K 8) (K.add (K.mul (ip K (Zs K (Zs K (Zs K x))) x (L + 7)) (ip K (fun i => x (i + 3)) (fun i => x (i + 2)) (L + 7))) (K.neg (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 2)) (L + 7)) (ip K (fun i => x (i + 3)) x (L + 7)))))) (K.add (K.mul (LibRing.castN K 24) (K.add (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 1)) (L + 7)) (ip K (Zs K (c1v K x)) (fun i => x (i + 2)) (L + 7))) (K.neg (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 2)) (L + 7)) (ip K (Zs K (c1v K x)) (fun i => x (i + 1)) (L + 7)))))) (K.add (K.mul (LibRing.castN K 24) (K.add (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 1)) (L + 7)) (ip K (pv2 K x) (fun i => x (i + 2)) (L + 7))) (K.neg (K.mul (ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 2)) (L + 7)) (ip K (pv2 K x) (fun i => x (i + 1)) (L + 7)))))) (K.add (K.mul (LibRing.castN K 36) (K.add (K.mul (ip K (Zs K x) (Zs K (pv4 K x)) (L + 7)) (ip K x (Zs K (pv3 K x)) (L + 7))) (K.neg (K.mul (ip K (Zs K x) (Zs K (pv3 K x)) (L + 7)) (ip K x (Zs K (pv4 K x)) (L + 7)))))) (K.add (K.mul (LibRing.castN K 32) (K.add (K.mul (ip K (Zs K x) (fun i => x (i + 3)) (L + 7)) (ip K (Zs K (c1v K x)) (fun i => x (i + 2)) (L + 7))) (K.neg (K.mul (ip K (Zs K x) (fun i => x (i + 2)) (L + 7)) (ip K (Zs K (c1v K x)) (fun i => x (i + 3)) (L + 7)))))) (K.add (K.mul (LibRing.castN K 32) (K.add (K.mul (ip K x (Zs K (pv3 K x)) (L + 7)) (ip K (fun i => x (i + 1)) (Zs K (pv2 K x)) (L + 7))) (K.neg (K.mul (ip K x (Zs K (pv2 K x)) (L + 7)) (ip K (fun i => x (i + 1)) (Zs K (pv3 K x)) (L + 7)))))) (K.add (K.mul (LibRing.castN K 4) (K.add (K.mul (ip K x (Zs K (pv3 K x)) (L + 7)) (ip K (fun i => x (i + 1)) (pv3 K x) (L + 7))) (K.neg (K.mul (ip K x (pv3 K x) (L + 7)) (ip K (fun i => x (i + 1)) (Zs K (pv3 K x)) (L + 7)))))) (K.add (K.mul (LibRing.castN K 32) (K.add (K.mul (ip K (fun i => x (i + 1)) (fun i => x (i + 2)) (L + 7)) (ip K (fun i => x (i + 2)) (fun i => x (i + 3)) (L + 7))) (K.neg (K.mul (ip K (fun i => x (i + 1)) (fun i => x (i + 3)) (L + 7)) (ip K (fun i => x (i + 2)) (fun i => x (i + 2)) (L + 7)))))) (K.add (K.mul (LibRing.castN K 20) (K.add (K.mul (ip K (fun i => x (i + 1)) (pv1 K (fun i => x (i + 1))) (L + 7)) (ip K (fun i => x (i + 2)) (fun i => x (i + 3)) (L + 7))) (K.neg (K.mul (ip K (fun i => x (i + 1)) (fun i => x (i + 3)) (L + 7)) (ip K (fun i => x (i + 2)) (pv1 K (fun i => x (i + 1))) (L + 7)))))) (K.add (K.mul (LibRing.castN K 84) (K.add (K.mul (ip K (fun i => x (i + 1)) (Zs K (pv2 K x)) (L + 7)) (ip K (fun i => x (i + 2)) (Zs K (c1v K x)) (L + 7))) (K.neg (K.mul (ip K (fun i => x (i + 1)) (Zs K (c1v K x)) (L + 7)) (ip K (fun i => x (i + 2)) (Zs K (pv2 K x)) (L + 7)))))) K.zero))))))))))) := by
  rw [lhsP K x L hz, cb0 K x L hz, cb1 K x L hz, cb2 K x L hz, cb3 K x L hz, cb4 K x L hz, cb5 K x L hz, cb6 K x L hz, cb7 K x L hz, cb8 K x L hz, cb9 K x L hz, cb10 K x L hz]
  ring_z

end ident

end GenSplit3

#print axioms GenSplit3.ident
