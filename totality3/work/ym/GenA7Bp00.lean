/-
  ym/GenA7Bp00 — T45, G54: part of the generated base of (A) (GenA7B split by cert/A/gen/split_base.py).
  Lean 4 core only, no axioms.
-/
import ym.AVs
import ym.RingZ
import ym.A2

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

namespace GenA7

open YMChain QBinom CgWindow A1Ip A2Ip MigdalCone HeatPair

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

def pv6 (x : Nat → R) : Nat → R
  | 0 => (x 6)
  | 1 => (K.add (x 5) (x 7))
  | 2 => (K.add (K.add (x 4) (x 6)) (x 8))
  | 3 => (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9))
  | 4 => (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10))
  | 5 => (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11))
  | d + 6 => (K.add (K.add (K.add (K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))) (x (d + 8))) (x (d + 10))) (x (d + 12)))

def pv7 (x : Nat → R) : Nat → R
  | 0 => (x 7)
  | 1 => (K.add (x 6) (x 8))
  | 2 => (K.add (K.add (x 5) (x 7)) (x 9))
  | 3 => (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))
  | 4 => (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11))
  | 5 => (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12))
  | 6 => (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13))
  | d + 7 => (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))) (x (d + 8))) (x (d + 10))) (x (d + 12))) (x (d + 14)))

def pv8 (x : Nat → R) : Nat → R
  | 0 => (x 8)
  | 1 => (K.add (x 7) (x 9))
  | 2 => (K.add (K.add (x 6) (x 8)) (x 10))
  | 3 => (K.add (K.add (K.add (x 5) (x 7)) (x 9)) (x 11))
  | 4 => (K.add (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10)) (x 12))
  | 5 => (K.add (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11)) (x 13))
  | 6 => (K.add (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12)) (x 14))
  | 7 => (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13)) (x 15))
  | d + 8 => (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))) (x (d + 8))) (x (d + 10))) (x (d + 12))) (x (d + 14))) (x (d + 16)))

def pv9 (x : Nat → R) : Nat → R
  | 0 => (x 9)
  | 1 => (K.add (x 8) (x 10))
  | 2 => (K.add (K.add (x 7) (x 9)) (x 11))
  | 3 => (K.add (K.add (K.add (x 6) (x 8)) (x 10)) (x 12))
  | 4 => (K.add (K.add (K.add (K.add (x 5) (x 7)) (x 9)) (x 11)) (x 13))
  | 5 => (K.add (K.add (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10)) (x 12)) (x 14))
  | 6 => (K.add (K.add (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11)) (x 13)) (x 15))
  | 7 => (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12)) (x 14)) (x 16))
  | 8 => (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13)) (x 15)) (x 17))
  | d + 9 => (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x d) (x (d + 2))) (x (d + 4))) (x (d + 6))) (x (d + 8))) (x (d + 10))) (x (d + 12))) (x (d + 14))) (x (d + 16))) (x (d + 18)))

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

theorem psi6 (X : List R) : ∀ j, CgWindow.Psi K X j 6 = pv6 K (HeatPair.co K X) j
  | 0 => by
    have := CgWindow.Psi_lo K X 0 6; rw [show 0 + 6 = 6 from rfl] at this; rw [this]
    show (K.add K.zero (HeatPair.co K X 6)) = (HeatPair.co K X 6)
    lib_ring
  | 1 => by
    have := CgWindow.Psi_lo K X 1 5; rw [show 1 + 5 = 6 from rfl] at this; rw [this]
    show (K.add (K.add K.zero (HeatPair.co K X 5)) (HeatPair.co K X 7)) = (K.add (HeatPair.co K X 5) (HeatPair.co K X 7))
    lib_ring
  | 2 => by
    have := CgWindow.Psi_lo K X 2 4; rw [show 2 + 4 = 6 from rfl] at this; rw [this]
    show (K.add (K.add (K.add K.zero (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) = (K.add (K.add (HeatPair.co K X 4) (HeatPair.co K X 6)) (HeatPair.co K X 8))
    lib_ring
  | 3 => by
    have := CgWindow.Psi_lo K X 3 3; rw [show 3 + 3 = 6 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) = (K.add (K.add (K.add (HeatPair.co K X 3) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9))
    lib_ring
  | 4 => by
    have := CgWindow.Psi_lo K X 4 2; rw [show 4 + 2 = 6 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 2)) (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) = (K.add (K.add (K.add (K.add (HeatPair.co K X 2) (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10))
    lib_ring
  | 5 => by
    have := CgWindow.Psi_lo K X 5 1; rw [show 5 + 1 = 6 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 1)) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) = (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X 1) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11))
    lib_ring
  | d + 6 => by
    have := CgWindow.Psi_hi K X 6 d; rw [show 6 + d = d + 6 by lib_nat] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X (d + 2 * 0))) (HeatPair.co K X (d + 2 * 1))) (HeatPair.co K X (d + 2 * 2))) (HeatPair.co K X (d + 2 * 3))) (HeatPair.co K X (d + 2 * 4))) (HeatPair.co K X (d + 2 * 5))) (HeatPair.co K X (d + 2 * 6))) = (K.add (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X d) (HeatPair.co K X (d + 2))) (HeatPair.co K X (d + 4))) (HeatPair.co K X (d + 6))) (HeatPair.co K X (d + 8))) (HeatPair.co K X (d + 10))) (HeatPair.co K X (d + 12)))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat, show d + 2 * 2 = d + 4 by lib_nat, show d + 2 * 3 = d + 6 by lib_nat, show d + 2 * 4 = d + 8 by lib_nat, show d + 2 * 5 = d + 10 by lib_nat, show d + 2 * 6 = d + 12 by lib_nat]; lib_ring

theorem psi7 (X : List R) : ∀ j, CgWindow.Psi K X j 7 = pv7 K (HeatPair.co K X) j
  | 0 => by
    have := CgWindow.Psi_lo K X 0 7; rw [show 0 + 7 = 7 from rfl] at this; rw [this]
    show (K.add K.zero (HeatPair.co K X 7)) = (HeatPair.co K X 7)
    lib_ring
  | 1 => by
    have := CgWindow.Psi_lo K X 1 6; rw [show 1 + 6 = 7 from rfl] at this; rw [this]
    show (K.add (K.add K.zero (HeatPair.co K X 6)) (HeatPair.co K X 8)) = (K.add (HeatPair.co K X 6) (HeatPair.co K X 8))
    lib_ring
  | 2 => by
    have := CgWindow.Psi_lo K X 2 5; rw [show 2 + 5 = 7 from rfl] at this; rw [this]
    show (K.add (K.add (K.add K.zero (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) = (K.add (K.add (HeatPair.co K X 5) (HeatPair.co K X 7)) (HeatPair.co K X 9))
    lib_ring
  | 3 => by
    have := CgWindow.Psi_lo K X 3 4; rw [show 3 + 4 = 7 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) = (K.add (K.add (K.add (HeatPair.co K X 4) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10))
    lib_ring
  | 4 => by
    have := CgWindow.Psi_lo K X 4 3; rw [show 4 + 3 = 7 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) = (K.add (K.add (K.add (K.add (HeatPair.co K X 3) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11))
    lib_ring
  | 5 => by
    have := CgWindow.Psi_lo K X 5 2; rw [show 5 + 2 = 7 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 2)) (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12)) = (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X 2) (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12))
    lib_ring
  | 6 => by
    have := CgWindow.Psi_lo K X 6 1; rw [show 6 + 1 = 7 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 1)) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13)) = (K.add (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X 1) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13))
    lib_ring
  | d + 7 => by
    have := CgWindow.Psi_hi K X 7 d; rw [show 7 + d = d + 7 by lib_nat] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X (d + 2 * 0))) (HeatPair.co K X (d + 2 * 1))) (HeatPair.co K X (d + 2 * 2))) (HeatPair.co K X (d + 2 * 3))) (HeatPair.co K X (d + 2 * 4))) (HeatPair.co K X (d + 2 * 5))) (HeatPair.co K X (d + 2 * 6))) (HeatPair.co K X (d + 2 * 7))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X d) (HeatPair.co K X (d + 2))) (HeatPair.co K X (d + 4))) (HeatPair.co K X (d + 6))) (HeatPair.co K X (d + 8))) (HeatPair.co K X (d + 10))) (HeatPair.co K X (d + 12))) (HeatPair.co K X (d + 14)))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat, show d + 2 * 2 = d + 4 by lib_nat, show d + 2 * 3 = d + 6 by lib_nat, show d + 2 * 4 = d + 8 by lib_nat, show d + 2 * 5 = d + 10 by lib_nat, show d + 2 * 6 = d + 12 by lib_nat, show d + 2 * 7 = d + 14 by lib_nat]; lib_ring

theorem psi8 (X : List R) : ∀ j, CgWindow.Psi K X j 8 = pv8 K (HeatPair.co K X) j
  | 0 => by
    have := CgWindow.Psi_lo K X 0 8; rw [show 0 + 8 = 8 from rfl] at this; rw [this]
    show (K.add K.zero (HeatPair.co K X 8)) = (HeatPair.co K X 8)
    lib_ring
  | 1 => by
    have := CgWindow.Psi_lo K X 1 7; rw [show 1 + 7 = 8 from rfl] at this; rw [this]
    show (K.add (K.add K.zero (HeatPair.co K X 7)) (HeatPair.co K X 9)) = (K.add (HeatPair.co K X 7) (HeatPair.co K X 9))
    lib_ring
  | 2 => by
    have := CgWindow.Psi_lo K X 2 6; rw [show 2 + 6 = 8 from rfl] at this; rw [this]
    show (K.add (K.add (K.add K.zero (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) = (K.add (K.add (HeatPair.co K X 6) (HeatPair.co K X 8)) (HeatPair.co K X 10))
    lib_ring
  | 3 => by
    have := CgWindow.Psi_lo K X 3 5; rw [show 3 + 5 = 8 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) = (K.add (K.add (K.add (HeatPair.co K X 5) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11))
    lib_ring
  | 4 => by
    have := CgWindow.Psi_lo K X 4 4; rw [show 4 + 4 = 8 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12)) = (K.add (K.add (K.add (K.add (HeatPair.co K X 4) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12))
    lib_ring
  | 5 => by
    have := CgWindow.Psi_lo K X 5 3; rw [show 5 + 3 = 8 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13)) = (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X 3) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13))
    lib_ring
  | 6 => by
    have := CgWindow.Psi_lo K X 6 2; rw [show 6 + 2 = 8 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 2)) (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12)) (HeatPair.co K X 14)) = (K.add (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X 2) (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12)) (HeatPair.co K X 14))
    lib_ring
  | 7 => by
    have := CgWindow.Psi_lo K X 7 1; rw [show 7 + 1 = 8 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 1)) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13)) (HeatPair.co K X 15)) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X 1) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13)) (HeatPair.co K X 15))
    lib_ring
  | d + 8 => by
    have := CgWindow.Psi_hi K X 8 d; rw [show 8 + d = d + 8 by lib_nat] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X (d + 2 * 0))) (HeatPair.co K X (d + 2 * 1))) (HeatPair.co K X (d + 2 * 2))) (HeatPair.co K X (d + 2 * 3))) (HeatPair.co K X (d + 2 * 4))) (HeatPair.co K X (d + 2 * 5))) (HeatPair.co K X (d + 2 * 6))) (HeatPair.co K X (d + 2 * 7))) (HeatPair.co K X (d + 2 * 8))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X d) (HeatPair.co K X (d + 2))) (HeatPair.co K X (d + 4))) (HeatPair.co K X (d + 6))) (HeatPair.co K X (d + 8))) (HeatPair.co K X (d + 10))) (HeatPair.co K X (d + 12))) (HeatPair.co K X (d + 14))) (HeatPair.co K X (d + 16)))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat, show d + 2 * 2 = d + 4 by lib_nat, show d + 2 * 3 = d + 6 by lib_nat, show d + 2 * 4 = d + 8 by lib_nat, show d + 2 * 5 = d + 10 by lib_nat, show d + 2 * 6 = d + 12 by lib_nat, show d + 2 * 7 = d + 14 by lib_nat, show d + 2 * 8 = d + 16 by lib_nat]; lib_ring

theorem psi9 (X : List R) : ∀ j, CgWindow.Psi K X j 9 = pv9 K (HeatPair.co K X) j
  | 0 => by
    have := CgWindow.Psi_lo K X 0 9; rw [show 0 + 9 = 9 from rfl] at this; rw [this]
    show (K.add K.zero (HeatPair.co K X 9)) = (HeatPair.co K X 9)
    lib_ring
  | 1 => by
    have := CgWindow.Psi_lo K X 1 8; rw [show 1 + 8 = 9 from rfl] at this; rw [this]
    show (K.add (K.add K.zero (HeatPair.co K X 8)) (HeatPair.co K X 10)) = (K.add (HeatPair.co K X 8) (HeatPair.co K X 10))
    lib_ring
  | 2 => by
    have := CgWindow.Psi_lo K X 2 7; rw [show 2 + 7 = 9 from rfl] at this; rw [this]
    show (K.add (K.add (K.add K.zero (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) = (K.add (K.add (HeatPair.co K X 7) (HeatPair.co K X 9)) (HeatPair.co K X 11))
    lib_ring
  | 3 => by
    have := CgWindow.Psi_lo K X 3 6; rw [show 3 + 6 = 9 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12)) = (K.add (K.add (K.add (HeatPair.co K X 6) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12))
    lib_ring
  | 4 => by
    have := CgWindow.Psi_lo K X 4 5; rw [show 4 + 5 = 9 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13)) = (K.add (K.add (K.add (K.add (HeatPair.co K X 5) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13))
    lib_ring
  | 5 => by
    have := CgWindow.Psi_lo K X 5 4; rw [show 5 + 4 = 9 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12)) (HeatPair.co K X 14)) = (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X 4) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12)) (HeatPair.co K X 14))
    lib_ring
  | 6 => by
    have := CgWindow.Psi_lo K X 6 3; rw [show 6 + 3 = 9 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13)) (HeatPair.co K X 15)) = (K.add (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X 3) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13)) (HeatPair.co K X 15))
    lib_ring
  | 7 => by
    have := CgWindow.Psi_lo K X 7 2; rw [show 7 + 2 = 9 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 2)) (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12)) (HeatPair.co K X 14)) (HeatPair.co K X 16)) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X 2) (HeatPair.co K X 4)) (HeatPair.co K X 6)) (HeatPair.co K X 8)) (HeatPair.co K X 10)) (HeatPair.co K X 12)) (HeatPair.co K X 14)) (HeatPair.co K X 16))
    lib_ring
  | 8 => by
    have := CgWindow.Psi_lo K X 8 1; rw [show 8 + 1 = 9 from rfl] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X 1)) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13)) (HeatPair.co K X 15)) (HeatPair.co K X 17)) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X 1) (HeatPair.co K X 3)) (HeatPair.co K X 5)) (HeatPair.co K X 7)) (HeatPair.co K X 9)) (HeatPair.co K X 11)) (HeatPair.co K X 13)) (HeatPair.co K X 15)) (HeatPair.co K X 17))
    lib_ring
  | d + 9 => by
    have := CgWindow.Psi_hi K X 9 d; rw [show 9 + d = d + 9 by lib_nat] at this; rw [this]
    show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (HeatPair.co K X (d + 2 * 0))) (HeatPair.co K X (d + 2 * 1))) (HeatPair.co K X (d + 2 * 2))) (HeatPair.co K X (d + 2 * 3))) (HeatPair.co K X (d + 2 * 4))) (HeatPair.co K X (d + 2 * 5))) (HeatPair.co K X (d + 2 * 6))) (HeatPair.co K X (d + 2 * 7))) (HeatPair.co K X (d + 2 * 8))) (HeatPair.co K X (d + 2 * 9))) = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (HeatPair.co K X d) (HeatPair.co K X (d + 2))) (HeatPair.co K X (d + 4))) (HeatPair.co K X (d + 6))) (HeatPair.co K X (d + 8))) (HeatPair.co K X (d + 10))) (HeatPair.co K X (d + 12))) (HeatPair.co K X (d + 14))) (HeatPair.co K X (d + 16))) (HeatPair.co K X (d + 18)))
    rw [show d + 2 * 0 = d by lib_nat, show d + 2 * 1 = d + 2 by lib_nat, show d + 2 * 2 = d + 4 by lib_nat, show d + 2 * 3 = d + 6 by lib_nat, show d + 2 * 4 = d + 8 by lib_nat, show d + 2 * 5 = d + 10 by lib_nat, show d + 2 * 6 = d + 12 by lib_nat, show d + 2 * 7 = d + 14 by lib_nat, show d + 2 * 8 = d + 16 by lib_nat, show d + 2 * 9 = d + 18 by lib_nat]; lib_ring


section ident

variable (x : Nat → R) (L : Nat) (hz : ∀ t, L ≤ t → x t = K.zero)

include hz in
theorem ip0 : ip K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x))))))) (fun i => x (i + 1)) (L + 12) = (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 8 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 8)) (L + 5) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [8]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [8]) = _; rfl

include hz in
theorem ip1 : ip K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x)))))) (fun i => x (i + 2)) (L + 12) = (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 8 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 8)) (L + 6) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [8]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [8]) = _; rfl

include hz in
theorem ip2 : ip K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x))))))) (fun i => x (i + 2)) (L + 12) = (K.add (K.add (K.add (Rk K x L 9) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 8 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 9)) (L + 5) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [9]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 9)) = (K.add (x (i + 9)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [9]) = _; rfl

include hz in
theorem ip3 : ip K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x)))))) (fun i => x (i + 1)) (L + 12) = (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 8 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 7)) (L + 6) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [7]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [7]) = _; rfl

include hz in
theorem ip4 : ip K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x))))))) x (L + 12) = (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 8 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 5 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 7)) (L + 5) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [7]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [7]) = _; rfl

include hz in
theorem ip5 : ip K (fun i => x (i + 7)) (fun i => x (i + 2)) (L + 12) = (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 7)) (fun i => x (i + 2)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [2]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [7] [2]) = _; rfl

include hz in
theorem ip6 : ip K (fun i => x (i + 7)) x (L + 12) = (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K (fun i => x (i + 7)) x (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [0]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [7] [0]) = _; rfl

include hz in
theorem ip7 : ip K (Zs K (pv5 K x)) (fun i => x (i + 2)) (L + 12) = (K.add (K.mul (x 5) (x 3)) (K.add (K.mul (K.add (x 4) (x 6)) (x 4)) (K.add (K.mul (K.add (K.add (x 3) (x 5)) (x 7)) (x 5)) (K.add (K.mul (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 6)) (K.add (K.mul (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 7)) (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))) (K.mul (x 7) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))) (K.mul (x 6) (x 8))) (K.mul (x 7) (x 9))))) K.zero) K.zero))))))))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K (pv5 K x) (fun i => x (i + 3)) (L + 11) = _
  rw [show L + 11 = L + 6 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2, 4, 6, 8, 10]) _ (AVs.vsum K x [8]) (fun i => by show (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) K.zero)))))); lib_ring) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 3)) (K.add (K.mul (K.add (x 4) (x 6)) (x 4)) (K.add (K.mul (K.add (K.add (x 3) (x 5)) (x 7)) (x 5)) (K.add (K.mul (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 6)) (K.add (K.mul (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 7)) (AVs.psum K x L [0, 2, 4, 6, 8, 10] [8])))))) = _; rfl

include hz in
theorem ip8 : ip K (Zs K (pv5 K x)) (fun i => x (i + 1)) (L + 12) = (K.add (K.mul (x 5) (x 2)) (K.add (K.mul (K.add (x 4) (x 6)) (x 3)) (K.add (K.mul (K.add (K.add (x 3) (x 5)) (x 7)) (x 4)) (K.add (K.mul (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 5)) (K.add (K.mul (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 6)) (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) K.zero) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) K.zero) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) K.zero) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))) (K.mul (x 5) (x 8))) (K.mul (x 6) (x 9))))) K.zero) K.zero))))))))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K (pv5 K x) (fun i => x (i + 2)) (L + 11) = _
  rw [show L + 11 = L + 6 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2, 4, 6, 8, 10]) _ (AVs.vsum K x [7]) (fun i => by show (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) K.zero)))))); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 5) (x 2)) (K.add (K.mul (K.add (x 4) (x 6)) (x 3)) (K.add (K.mul (K.add (K.add (x 3) (x 5)) (x 7)) (x 4)) (K.add (K.mul (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 5)) (K.add (K.mul (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 6)) (AVs.psum K x L [0, 2, 4, 6, 8, 10] [7])))))) = _; rfl

include hz in
theorem ip9 : ip K (pv6 K x) (fun i => x (i + 2)) (L + 12) = (K.add (K.mul (x 6) (x 2)) (K.add (K.mul (K.add (x 5) (x 7)) (x 3)) (K.add (K.mul (K.add (K.add (x 4) (x 6)) (x 8)) (x 4)) (K.add (K.mul (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 5)) (K.add (K.mul (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 6)) (K.add (K.mul (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 7)) (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))) (K.mul (x 7) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))) (K.mul (x 6) (x 8))) (K.mul (x 7) (x 9))))) K.zero) (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))) (K.mul (x 4) (x 8))) (K.mul (x 5) (x 9))) (K.mul (x 6) (x 10))) (K.mul (x 7) (x 11))))) K.zero) K.zero))))))))))))) := by
  show ip K (pv6 K x) (fun i => x (i + 2)) (L + 12) = _
  rw [show L + 12 = L + 6 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2, 4, 6, 8, 10, 12]) _ (AVs.vsum K x [8]) (fun i => by show (K.add (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) (x (i + 12))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) (K.add (x (i + 12)) K.zero))))))); lib_ring) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 6) (x 2)) (K.add (K.mul (K.add (x 5) (x 7)) (x 3)) (K.add (K.mul (K.add (K.add (x 4) (x 6)) (x 8)) (x 4)) (K.add (K.mul (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 5)) (K.add (K.mul (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 6)) (K.add (K.mul (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 7)) (AVs.psum K x L [0, 2, 4, 6, 8, 10, 12] [8]))))))) = _; rfl

include hz in
theorem ip10 : ip K (pv6 K x) (fun i => x (i + 1)) (L + 12) = (K.add (K.mul (x 6) (x 1)) (K.add (K.mul (K.add (x 5) (x 7)) (x 2)) (K.add (K.mul (K.add (K.add (x 4) (x 6)) (x 8)) (x 3)) (K.add (K.mul (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 4)) (K.add (K.mul (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 5)) (K.add (K.mul (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 6)) (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) K.zero) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) K.zero) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) K.zero) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))) (K.mul (x 5) (x 8))) (K.mul (x 6) (x 9))))) K.zero) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))) (K.mul (x 3) (x 8))) (K.mul (x 4) (x 9))) (K.mul (x 5) (x 10))) (K.mul (x 6) (x 11))))) K.zero) K.zero))))))))))))) := by
  show ip K (pv6 K x) (fun i => x (i + 1)) (L + 12) = _
  rw [show L + 12 = L + 6 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2, 4, 6, 8, 10, 12]) _ (AVs.vsum K x [7]) (fun i => by show (K.add (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) (x (i + 12))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) (K.add (x (i + 12)) K.zero))))))); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 6) (x 1)) (K.add (K.mul (K.add (x 5) (x 7)) (x 2)) (K.add (K.mul (K.add (K.add (x 4) (x 6)) (x 8)) (x 3)) (K.add (K.mul (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 4)) (K.add (K.mul (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 5)) (K.add (K.mul (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 6)) (AVs.psum K x L [0, 2, 4, 6, 8, 10, 12] [7]))))))) = _; rfl

include hz in
theorem ip11 : ip K (fun i => x (i + 5)) (fun i => x (i + 3)) (L + 12) = (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 5)) (fun i => x (i + 3)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [3]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [5] [3]) = _; rfl

include hz in
theorem ip12 : ip K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x)))))) (fun i => x (i + 3)) (L + 12) = (K.add (K.add (K.add (Rk K x L 9) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 8 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 9)) (L + 6) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [9]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 9)) = (K.add (x (i + 9)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [9]) = _; rfl

include hz in
theorem ip13 : ip K (fun i => x (i + 5)) (fun i => x (i + 2)) (L + 12) = (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 5)) (fun i => x (i + 2)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [2]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [5] [2]) = _; rfl

include hz in
theorem ip14 : ip K (Zs K (Zs K (Zs K (Zs K (Zs K (Zs K x)))))) x (L + 12) = (K.add (K.add (K.add (Rk K x L 6) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 8 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 6 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 6)) (L + 6) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [6]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [6]) = _; rfl

include hz in
theorem ip15 : ip K (fun i => x (i + 7)) (fun i => x (i + 3)) (L + 12) = (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 7)) (fun i => x (i + 3)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [3]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [7] [3]) = _; rfl

include hz in
theorem ip16 : ip K (Zs K (Zs K (Zs K (Zs K (Zs K x))))) (fun i => x (i + 3)) (L + 12) = (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 8 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 8)) (L + 7) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [8]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [8]) = _; rfl

include hz in
theorem ip17 : ip K (Zs K (pv3 K x)) (fun i => x (i + 4)) (L + 12) = (K.add (K.mul (x 3) (x 5)) (K.add (K.mul (K.add (x 2) (x 4)) (x 6)) (K.add (K.mul (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) K.zero) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))))) K.zero) K.zero))))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K (pv3 K x) (fun i => x (i + 5)) (L + 11) = _
  rw [show L + 11 = L + 8 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2, 4, 6]) _ (AVs.vsum K x [8]) (fun i => by show (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero)))); lib_ring) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 5)) (K.add (K.mul (K.add (x 2) (x 4)) (x 6)) (K.add (K.mul (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (AVs.psum K x L [0, 2, 4, 6] [8])))) = _; rfl

include hz in
theorem ip18 : ip K (Zs K (Zs K (Zs K (Zs K (Zs K x))))) (fun i => x (i + 4)) (L + 12) = (K.add (K.add (K.add (Rk K x L 9) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 8 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 7 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 9)) (L + 7) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [9]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 9)) = (K.add (x (i + 9)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [9]) = _; rfl

include hz in
theorem ip19 : ip K (Zs K (pv3 K x)) (fun i => x (i + 3)) (L + 12) = (K.add (K.mul (x 3) (x 4)) (K.add (K.mul (K.add (x 2) (x 4)) (x 5)) (K.add (K.mul (K.add (K.add (x 1) (x 3)) (x 5)) (x 6)) (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) K.zero) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) K.zero) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) K.zero) K.zero))))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K (pv3 K x) (fun i => x (i + 4)) (L + 11) = _
  rw [show L + 11 = L + 8 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2, 4, 6]) _ (AVs.vsum K x [7]) (fun i => by show (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) K.zero)))); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 4)) (K.add (K.mul (K.add (x 2) (x 4)) (x 5)) (K.add (K.mul (K.add (K.add (x 1) (x 3)) (x 5)) (x 6)) (AVs.psum K x L [0, 2, 4, 6] [7])))) = _; rfl

include hz in
theorem ip20 : ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 5)) (L + 12) = (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 8)) (L + 9) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [8]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [8]) = _; rfl

include hz in
theorem ip21 : ip K (Zs K (c1v K x)) (fun i => x (i + 6)) (L + 12) = (K.add (K.mul (K.add K.zero (x 1)) (x 7)) (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))))) K.zero) K.zero))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K (c1v K x) (fun i => x (i + 7)) (L + 11) = _
  rw [show L + 11 = L + 10 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2]) _ (AVs.vsum K x [8]) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (K.add K.zero (x 1)) (x 7)) (AVs.psum K x L [0, 2] [8])) = _; rfl

include hz in
theorem ip22 : ip K (Zs K (Zs K (Zs K x))) (fun i => x (i + 6)) (L + 12) = (K.add (K.add (K.add (Rk K x L 9) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 10 + 1) = _; rw [ip_z1]
  show ip K _ _ (L + 9 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 9)) (L + 9) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [9]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 9)) = (K.add (x (i + 9)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [9]) = _; rfl

include hz in
theorem ip23 : ip K (Zs K (c1v K x)) (fun i => x (i + 5)) (L + 12) = (K.add (K.mul (K.add K.zero (x 1)) (x 6)) (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) K.zero) K.zero))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K (c1v K x) (fun i => x (i + 6)) (L + 11) = _
  rw [show L + 11 = L + 10 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2]) _ (AVs.vsum K x [7]) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (K.add K.zero (x 1)) (x 6)) (AVs.psum K x L [0, 2] [7])) = _; rfl

include hz in
theorem ip24 : ip K (Zs K x) (Zs K (pv8 K x)) (L + 12) = (K.add (K.mul (x 0) (x 8)) (K.add (K.mul (x 1) (K.add (x 7) (x 9))) (K.add (K.mul (x 2) (K.add (K.add (x 6) (x 8)) (x 10))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 5) (x 7)) (x 9)) (x 11))) (K.add (K.mul (x 4) (K.add (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10)) (x 12))) (K.add (K.mul (x 5) (K.add (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11)) (x 13))) (K.add (K.mul (x 6) (K.add (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12)) (x 14))) (K.add (K.mul (x 7) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13)) (x 15))) (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))) (K.mul (x 7) (x 7))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))) (K.mul (x 6) (x 8))) (K.mul (x 7) (x 9))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))) (K.mul (x 4) (x 8))) (K.mul (x 5) (x 9))) (K.mul (x 6) (x 10))) (K.mul (x 7) (x 11))))) (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))) (K.mul (x 2) (x 8))) (K.mul (x 3) (x 9))) (K.mul (x 4) (x 10))) (K.mul (x 5) (x 11))) (K.mul (x 6) (x 12))) (K.mul (x 7) (x 13))))) (K.add (K.add (Rk K x L 8) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 8))) (K.mul (x 1) (x 9))) (K.mul (x 2) (x 10))) (K.mul (x 3) (x 11))) (K.mul (x 4) (x 12))) (K.mul (x 5) (x 13))) (K.mul (x 6) (x 14))) (K.mul (x 7) (x 15))))) K.zero))))))))) K.zero))))))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_zz]
  show ip K x (pv8 K x) (L + 11) = _
  rw [show L + 11 = L + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [8]) _ (AVs.vsum K x [0, 2, 4, 6, 8, 10, 12, 14, 16]) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) (x (i + 12))) (x (i + 14))) (x (i + 16))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) (K.add (x (i + 12)) (K.add (x (i + 14)) (K.add (x (i + 16)) K.zero))))))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 8)) (K.add (K.mul (x 1) (K.add (x 7) (x 9))) (K.add (K.mul (x 2) (K.add (K.add (x 6) (x 8)) (x 10))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 5) (x 7)) (x 9)) (x 11))) (K.add (K.mul (x 4) (K.add (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10)) (x 12))) (K.add (K.mul (x 5) (K.add (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11)) (x 13))) (K.add (K.mul (x 6) (K.add (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12)) (x 14))) (K.add (K.mul (x 7) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13)) (x 15))) (AVs.psum K x L [8] [0, 2, 4, 6, 8, 10, 12, 14, 16]))))))))) = _; rfl

include hz in
theorem ip25 : ip K x (Zs K (pv7 K x)) (L + 12) = (K.add (K.mul (x 1) (x 7)) (K.add (K.mul (x 2) (K.add (x 6) (x 8))) (K.add (K.mul (x 3) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 4) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (K.add (K.mul (x 5) (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11))) (K.add (K.mul (x 6) (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12))) (K.add (K.mul (x 7) (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13))) (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))) (K.mul (x 7) (x 7))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))) (K.mul (x 6) (x 8))) (K.mul (x 7) (x 9))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))) (K.mul (x 4) (x 8))) (K.mul (x 5) (x 9))) (K.mul (x 6) (x 10))) (K.mul (x 7) (x 11))))) (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))) (K.mul (x 2) (x 8))) (K.mul (x 3) (x 9))) (K.mul (x 4) (x 10))) (K.mul (x 5) (x 11))) (K.mul (x 6) (x 12))) (K.mul (x 7) (x 13))))) K.zero)))))))) K.zero)))))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (pv7 K x) (L + 11) = _
  rw [show L + 11 = L + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [8]) _ (AVs.vsum K x [0, 2, 4, 6, 8, 10, 12, 14]) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) (x (i + 12))) (x (i + 14))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) (K.add (x (i + 12)) (K.add (x (i + 14)) K.zero)))))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 7)) (K.add (K.mul (x 2) (K.add (x 6) (x 8))) (K.add (K.mul (x 3) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 4) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (K.add (K.mul (x 5) (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11))) (K.add (K.mul (x 6) (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12))) (K.add (K.mul (x 7) (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13))) (AVs.psum K x L [8] [0, 2, 4, 6, 8, 10, 12, 14])))))))) = _; rfl

include hz in
theorem ip26 : ip K (Zs K x) (Zs K (pv7 K x)) (L + 12) = (K.add (K.mul (x 0) (x 7)) (K.add (K.mul (x 1) (K.add (x 6) (x 8))) (K.add (K.mul (x 2) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (K.add (K.mul (x 4) (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11))) (K.add (K.mul (x 5) (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12))) (K.add (K.mul (x 6) (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13))) (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))) (K.mul (x 5) (x 8))) (K.mul (x 6) (x 9))))) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))) (K.mul (x 3) (x 8))) (K.mul (x 4) (x 9))) (K.mul (x 5) (x 10))) (K.mul (x 6) (x 11))))) (K.add (K.add (Rk K x L 7) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 7))) (K.mul (x 1) (x 8))) (K.mul (x 2) (x 9))) (K.mul (x 3) (x 10))) (K.mul (x 4) (x 11))) (K.mul (x 5) (x 12))) (K.mul (x 6) (x 13))))) K.zero)))))))) K.zero)))))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_zz]
  show ip K x (pv7 K x) (L + 11) = _
  rw [show L + 11 = L + 4 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [0, 2, 4, 6, 8, 10, 12, 14]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) (x (i + 12))) (x (i + 14))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) (K.add (x (i + 12)) (K.add (x (i + 14)) K.zero)))))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 7)) (K.add (K.mul (x 1) (K.add (x 6) (x 8))) (K.add (K.mul (x 2) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (K.add (K.mul (x 4) (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11))) (K.add (K.mul (x 5) (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12))) (K.add (K.mul (x 6) (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13))) (AVs.psum K x L [7] [0, 2, 4, 6, 8, 10, 12, 14])))))))) = _; rfl

include hz in
theorem ip27 : ip K x (Zs K (pv8 K x)) (L + 12) = (K.add (K.mul (x 1) (x 8)) (K.add (K.mul (x 2) (K.add (x 7) (x 9))) (K.add (K.mul (x 3) (K.add (K.add (x 6) (x 8)) (x 10))) (K.add (K.mul (x 4) (K.add (K.add (K.add (x 5) (x 7)) (x 9)) (x 11))) (K.add (K.mul (x 5) (K.add (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10)) (x 12))) (K.add (K.mul (x 6) (K.add (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11)) (x 13))) (K.add (K.mul (x 7) (K.add (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12)) (x 14))) (K.add (K.mul (x 8) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13)) (x 15))) (K.add (K.add (K.add (Rk K x L 9) (K.neg K.zero)) (K.add (K.add (Rk K x L 7) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 7))) (K.mul (x 1) (x 8))))) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))) (K.mul (x 3) (x 8))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))) (K.mul (x 5) (x 8))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))) (K.mul (x 7) (x 8))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))) (K.mul (x 7) (x 8))) (K.mul (x 8) (x 9))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))) (K.mul (x 5) (x 8))) (K.mul (x 6) (x 9))) (K.mul (x 7) (x 10))) (K.mul (x 8) (x 11))))) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))) (K.mul (x 3) (x 8))) (K.mul (x 4) (x 9))) (K.mul (x 5) (x 10))) (K.mul (x 6) (x 11))) (K.mul (x 7) (x 12))) (K.mul (x 8) (x 13))))) (K.add (K.add (Rk K x L 7) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 7))) (K.mul (x 1) (x 8))) (K.mul (x 2) (x 9))) (K.mul (x 3) (x 10))) (K.mul (x 4) (x 11))) (K.mul (x 5) (x 12))) (K.mul (x 6) (x 13))) (K.mul (x 7) (x 14))) (K.mul (x 8) (x 15))))) K.zero))))))))) K.zero))))))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (pv8 K x) (L + 11) = _
  rw [show L + 11 = L + 3 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [9]) _ (AVs.vsum K x [0, 2, 4, 6, 8, 10, 12, 14, 16]) (fun i => by show (x (i + 9)) = (K.add (x (i + 9)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x (i + 0)) (x (i + 2))) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) (x (i + 12))) (x (i + 14))) (x (i + 16))) = (K.add (x (i + 0)) (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) (K.add (x (i + 12)) (K.add (x (i + 14)) (K.add (x (i + 16)) K.zero))))))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 8)) (K.add (K.mul (x 2) (K.add (x 7) (x 9))) (K.add (K.mul (x 3) (K.add (K.add (x 6) (x 8)) (x 10))) (K.add (K.mul (x 4) (K.add (K.add (K.add (x 5) (x 7)) (x 9)) (x 11))) (K.add (K.mul (x 5) (K.add (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10)) (x 12))) (K.add (K.mul (x 6) (K.add (K.add (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9)) (x 11)) (x 13))) (K.add (K.mul (x 7) (K.add (K.add (K.add (K.add (K.add (K.add (x 2) (x 4)) (x 6)) (x 8)) (x 10)) (x 12)) (x 14))) (K.add (K.mul (x 8) (K.add (K.add (K.add (K.add (K.add (K.add (K.add (x 1) (x 3)) (x 5)) (x 7)) (x 9)) (x 11)) (x 13)) (x 15))) (AVs.psum K x L [9] [0, 2, 4, 6, 8, 10, 12, 14, 16]))))))))) = _; rfl

include hz in
theorem ip28 : ip K (Zs K x) (fun i => x (i + 5)) (L + 12) = (K.add (K.add (K.add (Rk K x L 6) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 6)) (L + 11) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [6]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [6]) = _; rfl

include hz in
theorem ip29 : ip K (fun i => x (i + 4)) (fun i => x (i + 6)) (L + 12) = (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 4)) (fun i => x (i + 6)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [6]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [4] [6]) = _; rfl

include hz in
theorem ip30 : ip K (Zs K x) (fun i => x (i + 6)) (L + 12) = (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 7)) (L + 11) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [7]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [7]) = _; rfl

include hz in
theorem ip31 : ip K (fun i => x (i + 4)) (fun i => x (i + 5)) (L + 12) = (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 4)) (fun i => x (i + 5)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [5]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [4] [5]) = _; rfl

include hz in
theorem ip32 : ip K (Zs K x) (fun i => x (i + 7)) (L + 12) = (K.add (K.add (K.add (Rk K x L 8) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K x (fun i => x (i + 8)) (L + 11) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [8]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 8)) = (K.add (x (i + 8)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [8]) = _; rfl

include hz in
theorem ip33 : ip K (Zs K (c1v K x)) (fun i => x (i + 7)) (L + 12) = (K.add (K.mul (K.add K.zero (x 1)) (x 8)) (K.add (K.add (K.add (Rk K x L 9) (K.neg K.zero)) K.zero) (K.add (K.add (K.add (Rk K x L 7) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 7))) (K.mul (x 1) (x 8))))) K.zero) K.zero))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_z1]
  show ip K (c1v K x) (fun i => x (i + 8)) (L + 11) = _
  rw [show L + 11 = L + 10 + 1 from rfl, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [0, 2]) _ (AVs.vsum K x [9]) (fun i => by show (K.add (x (i + 0)) (x (i + 2))) = (K.add (x (i + 0)) (K.add (x (i + 2)) K.zero)); lib_ring) (fun i => by show (x (i + 9)) = (K.add (x (i + 9)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (K.add K.zero (x 1)) (x 8)) (AVs.psum K x L [0, 2] [9])) = _; rfl

include hz in
theorem ip34 : ip K x (Zs K (pv4 K (fun i => x (i + 2)))) (L + 12) = (K.add (K.mul (x 1) (x 6)) (K.add (K.mul (x 2) (K.add (x 5) (x 7))) (K.add (K.mul (x 3) (K.add (K.add (x 4) (x 6)) (x 8))) (K.add (K.mul (x 4) (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9))) (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))))) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))) (K.mul (x 3) (x 8))) (K.mul (x 4) (x 9))))) K.zero))))) K.zero))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (pv4 K (fun i => x (i + 2))) (L + 11) = _
  rw [show L + 11 = L + 7 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [2, 4, 6, 8, 10]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 2)) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) = (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 6)) (K.add (K.mul (x 2) (K.add (x 5) (x 7))) (K.add (K.mul (x 3) (K.add (K.add (x 4) (x 6)) (x 8))) (K.add (K.mul (x 4) (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9))) (AVs.psum K x L [5] [2, 4, 6, 8, 10]))))) = _; rfl

include hz in
theorem ip35 : ip K (fun i => x (i + 2)) (fun i => x (i + 7)) (L + 12) = (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 2)) (fun i => x (i + 7)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [2]) _ (AVs.vsum K x [7]) (fun i => by show (x (i + 2)) = (K.add (x (i + 2)) K.zero); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [2] [7]) = _; rfl

include hz in
theorem ip36 : ip K x (fun i => x (i + 7)) (L + 12) = (K.add (K.add (K.add (Rk K x L 7) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K x (fun i => x (i + 7)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [7]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [7]) = _; rfl

include hz in
theorem ip37 : ip K (fun i => x (i + 2)) (Zs K (pv4 K (fun i => x (i + 2)))) (L + 12) = (K.add (K.mul (x 3) (x 6)) (K.add (K.mul (x 4) (K.add (x 5) (x 7))) (K.add (K.mul (x 5) (K.add (K.add (x 4) (x 6)) (x 8))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9))) (K.add (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))) (K.mul (x 4) (x 5))) (K.mul (x 5) (x 6))) (K.mul (x 6) (x 7))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))) (K.mul (x 4) (x 7))) (K.mul (x 5) (x 8))) (K.mul (x 6) (x 9))))) K.zero))))) K.zero))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 3)) (pv4 K (fun i => x (i + 2))) (L + 11) = _
  rw [show L + 11 = L + 7 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [2, 4, 6, 8, 10]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 2)) (x (i + 4))) (x (i + 6))) (x (i + 8))) (x (i + 10))) = (K.add (x (i + 2)) (K.add (x (i + 4)) (K.add (x (i + 6)) (K.add (x (i + 8)) (K.add (x (i + 10)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 6)) (K.add (K.mul (x 4) (K.add (x 5) (x 7))) (K.add (K.mul (x 5) (K.add (K.add (x 4) (x 6)) (x 8))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 3) (x 5)) (x 7)) (x 9))) (AVs.psum K x L [7] [2, 4, 6, 8, 10]))))) = _; rfl

include hz in
theorem ip38 : ip K x (Zs K (pv4 K (fun i => x (i + 3)))) (L + 12) = (K.add (K.mul (x 1) (x 7)) (K.add (K.mul (x 2) (K.add (x 6) (x 8))) (K.add (K.mul (x 3) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 4) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))) (K.mul (x 4) (x 8))))) (K.add (K.add (Rk K x L 6) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 6))) (K.mul (x 1) (x 7))) (K.mul (x 2) (x 8))) (K.mul (x 3) (x 9))) (K.mul (x 4) (x 10))))) K.zero))))) K.zero))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (pv4 K (fun i => x (i + 3))) (L + 11) = _
  rw [show L + 11 = L + 7 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [3, 5, 7, 9, 11]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) (x (i + 9))) (x (i + 11))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) (K.add (x (i + 9)) (K.add (x (i + 11)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 7)) (K.add (K.mul (x 2) (K.add (x 6) (x 8))) (K.add (K.mul (x 3) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 4) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (AVs.psum K x L [5] [3, 5, 7, 9, 11]))))) = _; rfl

include hz in
theorem ip39 : ip K (fun i => x (i + 2)) (Zs K (pv2 K (fun i => x (i + 3)))) (L + 12) = (K.add (K.mul (x 3) (x 5)) (K.add (K.mul (x 4) (K.add (x 4) (x 6))) (K.add (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 3)) (pv2 K (fun i => x (i + 3))) (L + 11) = _
  rw [show L + 11 = L + 9 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [5]) _ (AVs.vsum K x [3, 5, 7]) (fun i => by show (x (i + 5)) = (K.add (x (i + 5)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 5)) (K.add (K.mul (x 4) (K.add (x 4) (x 6))) (AVs.psum K x L [5] [3, 5, 7]))) = _; rfl

include hz in
theorem ip40 : ip K x (Zs K (pv2 K (fun i => x (i + 3)))) (L + 12) = (K.add (K.mul (x 1) (x 5)) (K.add (K.mul (x 2) (K.add (x 4) (x 6))) (K.add (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))))) K.zero))) K.zero))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 1)) (pv2 K (fun i => x (i + 3))) (L + 11) = _
  rw [show L + 11 = L + 9 + 1 + 1 from rfl, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [3, 5, 7]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) K.zero))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 1) (x 5)) (K.add (K.mul (x 2) (K.add (x 4) (x 6))) (AVs.psum K x L [3] [3, 5, 7]))) = _; rfl

include hz in
theorem ip41 : ip K (fun i => x (i + 2)) (Zs K (pv4 K (fun i => x (i + 3)))) (L + 12) = (K.add (K.mul (x 3) (x 7)) (K.add (K.mul (x 4) (K.add (x 6) (x 8))) (K.add (K.mul (x 5) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (K.add (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))))) (K.add (K.add (Rk K x L 0) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 0))) (K.mul (x 1) (x 1))) (K.mul (x 2) (x 2))) (K.mul (x 3) (x 3))) (K.mul (x 4) (x 4))) (K.mul (x 5) (x 5))) (K.mul (x 6) (x 6))))) (K.add (K.add (Rk K x L 2) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 2))) (K.mul (x 1) (x 3))) (K.mul (x 2) (x 4))) (K.mul (x 3) (x 5))) (K.mul (x 4) (x 6))) (K.mul (x 5) (x 7))) (K.mul (x 6) (x 8))))) (K.add (K.add (Rk K x L 4) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 4))) (K.mul (x 1) (x 5))) (K.mul (x 2) (x 6))) (K.mul (x 3) (x 7))) (K.mul (x 4) (x 8))) (K.mul (x 5) (x 9))) (K.mul (x 6) (x 10))))) K.zero))))) K.zero))))) := by
  show ip K _ _ (L + 11 + 1) = _; rw [ip_1z]
  show ip K (fun i => x (i + 3)) (pv4 K (fun i => x (i + 3))) (L + 11) = _
  rw [show L + 11 = L + 7 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [7]) _ (AVs.vsum K x [3, 5, 7, 9, 11]) (fun i => by show (x (i + 7)) = (K.add (x (i + 7)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) (x (i + 9))) (x (i + 11))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) (K.add (x (i + 9)) (K.add (x (i + 11)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 3) (x 7)) (K.add (K.mul (x 4) (K.add (x 6) (x 8))) (K.add (K.mul (x 5) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 6) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (AVs.psum K x L [7] [3, 5, 7, 9, 11]))))) = _; rfl

include hz in
theorem ip42 : ip K x (pv4 K (fun i => x (i + 3))) (L + 12) = (K.add (K.mul (x 0) (x 7)) (K.add (K.mul (x 1) (K.add (x 6) (x 8))) (K.add (K.mul (x 2) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (K.add (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))))) (K.add (K.add (Rk K x L 1) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 1))) (K.mul (x 1) (x 2))) (K.mul (x 2) (x 3))) (K.mul (x 3) (x 4))))) (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))) (K.mul (x 3) (x 6))))) (K.add (K.add (Rk K x L 5) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 5))) (K.mul (x 1) (x 6))) (K.mul (x 2) (x 7))) (K.mul (x 3) (x 8))))) (K.add (K.add (Rk K x L 7) (K.neg (K.add (K.add (K.add (K.add K.zero (K.mul (x 0) (x 7))) (K.mul (x 1) (x 8))) (K.mul (x 2) (x 9))) (K.mul (x 3) (x 10))))) K.zero))))) K.zero))))) := by
  show ip K x (pv4 K (fun i => x (i + 3))) (L + 12) = _
  rw [show L + 12 = L + 8 + 1 + 1 + 1 + 1 from rfl, ip_head, ip_head, ip_head, ip_head]
  rw [ip_ext K _ (AVs.vsum K x [4]) _ (AVs.vsum K x [3, 5, 7, 9, 11]) (fun i => by show (x (i + 4)) = (K.add (x (i + 4)) K.zero); lib_ring) (fun i => by show (K.add (K.add (K.add (K.add (x (i + 3)) (x (i + 5))) (x (i + 7))) (x (i + 9))) (x (i + 11))) = (K.add (x (i + 3)) (K.add (x (i + 5)) (K.add (x (i + 7)) (K.add (x (i + 9)) (K.add (x (i + 11)) K.zero))))); lib_ring), AVs.ip_vsum K x L hz]
  show (K.add (K.mul (x 0) (x 7)) (K.add (K.mul (x 1) (K.add (x 6) (x 8))) (K.add (K.mul (x 2) (K.add (K.add (x 5) (x 7)) (x 9))) (K.add (K.mul (x 3) (K.add (K.add (K.add (x 4) (x 6)) (x 8)) (x 10))) (AVs.psum K x L [4] [3, 5, 7, 9, 11]))))) = _; rfl

include hz in
theorem ip43 : ip K (fun i => x (i + 3)) (fun i => x (i + 6)) (L + 12) = (K.add (K.add (K.add (Rk K x L 3) (K.neg (K.add (K.add (K.add K.zero (K.mul (x 0) (x 3))) (K.mul (x 1) (x 4))) (K.mul (x 2) (x 5))))) K.zero) K.zero) := by
  show ip K (fun i => x (i + 3)) (fun i => x (i + 6)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [3]) _ (AVs.vsum K x [6]) (fun i => by show (x (i + 3)) = (K.add (x (i + 3)) K.zero); lib_ring) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [3] [6]) = _; rfl

include hz in
theorem ip44 : ip K x (fun i => x (i + 6)) (L + 12) = (K.add (K.add (K.add (Rk K x L 6) (K.neg K.zero)) K.zero) K.zero) := by
  show ip K x (fun i => x (i + 6)) (L + 12) = _
  rw [ip_ext K _ (AVs.vsum K x [0]) _ (AVs.vsum K x [6]) (fun i => by show (x (i + 0)) = (K.add (x (i + 0)) K.zero); lib_ring) (fun i => by show (x (i + 6)) = (K.add (x (i + 6)) K.zero); lib_ring), AVs.ip_vsum K x L hz]
  show (AVs.psum K x L [0] [6]) = _; rfl

end ident

end GenA7
