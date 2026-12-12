/-
  ym/RhoCD — T45, G69b3a: the Christoffel–Darboux telescoping of the box sums.
  For any sequence rho and the step-2 windows Wn(lo,k) = sum_{i<k} rho(lo + 2i), the box quantity
    box(t,k) = 2 U0^2 + 2 U0 U_{-2} - 2 U_{-1} U_1 - 2 U_{-1}^2,   U_s = Wn(t+2+s, k)
  (the factorised form of sum_{a,b in B} F(a,b), B = {t+2, t+4, ..., t+2k}) telescopes:
    box(t, m+1) = 2 Psi(t, m+1) - 2 Psi(t+1, m),   Psi(t,m) = Wn(t+2,m) Wn(t,m+1) - Wn(t+1,m) Wn(t+1,m+1),
  hence the sum of the P nested boxes is 2 Psi(0,P) (Psi(t,0) = 0).
  Lean 4 core only, no axioms.
-/
import ym.VGoodTail

namespace RhoCD

open YMChain

variable {R : Type} (K : DetChain.CRing R)

/-- step-2 window sum Wn(lo,k) = rho(lo) + rho(lo+2) + ... (k terms) -/
def Wn (ρ : Nat → R) (lo : Nat) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (Wn ρ lo k) (ρ (lo + k + k))

theorem wn_first (ρ : Nat → R) : ∀ (lo k : Nat), Wn K ρ lo (k + 1) = K.add (ρ lo) (Wn K ρ (lo + 2) k)
  | lo, 0 => by
    show K.add K.zero (ρ lo) = K.add (ρ lo) K.zero
    lib_ring
  | lo, k + 1 => by
    show K.add (Wn K ρ lo (k + 1)) (ρ (lo + (k + 1) + (k + 1)))
      = K.add (ρ lo) (K.add (Wn K ρ (lo + 2) k) (ρ (lo + 2 + k + k)))
    rw [wn_first ρ lo k, show lo + (k + 1) + (k + 1) = lo + 2 + k + k by lib_nat]
    lib_ring

/-- shifting the start by 2: Wn(lo+2,k) = Wn(lo,k) + rho(lo+2k) - rho(lo) -/
theorem wn_shift (ρ : Nat → R) (lo k : Nat) :
    Wn K ρ (lo + 2) k = K.add (K.add (Wn K ρ lo k) (ρ (lo + k + k))) (K.neg (ρ lo)) := by
  have h1 := wn_first K ρ lo k
  have h2 : Wn K ρ lo (k + 1) = K.add (Wn K ρ lo k) (ρ (lo + k + k)) := rfl
  rw [h2] at h1
  have : Wn K ρ (lo + 2) k = K.add (K.add (ρ lo) (Wn K ρ (lo + 2) k)) (K.neg (ρ lo)) := by lib_ring
  rw [this, ← h1]

/-- the factorised box sum over B = {t+2, ..., t+2k} -/
def box (ρ : Nat → R) (t k : Nat) : R :=
  K.add (K.add (K.mul (K.add (Wn K ρ (t + 2) k) (Wn K ρ (t + 2) k)) (Wn K ρ (t + 2) k))
      (K.mul (K.add (Wn K ρ (t + 2) k) (Wn K ρ (t + 2) k)) (Wn K ρ t k)))
    (K.neg (K.add (K.mul (K.add (Wn K ρ (t + 1) k) (Wn K ρ (t + 1) k)) (Wn K ρ (t + 3) k))
      (K.mul (K.add (Wn K ρ (t + 1) k) (Wn K ρ (t + 1) k)) (Wn K ρ (t + 1) k))))

/-- the Christoffel–Darboux potential -/
def psi (ρ : Nat → R) (t m : Nat) : R :=
  K.add (K.mul (Wn K ρ (t + 2) m) (Wn K ρ t (m + 1))) (K.neg (K.mul (Wn K ρ (t + 1) m) (Wn K ρ (t + 1) (m + 1))))

theorem psi_zero (ρ : Nat → R) (t : Nat) : psi K ρ t 0 = K.zero := by
  show K.add (K.mul K.zero (Wn K ρ t 1)) (K.neg (K.mul K.zero (Wn K ρ (t + 1) 1))) = K.zero
  lib_ring

/-- **one telescoping step**: box(t, m+1) = 2 Psi(t, m+1) - 2 Psi(t+1, m) -/
theorem cd_step (ρ : Nat → R) (t m : Nat) :
    box K ρ t (m + 1) = K.add (K.add (psi K ρ t (m + 1)) (psi K ρ t (m + 1)))
      (K.neg (K.add (psi K ρ (t + 1) m) (psi K ρ (t + 1) m))) := by
  -- all windows in terms of E = Wn(t,m), O = Wn(t+1,m) and six boundary values
  have w8 : Wn K ρ (t + 2) m = K.add (K.add (Wn K ρ t m) (ρ (t + m + m))) (K.neg (ρ t)) := wn_shift K ρ t m
  have w7 : Wn K ρ (t + 3) m = K.add (K.add (Wn K ρ (t + 1) m) (ρ (t + 1 + m + m))) (K.neg (ρ (t + 1))) :=
    wn_shift K ρ (t + 1) m
  have w1 : Wn K ρ (t + 2) (m + 1) = K.add (Wn K ρ (t + 2) m) (ρ (t + m + m + 2)) := by
    show K.add (Wn K ρ (t + 2) m) (ρ (t + 2 + m + m)) = _
    rw [show t + 2 + m + m = t + m + m + 2 by lib_nat]
  have w4 : Wn K ρ (t + 3) (m + 1) = K.add (Wn K ρ (t + 3) m) (ρ (t + 1 + m + m + 2)) := by
    show K.add (Wn K ρ (t + 3) m) (ρ (t + 3 + m + m)) = _
    rw [show t + 3 + m + m = t + 1 + m + m + 2 by lib_nat]
  have w2 : Wn K ρ t (m + 1) = K.add (Wn K ρ t m) (ρ (t + m + m)) := rfl
  have w3 : Wn K ρ (t + 1) (m + 1) = K.add (Wn K ρ (t + 1) m) (ρ (t + 1 + m + m)) := rfl
  have w5 : Wn K ρ t (m + 1 + 1) = K.add (K.add (Wn K ρ t m) (ρ (t + m + m))) (ρ (t + m + m + 2)) := by
    show K.add (K.add (Wn K ρ t m) (ρ (t + m + m))) (ρ (t + (m + 1) + (m + 1))) = _
    rw [show t + (m + 1) + (m + 1) = t + m + m + 2 by lib_nat]
  have w6 : Wn K ρ (t + 1) (m + 1 + 1)
      = K.add (K.add (Wn K ρ (t + 1) m) (ρ (t + 1 + m + m))) (ρ (t + 1 + m + m + 2)) := by
    show K.add (K.add (Wn K ρ (t + 1) m) (ρ (t + 1 + m + m))) (ρ (t + 1 + (m + 1) + (m + 1))) = _
    rw [show t + 1 + (m + 1) + (m + 1) = t + 1 + m + m + 2 by lib_nat]
  have w9 : Wn K ρ (t + 1 + 2) m = Wn K ρ (t + 3) m := rfl
  have w10 : Wn K ρ (t + 1 + 1) m = Wn K ρ (t + 2) m := rfl
  have w11 : Wn K ρ (t + 1 + 1) (m + 1) = Wn K ρ (t + 2) (m + 1) := rfl
  unfold box psi
  rw [w9, w10, w11, w1, w4, w5, w6, w2, w3, w8, w7]
  lib_ring

/-- **nested boxes**: sum_{j=1}^{P} box(P-j, j) = 2 Psi(0, P), written as a recursion over the number of boxes:
    the boxes of sizes 1..m with starts s+m-1, ..., s sum to 2 Psi(s, m) -/
def boxes (ρ : Nat → R) : Nat → Nat → R
  | _, 0 => K.zero
  | s, m + 1 => K.add (box K ρ s (m + 1)) (boxes ρ (s + 1) m)

theorem boxes_eq (ρ : Nat → R) : ∀ (m s : Nat), boxes K ρ s m = K.add (psi K ρ s m) (psi K ρ s m)
  | 0, s => by
    show K.zero = K.add (psi K ρ s 0) (psi K ρ s 0)
    rw [psi_zero]; lib_ring
  | m + 1, s => by
    show K.add (box K ρ s (m + 1)) (boxes K ρ (s + 1) m) = _
    rw [boxes_eq ρ m (s + 1), cd_step]
    lib_ring

end RhoCD

#print axioms RhoCD.wn_first
#print axioms RhoCD.wn_shift
#print axioms RhoCD.psi_zero
#print axioms RhoCD.cd_step
#print axioms RhoCD.boxes_eq
