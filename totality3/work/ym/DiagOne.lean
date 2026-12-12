/-
  ym/DiagOne — T45, G56e-4: the box-step diagonal sum at the continuum point Q = 1 is exact:
      E(j) = Σ_{e ≤ p} 2(2e + j) = 2(p+1)(p+j),     DS q j = 4(p+1)²   (p = q + 1, every j),
  so r(j) = DS(j)/F(2(2p+j)) = 2(p+1)²/(2p+j) strictly decreases in j: the box-step cross inequality holds at Q = 1
  with relative drop 1/(2p+j+1).  This is the anchor for the Q → 1 perturbation (head region N²(1−Q) small).
  Lean 4 core only, no axioms.
-/
import ym.DiagWin
import ym.RingZ

namespace DiagOne

open YMChain LinkIntegral SU2Char DiagStep

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pw_one : ∀ m, pwR K K.one m = K.one
  | 0 => rfl
  | m + 1 => by
    show K.mul (pwR K K.one m) K.one = K.one
    rw [pw_one m]; lib_ring

theorem ff_one (k : Nat) : FF K K.one k = cN K (2 * k) := by
  unfold FF; rw [pw_one]; lib_ring

/-- window sum at Q = 1: E_n(j) + 2n = 2nj + 2n² -/
theorem ew_one (j : Nat) : ∀ n, K.add (DiagWin.Ew K K.one j n) (cN K (2 * n)) = cN K (2 * n * j + 2 * n * n)
  | 0 => by
    rw [show 2 * 0 * j + 2 * 0 * 0 = 0 by lib_nat]
    show K.add K.zero K.zero = K.zero
    lib_ring
  | n + 1 => by
    have ih := ew_one j n
    show K.add (K.add (DiagWin.Ew K K.one j n) (FF K K.one (2 * n + j))) (cN K (2 * (n + 1))) = _
    rw [ff_one, DiagStep.cN_sum K (2 * n * j + 2 * n * n) (2 * (2 * n + j) + 2) (2 * (n + 1) * j + 2 * (n + 1) * (n + 1)) (by lib_nat), ← ih,
      DiagStep.cN_sum K (2 * n) 2 (2 * (n + 1)) (by lib_nat), DiagStep.cN_sum K (2 * (2 * n + j)) 2 _ rfl]
    generalize DiagWin.Ew K K.one j n = a; generalize cN K (2 * n) = b; generalize cN K (2 * (2 * n + j)) = c
    lib_ring

theorem ew_eq (j n : Nat) : DiagWin.Ew K K.one j n = K.add (cN K (2 * n * j + 2 * n * n)) (K.neg (cN K (2 * n))) := by
  rw [← ew_one K j n]; generalize DiagWin.Ew K K.one j n = a; lib_ring

/-- **the diagonal sum at Q = 1**: DS q j = 4(q+2)² for every j -/
theorem ds_one (q j : Nat) : DiagSum.DS K K.one q j = cN K (4 * (q + 2) * (q + 2)) := by
  rw [DiagWin.ds_win, ew_eq, ew_eq, ff_one]
  unfold DiagSum.Ap DiagStep.Bp
  rw [pw_one]
  repeat (first | rw [SU2CharExp.cN_mul K] | rw [SU2Char.cN_add K])
  unfold SU2Char.cN
  ring_z

end DiagOne

#print axioms DiagOne.pw_one
#print axioms DiagOne.ff_one
#print axioms DiagOne.ew_one
#print axioms DiagOne.ew_eq
#print axioms DiagOne.ds_one
