/-
  ym/VQChunk — T45, W-pos single-ball route (W1, large L): a lower bound for Z^n by Bernoulli on chunks,
      le_ex      a ≤ b  ⇒  ∃ j, b = a + j                       (by recursion on ≤)
      pw_dec     0 ≤ Z ≤ 1  ⇒  Z^(n + j) ≤ Z^n
      q_chunk    0 ≤ Z ≤ 1, n ≤ k·m, 0 ≤ c ≤ 1 − k(1 − Z)  ⇒  c^m ≤ Z^n
  (with m fixed, e.g. 48, and k·m about n, this keeps Z^n ≥ (1 − n(1 − Z)/m − (1 − Z))^m).  Lean 4 core only, no axioms.
-/
import ym.VQLow
import ym.VMonoB

namespace VQChunk

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

theorem le_ex {a b : Nat} (h : a ≤ b) : ∃ j, b = a + j := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    cases ih with
    | intro j hj => exact ⟨j + 1, congrArg Nat.succ hj⟩

theorem pw_dec (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (n : Nat) :
    ∀ j, O.le (pw K Z (n + j)) (pw K Z n)
  | 0 => O.le_refl _
  | j + 1 => by
    have ih := pw_dec h1 Z hZ0 hZ1 n j
    have hp := PolyBox.pw_nn K O h1 Z hZ0 (n + j)
    have t := O.mul_le_mul_right _ _ _ hZ1 hp
    have e1 : K.mul Z (pw K Z (n + j)) = pw K Z (n + (j + 1)) := by
      show K.mul Z (pw K Z (n + j)) = K.mul (pw K Z (n + j)) Z
      exact K.mul_comm _ _
    have e2 : K.mul K.one (pw K Z (n + j)) = pw K Z (n + j) := by lib_ring
    rw [e1, e2] at t
    exact O.le_trans _ _ _ t ih

/-- **chunked Bernoulli: c^m ≤ Z^n when n ≤ k·m and c ≤ 1 − k(1 − Z)** -/
theorem q_chunk (h1 : O.le K.zero K.one) (Z : R) (hZ0 : O.le K.zero Z) (hZ1 : O.le Z K.one) (n m k : Nat)
    (hn : n ≤ k * m) (c : R) (hc0 : O.le K.zero c)
    (hc : O.le c (K.add K.one (K.neg (K.mul (cN K k) (K.add K.one (K.neg Z)))))) :
    O.le (pw K c m) (pw K Z n) := by
  have hb := O.le_trans _ _ _ hc (VQLow.bern_low K O h1 Z hZ0 hZ1 k)
  have t1 := VMonoB.pwm K O h1 c (pw K Z k) hc0 hb m
  rw [VQLow.pw_pow K Z k m] at t1
  cases le_ex hn with
  | intro j hj =>
    rw [hj] at t1
    exact O.le_trans _ _ _ t1 (pw_dec K O h1 Z hZ0 hZ1 n j)

end VQChunk

#print axioms VQChunk.le_ex
#print axioms VQChunk.pw_dec
#print axioms VQChunk.q_chunk
