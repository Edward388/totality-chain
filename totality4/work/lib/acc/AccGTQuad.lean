/-
  lib/acc/AccGTQuad.lean — T46 shared library, P vs NP cell 5' (round 1653, MixLB route (g3), step 4): quadratic
  polynomials whose related pairs are covered by s variables hs 0, …, hs (s-1) are H-linear in the evP form of
  AccGTHLin (quad_evP): Σ_{q<s} x_(hs q) * (c q · x) + (L · x) = evP N hs s (quadA c L s) x. Hence a MOD_m gate over
  fan-in-2 AND gates with a vertex cover of size s is an hG gate (quad_gate), and AccGTMixH.hm_exp applies to it
  with TH m s terms. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTHLin

namespace LibAccGTQuad
open LibMod LibAccGTClust LibAccGTHLin
open LibAccBlkSum (blk_md blk_dv)

theorem linF_zero (x : Nat → Bool) : ∀ N, linF (fun _ => 0) x N = 0
  | 0 => rfl
  | N + 1 => by
    show linF (fun _ => 0) x N + 0 * bv (x N) = 0
    rw [linF_zero x N, Nat.zero_mul]

theorem linF_congrA (a b : Nat → Nat) (x : Nat → Bool) : ∀ N, (∀ n, n < N → a n = b n) → linF a x N = linF b x N
  | 0, _ => rfl
  | N + 1, h => by
    show linF a x N + a N * bv (x N) = linF b x N + b N * bv (x N)
    rw [linF_congrA a b x N (fun n hn => h n (Nat.lt_succ_of_lt hn)), h N (Nat.lt_succ_self N)]

theorem evP_congr (N : Nat) (hs : Nat → Nat) (x : Nat → Bool) : ∀ s (A B : Nat → Nat → Nat),
    (∀ S n, A S n = B S n) → evP N hs s A x = evP N hs s B x
  | 0, A, B, h => linF_congrA (A 0) (B 0) x N (fun n _ => h 0 n)
  | s + 1, A, B, h => by
    show bv (x (hs s)) * evP N hs s (fun S => A (2 * S + 1)) x + evP N hs s (fun S => A (2 * S)) x =
      bv (x (hs s)) * evP N hs s (fun S => B (2 * S + 1)) x + evP N hs s (fun S => B (2 * S)) x
    rw [evP_congr N hs x s _ _ (fun S n => h (2 * S + 1) n), evP_congr N hs x s _ _ (fun S n => h (2 * S) n)]

/-- evP of a family that vanishes away from index 0 is the linear form at 0. -/
theorem evP_zero (N : Nat) (hs : Nat → Nat) (x : Nat → Bool) : ∀ s (A : Nat → Nat → Nat),
    (∀ S n, 0 < S → A S n = 0) → evP N hs s A x = linF (A 0) x N
  | 0, _, _ => rfl
  | s + 1, A, h => by
    show bv (x (hs s)) * evP N hs s (fun S => A (2 * S + 1)) x + evP N hs s (fun S => A (2 * S)) x = linF (A 0) x N
    have h1 : evP N hs s (fun S => A (2 * S + 1)) x = linF (fun _ => 0) x N := by
      rw [evP_congr N hs x s _ (fun _ _ => 0) (fun S n => h (2 * S + 1) n (Nat.succ_pos _))]
      exact evP_zero N hs x s (fun _ _ => 0) (fun _ _ _ => rfl)
    have h2 : evP N hs s (fun S => A (2 * S)) x = linF (A 0) x N := by
      rw [evP_zero N hs x s (fun S => A (2 * S)) (fun S n hS => h (2 * S) n (by
        have := Nat.mul_le_mul_left 2 hS
        exact Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_trans (Nat.le_succ 1) this)))]
    rw [h1, h2, linF_zero]
    show bv (x (hs s)) * 0 + linF (A 0) x N = linF (A 0) x N
    rw [Nat.mul_zero, Nat.zero_add]

/-- the coefficient family of a covered quadratic polynomial. -/
def quadA (c : Nat → Nat → Nat) (L : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0 => fun _ => L
  | s + 1 => fun S => cond (Nat.beq (md 2 S) 1) (cond (Nat.beq (dv 2 S) 0) (c s) (fun _ => 0)) (quadA c L s (dv 2 S))

def qsum (N : Nat) (hs : Nat → Nat) (c : Nat → Nat → Nat) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | s + 1 => qsum N hs c x s + bv (x (hs s)) * linF (c s) x N

/-- **covered quadratic polynomials are H-linear.** -/
theorem quad_evP (N : Nat) (hs : Nat → Nat) (c : Nat → Nat → Nat) (L : Nat → Nat) (x : Nat → Bool) : ∀ s,
    evP N hs s (quadA c L s) x = qsum N hs c x s + linF L x N
  | 0 => (Nat.zero_add _).symm
  | s + 1 => by
    show bv (x (hs s)) * evP N hs s (fun S => quadA c L (s + 1) (2 * S + 1)) x +
        evP N hs s (fun S => quadA c L (s + 1) (2 * S)) x = qsum N hs c x s + bv (x (hs s)) * linF (c s) x N + linF L x N
    have eo : ∀ S n, quadA c L (s + 1) (2 * S + 1) n = cond (Nat.beq S 0) (c s) (fun _ => 0) n := by
      intro S n
      show cond (Nat.beq (md 2 (2 * S + 1)) 1) (cond (Nat.beq (dv 2 (2 * S + 1)) 0) (c s) (fun _ => 0))
        (quadA c L s (dv 2 (2 * S + 1))) n = _
      rw [blk_md 2 S 1 (Nat.lt_succ_self 1), blk_dv 2 S 1 (Nat.lt_succ_self 1)]
      rfl
    have ee : ∀ S n, quadA c L (s + 1) (2 * S) n = quadA c L s S n := by
      intro S n
      show cond (Nat.beq (md 2 (2 * S + 0)) 1) (cond (Nat.beq (dv 2 (2 * S + 0)) 0) (c s) (fun _ => 0))
        (quadA c L s (dv 2 (2 * S + 0))) n = _
      rw [blk_md 2 S 0 (Nat.succ_pos 1), blk_dv 2 S 0 (Nat.succ_pos 1)]
      rfl
    rw [evP_congr N hs x s _ _ eo, evP_congr N hs x s _ _ ee, quad_evP N hs c L x s,
      evP_zero N hs x s _ (fun S n hS => by
        cases S with
        | zero => exact absurd hS (Nat.lt_irrefl 0)
        | succ S' => rfl)]
    show bv (x (hs s)) * linF (c s) x N + (qsum N hs c x s + linF L x N) = _
    generalize bv (x (hs s)) * linF (c s) x N = U
    generalize qsum N hs c x s = V
    generalize linF L x N = W
    rw [Nat.add_comm U (V + W), Nat.add_assoc V W U, Nat.add_comm W U, ← Nat.add_assoc]

/-- **a MOD_m gate over a covered quadratic polynomial is an hG gate.** -/
theorem quad_gate (m N : Nat) (hs : Nat → Nat) (s : Nat) (h : Nat → Bool) (c : Nat → Nat → Nat) (L : Nat → Nat)
    (c0 : Nat) (x : Nat → Bool) :
    h (md m (qsum N hs c x s + linF L x N + c0)) = hG m N hs s h (quadA c L s) (fun _ => 0) c0 x := by
  show _ = h (md m (evP N hs s (quadA c L s) x + linF (fun _ => 0) x N + c0))
  rw [quad_evP, linF_zero, Nat.add_zero]

end LibAccGTQuad

#print axioms LibAccGTQuad.linF_zero
#print axioms LibAccGTQuad.linF_congrA
#print axioms LibAccGTQuad.evP_congr
#print axioms LibAccGTQuad.evP_zero
#print axioms LibAccGTQuad.quad_evP
#print axioms LibAccGTQuad.quad_gate
