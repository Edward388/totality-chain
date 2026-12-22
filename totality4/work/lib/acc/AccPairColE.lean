/-
  lib/acc/AccPairColE.lean — T46 shared library, P vs NP cell 5' (round 495, one column of fkM). colE m s0 y puts the
  k bits y_0..y_{k-1} in column s0 of the k blocks (all other inputs 0). Then fkM m (colE m s0 y) k = b2 y k, the
  second bit of the count of y (fk_colE), so any circuit for fkM restricts to one for the symmetric function b2 on
  k inputs whose wires are the column-s0 wires of the original.
    colE, par, b2, xs_single, colE_at, cp_colE, cp_colE_off, cq_colE, cq_colE_off, fk_colE
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairCol
namespace LibAccPairColE
set_option autoImplicit false
open LibMod
open LibAccPairModM (fkM)
open LibAccPairCol (xs cp cq fk_col)

def colE (m s0 : Nat) (y : Nat → Bool) (j : Nat) : Bool := Nat.beq (md m j) s0 && y (dv m j)

def par (y : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => xor (par y k) (y k)

/-- second bit of the count of y_0..y_{k-1}. -/
def b2 (y : Nat → Bool) : Nat → Bool
  | 0 => false
  | k + 1 => xor (b2 y k) (y k && par y k)

theorem xs_single (f : Nat → Bool) (s0 : Nat) : ∀ N, (∀ s, s < N → s ≠ s0 → f s = false) → s0 < N → xs f N = f s0
  | 0, _, h => absurd h (Nat.not_lt_zero s0)
  | N + 1, hz, h => by
    show xor (xs f N) (f N) = f s0
    match Nat.lt_or_ge s0 N with
    | .inl l =>
      rw [xs_single f s0 N (fun s hs => hz s (Nat.lt_succ_of_lt hs)) l, hz N (Nat.lt_succ_self N) (Nat.ne_of_gt l)]
      cases f s0 <;> rfl
    | .inr g =>
      have e : s0 = N := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      have z : ∀ M, M ≤ s0 → xs f M = false := by
        intro M
        induction M with
        | zero => intro _; rfl
        | succ M ih =>
          intro hM
          show xor (xs f M) (f M) = false
          rw [ih (Nat.le_of_succ_le hM), hz M (Nat.lt_of_lt_of_le hM (Nat.le_trans (Nat.le_of_eq e) (Nat.le_succ N))) (Nat.ne_of_lt hM)]; rfl
      rw [z N (Nat.le_of_eq e.symm), ← e]
      cases f s0 <;> rfl

theorem colE_at (m s0 : Nat) (y : Nat → Bool) (b s : Nat) (hs : s < m) :
    colE m s0 y (m * b + s) = (Nat.beq s s0 && y b) := by
  have u := md_unique (n := m) (a := m * b + s) hs rfl
  show (Nat.beq (md m (m * b + s)) s0 && y (dv m (m * b + s))) = (Nat.beq s s0 && y b)
  rw [u.1, u.2]

theorem cp_colE (m s0 : Nat) (y : Nat → Bool) (hs : s0 < m) : ∀ k, cp m (colE m s0 y) s0 k = par y k
  | 0 => rfl
  | k + 1 => by
    show xor (cp m (colE m s0 y) s0 k) (colE m s0 y (m * k + s0)) = xor (par y k) (y k)
    rw [cp_colE m s0 y hs k, colE_at m s0 y k s0 hs, LibMod.beq_self]; rfl

theorem cp_colE_off (m s0 : Nat) (y : Nat → Bool) (s : Nat) (hs : s < m) (hne : s ≠ s0) :
    ∀ k, cp m (colE m s0 y) s k = false
  | 0 => rfl
  | k + 1 => by
    show xor (cp m (colE m s0 y) s k) (colE m s0 y (m * k + s)) = false
    rw [cp_colE_off m s0 y s hs hne k, colE_at m s0 y k s hs, LibAccMod2Affine.beq_ne hne]; rfl

theorem cq_colE (m s0 : Nat) (y : Nat → Bool) (hs : s0 < m) : ∀ k, cq m (colE m s0 y) s0 k = b2 y k
  | 0 => rfl
  | k + 1 => by
    show xor (cq m (colE m s0 y) s0 k) (colE m s0 y (m * k + s0) && cp m (colE m s0 y) s0 k)
      = xor (b2 y k) (y k && par y k)
    rw [cq_colE m s0 y hs k, colE_at m s0 y k s0 hs, LibMod.beq_self, cp_colE m s0 y hs k]; rfl

theorem cq_colE_off (m s0 : Nat) (y : Nat → Bool) (s : Nat) (hs : s < m) (hne : s ≠ s0) :
    ∀ k, cq m (colE m s0 y) s k = false
  | 0 => rfl
  | k + 1 => by
    show xor (cq m (colE m s0 y) s k) (colE m s0 y (m * k + s) && cp m (colE m s0 y) s k) = false
    rw [cq_colE_off m s0 y s hs hne k, colE_at m s0 y k s hs, LibAccMod2Affine.beq_ne hne]; rfl

/-- **One column of fkM is the second bit of a count.** -/
theorem fk_colE (m s0 : Nat) (y : Nat → Bool) (hs : s0 < m) (k : Nat) : fkM m (colE m s0 y) k = b2 y k := by
  rw [fk_col]
  have h := xs_single (fun s => cq m (colE m s0 y) s k) s0 m
    (fun s l hne => cq_colE_off m s0 y s l hne k) hs
  exact h.trans (cq_colE m s0 y hs k)

end LibAccPairColE

#print axioms LibAccPairColE.xs_single
#print axioms LibAccPairColE.colE_at
#print axioms LibAccPairColE.cp_colE
#print axioms LibAccPairColE.cp_colE_off
#print axioms LibAccPairColE.cq_colE
#print axioms LibAccPairColE.cq_colE_off
#print axioms LibAccPairColE.fk_colE
