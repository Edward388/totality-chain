/-
  lib/acc/AccPairColR.lean — T46 shared library, P vs NP cell 5' (round 496, restricting a circuit to one column).
  On colE m s0 y the weighted sum of a over the m k inputs equals the sum over the k blocks of the column-s0 weights
  (sw_colE), so a depth-2 MOD_m circuit for fkM restricts to one for b2 on k inputs with weights a g (m b + s0)
  (dep2_b2). The input sum splits by blocks (gsum_blocks) and the total fan-in is the sum over the m columns of the
  column fan-ins (fanin_cols): some column carries at most W/m wires.
    gsum_single, sw_gs, gsum_blocks, sw_colE, c2_colE, dep2_b2, fanin_cols
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairColE
namespace LibAccPairColR
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (ind)
open LibAccPairWire (gsum_shift)
open LibAccPairModM (C2m fkM nzM faninM)
open LibAccPairColE (colE colE_at b2 fk_colE)

theorem gsum_single (f : Nat → Nat) (s0 : Nat) : ∀ N, (∀ s, s < N → s ≠ s0 → f s = 0) → s0 < N → gsum f N = f s0
  | 0, _, h => absurd h (Nat.not_lt_zero s0)
  | N + 1, hz, h => by
    show gsum f N + f N = f s0
    match Nat.lt_or_ge s0 N with
    | .inl l =>
      rw [gsum_single f s0 N (fun s hs => hz s (Nat.lt_succ_of_lt hs)) l, hz N (Nat.lt_succ_self N) (Nat.ne_of_gt l)]; rfl
    | .inr g =>
      have e : s0 = N := Nat.le_antisymm (Nat.le_of_lt_succ h) g
      have z : gsum f N = 0 := LibAccZsBlk.gsum_zero' f N (fun i hi => hz i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_of_eq e.symm))))
      rw [z, Nat.zero_add, e]

theorem sw_gs (a : Nat → Nat) (x : Nat → Bool) : ∀ n, sw a x n = gsum (fun j => cond (x j) (a j) 0) n
  | 0 => rfl
  | n + 1 => by
    show sw a x n + cond (x n) (a n) 0 = gsum (fun j => cond (x j) (a j) 0) n + cond (x n) (a n) 0
    rw [sw_gs a x n]

theorem gsum_blocks (f : Nat → Nat) (m : Nat) : ∀ k, gsum f (m * k) = gsum (fun b => gsum (fun t => f (m * b + t)) m) k
  | 0 => rfl
  | k + 1 => by
    show gsum f (m * k + m) = gsum (fun b => gsum (fun t => f (m * b + t)) m) k + gsum (fun t => f (m * k + t)) m
    rw [gsum_shift, gsum_blocks f m k]

theorem sw_colE (m s0 : Nat) (hs : s0 < m) (a : Nat → Nat) (y : Nat → Bool) (k : Nat) :
    sw a (colE m s0 y) (m * k) = sw (fun b => a (m * b + s0)) y k := by
  rw [sw_gs, sw_gs, gsum_blocks]
  apply gsum_congr
  intro b _
  apply gsum_single _ s0 m _ hs |>.trans
  · show cond (colE m s0 y (m * b + s0)) (a (m * b + s0)) 0 = cond (y b) (a (m * b + s0)) 0
    rw [colE_at m s0 y b s0 hs, LibMod.beq_self]; rfl
  · intro s hsm hne
    show cond (colE m s0 y (m * b + s)) (a (m * b + s)) 0 = 0
    rw [colE_at m s0 y b s hsm, LibAccMod2Affine.beq_ne hne]; rfl

theorem c2_colE (m s0 : Nat) (hs : s0 < m) (k r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool) (y : Nat → Bool) :
    C2m m (m * k) r a h T (colE m s0 y) = C2m m k r (fun g b => a g (m * b + s0)) h T y := by
  show T (md m (gsum (fun g => h g (md m (sw (a g) (colE m s0 y) (m * k)))) r))
    = T (md m (gsum (fun g => h g (md m (sw (fun b => a g (m * b + s0)) y k))) r))
  have e : gsum (fun g => h g (md m (sw (a g) (colE m s0 y) (m * k)))) r
      = gsum (fun g => h g (md m (sw (fun b => a g (m * b + s0)) y k))) r :=
    gsum_congr _ _ r (fun g _ => by rw [sw_colE m s0 hs (a g) y k])
  rw [e]

/-- **A depth-2 MOD_m circuit for fkM restricts, column by column, to one for b2.** -/
theorem dep2_b2 (m s0 : Nat) (hs : s0 < m) (k r : Nat) (a h : Nat → Nat → Nat) (T : Nat → Bool)
    (hC : ∀ x, C2m m (m * k) r a h T x = fkM m x k) :
    ∀ y, C2m m k r (fun g b => a g (m * b + s0)) h T y = b2 y k := fun y =>
  (c2_colE m s0 hs k r a h T y).symm.trans ((hC _).trans (fk_colE m s0 y hs k))

/-- **The fan-in splits into column fan-ins.** -/
theorem fanin_cols (m k : Nat) (a : Nat → Nat) :
    faninM m a (m * k) = gsum (fun s => faninM m (fun b => a (m * b + s)) k) m := by
  show gsum (fun j => ind (nzM m (a j))) (m * k) = gsum (fun s => gsum (fun b => ind (nzM m (a (m * b + s)))) k) m
  rw [gsum_blocks, gsum_swap]

end LibAccPairColR

#print axioms LibAccPairColR.gsum_single
#print axioms LibAccPairColR.sw_gs
#print axioms LibAccPairColR.gsum_blocks
#print axioms LibAccPairColR.sw_colE
#print axioms LibAccPairColR.c2_colE
#print axioms LibAccPairColR.dep2_b2
#print axioms LibAccPairColR.fanin_cols
