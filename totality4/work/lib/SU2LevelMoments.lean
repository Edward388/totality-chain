/-
  lib/SU2LevelMoments.lean — T46 shared library: weighted sums of the level-k walk counts W_k(m, n) (lib/SU2Walks),
  i.e. how tensoring with chi_1 at level k loses dimension and multiplicity at the top object chi_k.
    sN_congr_lt  sums agree when the summands agree below the bound
    W_gs         n ≤ k  ->  W_k(m + 1, n) = W_k(m, n − 1) + W_k(m, n + 1)
    transfer_k   Σ_(n≤k) w(n) W_k(m+1, n) = Σ_(n≤k) w(n) W_k(m, n+1) + Σ_(n<k) w(n+1) W_k(m, n)
    dim_leak     Σ_(n≤k) (n+1) W_k(m+1, n) + (k+2) W_k(m, k) = 2 Σ_(n≤k) (n+1) W_k(m, n)
    tot_leak     Σ_(n≤k) W_k(m+1, n) + W_k(m, 0) + W_k(m, k) = 2 Σ_(n≤k) W_k(m, n)
    level_mom_check   spot checks at k = 2, m = 6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2BfConv

namespace LibSU2LevelMoments
open LibSU2Walks LibSU2WalkImages LibSU2BfConv

theorem sN_congr_lt (f g : Nat → Nat) : ∀ R, (∀ n, n < R → f n = g n) → sN f R = sN g R
  | 0, _ => rfl
  | R + 1, h => by
    show sN f R + f R = sN g R + g R
    rw [sN_congr_lt f g R (fun n hn => h n (Nat.lt_succ_of_lt hn)), h R (Nat.lt_succ_self R)]

/-- **W_k(m + 1, n) = gs (W_k(m, ·)) (n) for n ≤ k.** -/
theorem W_gs (k m : Nat) : ∀ n, n ≤ k → W k (m + 1) n = gs (W k m) n
  | 0, _ => rfl
  | n + 1, h => by rw [W_succ k m n h]; rfl

/-- **Level-k transfer of one step onto the weight (edge form).** -/
theorem transfer_k (w : Nat → Nat) (k m : Nat) :
    sN (fun n => w n * W k (m + 1) n) (k + 1)
      = sN (fun n => w n * W k m (n + 1)) (k + 1) + sN (fun n => w (n + 1) * W k m n) k := by
  rw [sN_congr_lt _ (fun n => w n * gs (W k m) n) (k + 1) (fun n hn => by rw [W_gs k m n (Nat.le_of_lt_succ hn)]), edge]

theorem one_strip (f : Nat → Nat) (R : Nat) : sN (fun n => 1 * f n) R = sN f R :=
  sN_congr _ _ (fun _ => Nat.one_mul _) R

/-- **Dimension leak: Σ (n+1) W_k(m+1, n) + (k+2) W_k(m, k) = 2 Σ (n+1) W_k(m, n).** -/
theorem dim_leak (k m : Nat) :
    sN (fun n => (n + 1) * W k (m + 1) n) (k + 1) + (k + 2) * W k m k = 2 * sN (fun n => (n + 1) * W k m n) (k + 1) := by
  rw [transfer_k (fun n => n + 1) k m]
  have top : W k m (k + 1) = 0 := W_top k m (k + 1) (Nat.lt_succ_self k)
  have hA : sN (fun n => (n + 1) * W k m (n + 1)) (k + 1) = sN (fun n => (n + 1) * W k m (n + 1)) k := by
    show sN _ k + (k + 1) * W k m (k + 1) = _
    rw [top, Nat.mul_zero]; rfl
  have hB : sN (fun n => (n + 1 + 1) * W k m n) k = sN (fun n => (n + 1) * W k m n) k + sN (fun n => W k m n) k := by
    rw [← sN_add]
    exact sN_congr _ _ (fun n => by generalize W k m n = x; lib_nat) k
  have hP : sN (fun n => (n + 1 + 1) * W k m (n + 1)) k = sN (fun n => (n + 1) * W k m (n + 1)) k + sN (fun n => W k m (n + 1)) k := by
    rw [← sN_add]
    exact sN_congr _ _ (fun n => by generalize W k m (n + 1) = x; lib_nat) k
  have front : sN (fun n => (n + 1) * W k m n) (k + 1) = 1 * W k m 0 + sN (fun n => (n + 1 + 1) * W k m (n + 1)) k := sN_front _ k
  have back : sN (fun n => (n + 1) * W k m n) (k + 1) = sN (fun n => (n + 1) * W k m n) k + (k + 1) * W k m k := rfl
  have tel : sN (fun n => W k m n) k + W k m k = W k m 0 + sN (fun n => W k m (n + 1)) k := sN_front (fun n => W k m n) k
  have two : 2 * sN (fun n => (n + 1) * W k m n) (k + 1)
      = (1 * W k m 0 + sN (fun n => (n + 1 + 1) * W k m (n + 1)) k) + (sN (fun n => (n + 1) * W k m n) k + (k + 1) * W k m k) := by
    rw [← front, ← back]; lib_nat
  rw [hA, hB, two, hP]
  generalize sN (fun n => (n + 1) * W k m (n + 1)) k = A at *
  generalize sN (fun n => (n + 1) * W k m n) k = Q at *
  generalize sN (fun n => W k m n) k = T at *
  generalize sN (fun n => W k m (n + 1)) k = U at *
  generalize W k m 0 = W0 at *
  generalize W k m k = Wk at *
  have e1 : A + (Q + T) + (k + 2) * Wk = (A + Q + (k + 1) * Wk) + (T + Wk) := by lib_nat
  have e2 : 1 * W0 + (A + U) + (Q + (k + 1) * Wk) = (A + Q + (k + 1) * Wk) + (W0 + U) := by lib_nat
  rw [e1, e2, tel]

/-- **Multiplicity leak: Σ W_k(m+1, n) + W_k(m, 0) + W_k(m, k) = 2 Σ W_k(m, n).** -/
theorem tot_leak (k m : Nat) :
    sN (fun n => W k (m + 1) n) (k + 1) + W k m 0 + W k m k = 2 * sN (fun n => W k m n) (k + 1) := by
  have t := transfer_k (fun _ => 1) k m
  rw [one_strip, one_strip, one_strip] at t
  rw [t]
  have top : W k m (k + 1) = 0 := W_top k m (k + 1) (Nat.lt_succ_self k)
  have hA : sN (fun n => W k m (n + 1)) (k + 1) = sN (fun n => W k m (n + 1)) k := by
    show sN _ k + W k m (k + 1) = _
    rw [top]; rfl
  have front : sN (W k m) (k + 1) = W k m 0 + sN (fun n => W k m (n + 1)) k := sN_front _ k
  have back : sN (W k m) (k + 1) = sN (W k m) k + W k m k := rfl
  have two : 2 * sN (fun n => W k m n) (k + 1) = (W k m 0 + sN (fun n => W k m (n + 1)) k) + (sN (W k m) k + W k m k) := by
    show 2 * sN (W k m) (k + 1) = _
    rw [← front, ← back]; lib_nat
  rw [hA, two]
  generalize sN (W k m) k = T; generalize sN (fun n => W k m (n + 1)) k = U
  generalize W k m 0 = a; generalize W k m k = b
  lib_nat

/-- **Spot checks at k = 2, m = 6.** -/
theorem level_mom_check : sN (fun n => (n + 1) * W 2 6 n) 3 = 16 ∧ sN (fun n => W 2 6 n) 3 = 8 := by decide

end LibSU2LevelMoments

#print axioms LibSU2LevelMoments.sN_congr_lt
#print axioms LibSU2LevelMoments.W_gs
#print axioms LibSU2LevelMoments.transfer_k
#print axioms LibSU2LevelMoments.one_strip
#print axioms LibSU2LevelMoments.dim_leak
#print axioms LibSU2LevelMoments.tot_leak
#print axioms LibSU2LevelMoments.level_mom_check
