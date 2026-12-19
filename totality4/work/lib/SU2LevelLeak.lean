/-
  lib/SU2LevelLeak.lean — T46 shared library: how one step on the strip {0, ..., k} loses multiplicity and dimension
  at its two walls, for any function g with g(k + 1) = 0, and for level-k walks with arbitrary start.
    strip_tot     Σ_(n≤k) gs g n + g 0 + g k = 2 Σ_(n≤k) g n
    strip_dim     Σ_(n≤k) (n+1) gs g n + (k+2) g k = 2 Σ_(n≤k) (n+1) g n
    V_tot_leak, V_dim_leak    the two sums for V k i m, i ≤ k
    V_dim_le, V_tot_le        Σ (n+1) V k i m n ≤ (i+1) 2^m,  Σ V k i m n ≤ 2^m
    end_swap      Σ_(i≤k) V k i m k = Σ_(i≤k) V k i m 0
    all_leak      Σ_(i,n≤k) V k i (m+1) n + 2 Σ_(n≤k) V k 0 m n = 2 Σ_(i,n≤k) V k i m n
    leak_check    spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelSym
import lib.SU2LevelMoments
import lib.SU2LevelFree

namespace LibSU2LevelLeak
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2LevelMoments LibSU2LevelStart LibSU2LevelSym

/-- **Multiplicity lost in one step on the strip.** -/
theorem strip_tot (g : Nat → Nat) (k : Nat) (top : g (k + 1) = 0) :
    sN (gs g) (k + 1) + g 0 + g k = 2 * sN g (k + 1) := by
  have t := edge (fun _ => 1) g k
  rw [one_strip, one_strip, one_strip] at t
  have hA : sN (fun n => g (n + 1)) (k + 1) = sN (fun n => g (n + 1)) k := by
    show sN _ k + g (k + 1) = _
    rw [top]; rfl
  have front : sN g (k + 1) = g 0 + sN (fun n => g (n + 1)) k := sN_front _ k
  have back : sN g (k + 1) = sN g k + g k := rfl
  have two : 2 * sN g (k + 1) = (g 0 + sN (fun n => g (n + 1)) k) + (sN g k + g k) := by
    rw [← front, ← back]; lib_nat
  rw [t, hA, two]
  show _ + sN g k + g 0 + g k = _
  generalize sN g k = T; generalize sN (fun n => g (n + 1)) k = U; generalize g 0 = a; generalize g k = b
  lib_nat

/-- **Dimension lost in one step on the strip: only at the top wall.** -/
theorem strip_dim (g : Nat → Nat) (k : Nat) (top : g (k + 1) = 0) :
    sN (fun n => (n + 1) * gs g n) (k + 1) + (k + 2) * g k = 2 * sN (fun n => (n + 1) * g n) (k + 1) := by
  have t := edge (fun n => n + 1) g k
  have hA : sN (fun n => (n + 1) * g (n + 1)) (k + 1) = sN (fun n => (n + 1) * g (n + 1)) k := by
    show sN _ k + (k + 1) * g (k + 1) = _
    rw [top, Nat.mul_zero]; rfl
  have hB : sN (fun n => (n + 1 + 1) * g n) k = sN (fun n => (n + 1) * g n) k + sN g k := by
    rw [← sN_add]; exact sN_congr _ _ (fun n => by generalize g n = x; lib_nat) k
  have hP : sN (fun n => (n + 1 + 1) * g (n + 1)) k = sN (fun n => (n + 1) * g (n + 1)) k + sN (fun n => g (n + 1)) k := by
    rw [← sN_add]; exact sN_congr _ _ (fun n => by generalize g (n + 1) = x; lib_nat) k
  have front : sN (fun n => (n + 1) * g n) (k + 1) = 1 * g 0 + sN (fun n => (n + 1 + 1) * g (n + 1)) k := sN_front _ k
  have back : sN (fun n => (n + 1) * g n) (k + 1) = sN (fun n => (n + 1) * g n) k + (k + 1) * g k := rfl
  have tel : sN g k + g k = g 0 + sN (fun n => g (n + 1)) k := sN_front g k
  have two : 2 * sN (fun n => (n + 1) * g n) (k + 1)
      = (1 * g 0 + sN (fun n => (n + 1 + 1) * g (n + 1)) k) + (sN (fun n => (n + 1) * g n) k + (k + 1) * g k) := by
    rw [← front, ← back]; lib_nat
  rw [t, hA, hB, two, hP]
  generalize sN (fun n => (n + 1) * g (n + 1)) k = A
  generalize sN (fun n => (n + 1) * g n) k = Q
  generalize sN g k = T at tel ⊢
  generalize sN (fun n => g (n + 1)) k = U at tel ⊢
  generalize g 0 = x at tel ⊢
  generalize g k = y at tel ⊢
  have e1 : A + (Q + T) + (k + 2) * y = (A + Q + (k + 1) * y) + (T + y) := by lib_nat
  have e2 : 1 * x + (A + U) + (Q + (k + 1) * y) = (A + Q + (k + 1) * y) + (x + U) := by lib_nat
  rw [e1, e2, tel]

/-- **Multiplicity leak for start i.** -/
theorem V_tot_leak (k i m : Nat) (hi : i ≤ k) :
    sN (fun n => V k i (m + 1) n) (k + 1) + V k i m 0 + V k i m k = 2 * sN (fun n => V k i m n) (k + 1) := by
  rw [sN_congr_lt _ (gs (V k i m)) (k + 1) (fun n hn => V_succ k i m n (Nat.le_of_lt_succ hn))]
  exact strip_tot (V k i m) k (V_top k i hi m (k + 1) (Nat.lt_succ_self k))

/-- **Dimension leak for start i.** -/
theorem V_dim_leak (k i m : Nat) (hi : i ≤ k) :
    sN (fun n => (n + 1) * V k i (m + 1) n) (k + 1) + (k + 2) * V k i m k = 2 * sN (fun n => (n + 1) * V k i m n) (k + 1) := by
  rw [sN_congr_lt _ (fun n => (n + 1) * gs (V k i m) n) (k + 1) (fun n hn => by rw [V_succ k i m n (Nat.le_of_lt_succ hn)])]
  exact strip_dim (V k i m) k (V_top k i hi m (k + 1) (Nat.lt_succ_self k))

theorem pow_dbl (c m : Nat) : 2 * (c * 2 ^ m) = c * 2 ^ (m + 1) := by
  show 2 * (c * 2 ^ m) = c * (2 ^ m * 2)
  generalize 2 ^ m = x; lib_nat

/-- **The untruncated dimension (i + 1) 2^m is an upper bound.** -/
theorem V_dim_le (k i : Nat) (hi : i ≤ k) : ∀ m, sN (fun n => (n + 1) * V k i m n) (k + 1) ≤ (i + 1) * 2 ^ m
  | 0 => by
    have e : sN (fun n => (n + 1) * V k i 0 n) (k + 1) = i + 1 := by
      rw [sN_congr _ (fun n => (n + 1) * dl n i) (fun n => by
        show (n + 1) * dl i n = _; rw [LibSU2PathSym.dl_symm])]
      exact (sum_delta (fun n => n + 1) i k).1 hi
    rw [e]; exact Nat.le_of_eq (Nat.mul_one _).symm
  | m + 1 => by
    have l := V_dim_leak k i m hi
    rw [← pow_dbl]
    exact Nat.le_trans (Nat.le.intro l) (Nat.mul_le_mul_left 2 (V_dim_le k i hi m))

theorem V_tot_le (k i : Nat) (hi : i ≤ k) : ∀ m, sN (fun n => V k i m n) (k + 1) ≤ 2 ^ m
  | 0 => by
    have e : sN (fun n => V k i 0 n) (k + 1) = 1 := by
      rw [sN_congr _ (fun n => 1 * dl n i) (fun n => by
        show dl i n = _; rw [LibSU2PathSym.dl_symm, Nat.one_mul])]
      exact (sum_delta (fun _ => 1) i k).1 hi
    rw [e]; exact Nat.le_refl 1
  | m + 1 => by
    have l := V_tot_leak k i m hi
    rw [Nat.add_assoc] at l
    have p : 2 * 2 ^ m = 2 ^ (m + 1) := by show 2 * 2 ^ m = 2 ^ m * 2; exact Nat.mul_comm _ _
    rw [← p]
    exact Nat.le_trans (Nat.le.intro l) (Nat.mul_le_mul_left 2 (V_tot_le k i hi m))

theorem sN_two_mul (f : Nat → Nat) : ∀ M, sN (fun i => 2 * f i) M = 2 * sN f M
  | 0 => rfl
  | M + 1 => by
    show sN (fun i => 2 * f i) M + 2 * f M = 2 * (sN f M + f M)
    rw [sN_two_mul f M, Nat.mul_add]

/-- **Sum over starts of the walks ending at k equals the same sum at 0 (simple current).** -/
theorem end_swap (k m : Nat) : sN (fun i => V k i m k) (k + 1) = sN (fun i => V k i m 0) (k + 1) := by
  rw [sN_congr_lt (fun i => V k i m k) (fun i => V k k m i) (k + 1)
      (fun i hi => V_symm k m i k (Nat.le_of_lt_succ hi) (Nat.le_refl k)),
    sN_congr_lt (fun i => V k i m 0) (fun i => V k 0 m i) (k + 1)
      (fun i hi => V_symm k m i 0 (Nat.le_of_lt_succ hi) (Nat.zero_le k))]
  have e := LibSU2LevelFree.sN_rel (fun i => V k 0 m i) (k + 1) (fun _ => 0) (fun i => V k k m i) (fun n i h => by
    rw [Nat.zero_add]
    exact V_current k 0 k (Nat.zero_add k) m i n ((Nat.add_comm i n).trans (Nat.succ.inj h)))
  rw [← e, sN_zero (fun _ => 0) (k + 1) (fun _ _ => rfl), Nat.zero_add]

/-- **All walks on the strip: one step loses twice the walks that end at 0.** -/
theorem all_leak (k m : Nat) :
    sN (fun i => sN (fun n => V k i (m + 1) n) (k + 1)) (k + 1) + 2 * sN (fun n => V k 0 m n) (k + 1)
      = 2 * sN (fun i => sN (fun n => V k i m n) (k + 1)) (k + 1) := by
  have z : sN (fun i => V k i m 0) (k + 1) = sN (fun n => V k 0 m n) (k + 1) :=
    sN_congr_lt _ _ _ (fun i hi => V_symm k m i 0 (Nat.le_of_lt_succ hi) (Nat.zero_le k))
  rw [← sN_two_mul (fun i => sN (fun n => V k i m n) (k + 1)), ← sN_congr_lt _ _ (k + 1) (fun i hi => V_tot_leak k i m (Nat.le_of_lt_succ hi)),
    sN_add (fun i => sN (fun n => V k i (m + 1) n) (k + 1) + V k i m 0) (fun i => V k i m k), sN_add, end_swap, z]
  generalize sN (fun i => sN (fun n => V k i (m + 1) n) (k + 1)) (k + 1) = a
  generalize sN (fun n => V k 0 m n) (k + 1) = b
  lib_nat

/-- **Spot checks at k = 3: 26 walks of length 4 and 42 = 2 · 26 − 2 · 5 of length 5.** -/
theorem leak_check : sN (fun n => V 3 1 3 n) 4 = 5 ∧ sN (fun n => V 3 1 4 n) 4 = 8 ∧
    sN (fun n => (n + 1) * V 3 1 4 n) 4 = 22 ∧ sN (fun i => sN (fun n => V 3 i 4 n) 4) 4 = 26 ∧
    sN (fun i => sN (fun n => V 3 i 5 n) 4) 4 = 42 ∧ sN (fun n => V 3 0 4 n) 4 = 5 := by decide

end LibSU2LevelLeak

#print axioms LibSU2LevelLeak.strip_tot
#print axioms LibSU2LevelLeak.strip_dim
#print axioms LibSU2LevelLeak.V_tot_leak
#print axioms LibSU2LevelLeak.V_dim_leak
#print axioms LibSU2LevelLeak.pow_dbl
#print axioms LibSU2LevelLeak.V_dim_le
#print axioms LibSU2LevelLeak.V_tot_le
#print axioms LibSU2LevelLeak.sN_two_mul
#print axioms LibSU2LevelLeak.end_swap
#print axioms LibSU2LevelLeak.all_leak
#print axioms LibSU2LevelLeak.leak_check
