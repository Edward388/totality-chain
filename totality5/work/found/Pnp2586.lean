/-
  T330 piece 2586. found/Pnp2586 -- W53 attack (f), step f2d: MOD_2 of period-6 gates needs exponentially many gates for AND.
  A circuit with top MOD_2 (c xor XOR of gates) over t gates F_k (sum_j a_{kj} x_j), each F_k of period 6 (any
  function of the sum mod 6), that computes AND_n, satisfies (2n)^r <= Q^r (t(3 + 6n) + 1) whenever
  n = 2^a + 2 + r and Q + 2^a = 2n (w53f_and). For n = 2^{a+1} and 2^a = r + 2 this reads
  4^r <= 3^r (t(3 + 6n) + 1) (w53f_pow2), so t(3 + 6n) + 1 >= (4/3)^{n/2 - 2}.
    * w53f_and, w53f_pow2.
  CIC dependence: none.
-/
import found.Pnp2585
namespace Found.Pnp2586
set_option autoImplicit false
open Found.Pnp2576 (wp)
open Found.Pnp2579 (Gate xorG)
open Found.Pnp2585 (tsAll6 hF6 len_tsAll6)
open Found.Pnp2581 (pow_d lt_or_ge' pow_mul' pow_pos' idQ idN idM)

/-- **W53 attack (f2): the counting form for period-6 gates.** -/
theorem w53f_and (n a r Q : Nat) (c : Bool) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, xor c (xorG n gs x) = LibAccDagAnd.andB x n) (hn : n = (2 ^ a + 2) + r) (hQ : Q + 2 ^ a = 2 * n) :
    (2 * n) ^ r ≤ Q ^ r * (gs.length * (3 + 6 * n) + 1) := by
  obtain ⟨d, hd⟩ := pow_d a
  cases lt_or_ge' (Q ^ r * (gs.length * (3 + 6 * n) + 1)) ((2 * n) ^ r) with
  | inr h => exact h
  | inl hs =>
    apply False.elim
    exact Found.Pnp2575.no_small (fun w => (wp (n + w)).1) n a d Q n r hd.symm (by rw [<- hd]; exact hQ)
      (tsAll6 n c gs) (hF6 n c gs hp hC) (Found.Pnp2578.hF3_wp n a)
      (Found.Pnp2566.rng 0 n) (Found.Pnp2566.nd_rng 0 n) (by rw [Found.Pnp2566.len_rng]; exact hn) (by
        rw [Found.Pnp2566.len_rng]; exact Nat.le_refl n)
      (fun i hi => by
        have q := (Found.Pnp2566.mem_rng 0 n i hi).2
        rw [Nat.zero_add] at q; exact q)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (len_tsAll6 n c gs)) hs)

/-- **W53 attack (f2), exponential form: n = 2^{a+1}, 2^a = r + 2 gives 4^r <= 3^r (t(3 + 6n) + 1).** -/
theorem w53f_pow2 (a r : Nat) (hr : 2 ^ a = r + 2) (c : Bool) (gs : List Gate)
    (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v)
    (hC : forall x, xor c (xorG (2 ^ (a + 1)) gs x) = LibAccDagAnd.andB x (2 ^ (a + 1))) :
    4 ^ r ≤ 3 ^ r * (gs.length * (3 + 6 * 2 ^ (a + 1)) + 1) := by
  have hn : 2 ^ (a + 1) = (2 ^ a + 2) + r := by rw [Found.Pnp2564.two_pow, hr]; exact idN r
  have hQ : 3 * 2 ^ a + 2 ^ a = 2 * 2 ^ (a + 1) := by rw [Found.Pnp2564.two_pow]; exact idQ _
  have h := w53f_and (2 ^ (a + 1)) a r (3 * 2 ^ a) c gs hp hC hn hQ
  generalize gs.length * (3 + 6 * 2 ^ (a + 1)) + 1 = K at h ⊢
  have e2 : 2 * 2 ^ (a + 1) = 4 * 2 ^ a := by rw [Found.Pnp2564.two_pow]; lib_nat
  rw [e2, pow_mul', pow_mul', idM] at h
  have hpos : 0 < (2 ^ a) ^ r := pow_pos' (2 ^ a) (by rw [hr]; exact Nat.succ_le_succ (Nat.zero_le _)) r
  cases lt_or_ge' (3 ^ r * K) (4 ^ r) with
  | inr h2 => exact h2
  | inl h2 =>
    apply False.elim
    have h3 : (3 ^ r * K + 1) * (2 ^ a) ^ r ≤ 4 ^ r * (2 ^ a) ^ r := Nat.mul_le_mul_right _ h2
    have h4 : 3 ^ r * K * (2 ^ a) ^ r + (2 ^ a) ^ r ≤ 4 ^ r * (2 ^ a) ^ r := by
      have e : (3 ^ r * K + 1) * (2 ^ a) ^ r = 3 ^ r * K * (2 ^ a) ^ r + (2 ^ a) ^ r := by lib_nat
      rw [<- e]; exact h3
    have h5 := Nat.le_trans h4 h
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) h5)

end Found.Pnp2586

#print axioms Found.Pnp2586.w53f_and
#print axioms Found.Pnp2586.w53f_pow2
