/-
  T330 piece 2581. found/Pnp2581 -- W53 attack (d) closed: MOD_2 of MOD_3 needs exponentially many gates for AND.
  A circuit with top MOD_2 (c xor XOR of gates) over t gates F_k (sum_j a_{kj} x_j), each F_k of period 3 (any
  function of the sum mod 3), that computes AND_n, satisfies (2n)^r <= Q^r (3t + 1) whenever n = 2^a + 2 + r and
  Q + 2^a = 2n (w53_and). For n = 2^{a+1} and 2^a = r + 2 this reads 4^r <= 3^r (3t + 1), so
  3t + 1 >= (4/3)^{n/2 - 2} (w53_pow2).
    * pow_d, lt_or_ge', w53_and, pow_mul', pow_pos', idQ, idN, idM, w53_pow2.
  CIC dependence: none.
-/
import found.Pnp2580
namespace Found.Pnp2581
set_option autoImplicit false
open Found.Pnp2576 (wp)
open Found.Pnp2579 (Gate xorG allD len_allD)
open Found.Pnp2580 (tsOf hF_circ len_tsOf)

theorem pow_d : forall a : Nat, exists d, 2 ^ a = d + 1
  | 0 => ⟨0, rfl⟩
  | a + 1 => by
    obtain ⟨d, hd⟩ := pow_d a
    exact ⟨d + d + 1, by rw [Found.Pnp2564.two_pow, hd]; lib_nat⟩

theorem lt_or_ge' : forall a b : Nat, a < b \/ b ≤ a
  | 0, 0 => Or.inr (Nat.le_refl 0)
  | 0, _ + 1 => Or.inl (Nat.succ_pos _)
  | _ + 1, 0 => Or.inr (Nat.zero_le _)
  | a + 1, b + 1 => match lt_or_ge' a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr h => Or.inr (Nat.succ_le_succ h)

/-- **W53 attack (d): the counting form.** -/
theorem w53_and (n a r Q : Nat) (c : Bool) (gs : List Gate) (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 3) = g.2 v)
    (hC : forall x, xor c (xorG n gs x) = LibAccDagAnd.andB x n) (hn : n = (2 ^ a + 2) + r) (hQ : Q + 2 ^ a = 2 * n) :
    (2 * n) ^ r ≤ Q ^ r * (3 * gs.length + 1) := by
  obtain ⟨d, hd⟩ := pow_d a
  cases lt_or_ge' (Q ^ r * (3 * gs.length + 1)) ((2 * n) ^ r) with
  | inr h => exact h
  | inl hs =>
    apply False.elim
    have hlen : (tsOf n (allD c gs)).length ≤ 3 * gs.length + 1 := by
      rw [<- len_allD c gs]; exact len_tsOf n (allD c gs)
    exact Found.Pnp2575.no_small (fun w => (wp (n + w)).1) n a d Q n r hd.symm (by rw [<- hd]; exact hQ)
      (tsOf n (allD c gs)) (hF_circ n c gs hp hC) (Found.Pnp2578.hF3_wp n a)
      (Found.Pnp2566.rng 0 n) (Found.Pnp2566.nd_rng 0 n) (by rw [Found.Pnp2566.len_rng]; exact hn) (by
        rw [Found.Pnp2566.len_rng]; exact Nat.le_refl n)
      (fun i hi => by
        have q := (Found.Pnp2566.mem_rng 0 n i hi).2
        rw [Nat.zero_add] at q; exact q)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hlen) hs)

theorem pow_mul' (a b : Nat) : forall r : Nat, (a * b) ^ r = a ^ r * b ^ r
  | 0 => rfl
  | r + 1 => by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, pow_mul' a b r]; lib_nat

theorem pow_pos' (b : Nat) (hb : 1 ≤ b) : forall r : Nat, 1 ≤ b ^ r
  | 0 => Nat.le_refl 1
  | r + 1 => by rw [Nat.pow_succ]; exact Nat.mul_le_mul (pow_pos' b hb r) hb

theorem idQ (X : Nat) : 3 * X + X = 2 * (X + X) := by lib_nat
theorem idN (r : Nat) : (r + 2) + (r + 2) = ((r + 2) + 2) + r := by lib_nat
theorem idM (A B C : Nat) : A * B * C = A * C * B := by lib_nat

/-- **W53 attack (d), exponential form: n = 2^{a+1}, 2^a = r + 2 gives 4^r <= 3^r (3t + 1).** -/
theorem w53_pow2 (a r : Nat) (hr : 2 ^ a = r + 2) (c : Bool) (gs : List Gate)
    (hp : forall g, List.Mem g gs -> forall v, g.2 (v + 3) = g.2 v)
    (hC : forall x, xor c (xorG (2 ^ (a + 1)) gs x) = LibAccDagAnd.andB x (2 ^ (a + 1))) :
    4 ^ r ≤ 3 ^ r * (3 * gs.length + 1) := by
  have hn : 2 ^ (a + 1) = (2 ^ a + 2) + r := by rw [Found.Pnp2564.two_pow, hr]; exact idN r
  have hQ : 3 * 2 ^ a + 2 ^ a = 2 * 2 ^ (a + 1) := by rw [Found.Pnp2564.two_pow]; exact idQ _
  have h := w53_and (2 ^ (a + 1)) a r (3 * 2 ^ a) c gs hp hC hn hQ
  have e2 : 2 * 2 ^ (a + 1) = 4 * 2 ^ a := by rw [Found.Pnp2564.two_pow]; lib_nat
  rw [e2, pow_mul', pow_mul', idM] at h
  have hpos : 0 < (2 ^ a) ^ r := pow_pos' (2 ^ a) (by rw [hr]; exact Nat.succ_le_succ (Nat.zero_le _)) r
  cases lt_or_ge' (3 ^ r * (3 * gs.length + 1)) (4 ^ r) with
  | inr h2 => exact h2
  | inl h2 =>
    apply False.elim
    have h3 : (3 ^ r * (3 * gs.length + 1) + 1) * (2 ^ a) ^ r ≤ 4 ^ r * (2 ^ a) ^ r := Nat.mul_le_mul_right _ h2
    have h4 : 3 ^ r * (3 * gs.length + 1) * (2 ^ a) ^ r + (2 ^ a) ^ r ≤ 4 ^ r * (2 ^ a) ^ r := by
      have e : (3 ^ r * (3 * gs.length + 1) + 1) * (2 ^ a) ^ r = 3 ^ r * (3 * gs.length + 1) * (2 ^ a) ^ r + (2 ^ a) ^ r := by
        lib_nat
      rw [<- e]; exact h3
    have h5 := Nat.le_trans h4 h
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hpos) h5)

end Found.Pnp2581

#print axioms Found.Pnp2581.pow_d
#print axioms Found.Pnp2581.lt_or_ge'
#print axioms Found.Pnp2581.w53_and
#print axioms Found.Pnp2581.pow_mul'
#print axioms Found.Pnp2581.pow_pos'
#print axioms Found.Pnp2581.idQ
#print axioms Found.Pnp2581.idN
#print axioms Found.Pnp2581.idM
#print axioms Found.Pnp2581.w53_pow2
