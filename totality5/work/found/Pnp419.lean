/-
  T330 piece 419. found/Pnp419 -- parity is not in AC0: for every depth d + 1 and every polynomial
  size bound (n + 1)^c there are arbitrarily large n such that no circuit of that depth with fan-in
  at most (n + 1)^c - 1 on the variables below n computes parity of n bits
  (route W: sixty-first piece).

  For r large, n = K r 0 1 (2d + 2) + (r + 1) satisfies n + 1 <= B^(2d+3) with B = 16 (r + 1) + 2
  (Pnp415.K_bound), so ((n + 1)^c)^(d+1) is at most a fixed polynomial in r (pw, pe_pw), which is
  below 2^(r+1) from some r on (Owf17.eventually_pow2); then Pnp418.circuit_parity applies.
    * bB, pw, pe_pw, le_B, parity_not_ac0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp418

namespace Found.Pnp419

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp415 (K K_bound)
open Found.Pnp416 (pow_le')
open Found.Pnp417 (evA dbl)
open Found.Pnp418 (Ref Gate AllG AllR VarsR unf circuit_parity)
open Found.Pnp217 (parN)

/-- The polynomial 16 (x + 1) + 2. -/
def bB : PE := .add (.mul (.c 16) (.add .x (.c 1))) (.c 2)

/-- The k-th power of a polynomial expression. -/
def pw (a : PE) : Nat -> PE
  | 0 => .c 1
  | k + 1 => .mul (pw a k) a

theorem pe_pw (a : PE) (n : Nat) : forall k, pe (pw a k) n = pe a n ^ k
  | 0 => rfl
  | k + 1 => by
    show pe (pw a k) n * pe a n = pe a n ^ k * pe a n
    rw [pe_pw a n k]

theorem le_B (r t : Nat) :
    K r 0 1 t + (r + 1) + 1 <= (16 * (r + 1) + 2) ^ (t + 1) := by
  have hN : K r 0 1 t + (r + 1) <= (16 * (r + 1) + 2) ^ t * (0 + (r + 1)) :=
    K_bound r 0 t 1 (Nat.le_add_left 1 r)
  rw [Nat.zero_add] at hN
  have hpos : 1 <= (16 * (r + 1) + 2) ^ t :=
    Found.Owf17.pow_mono_exp _ (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 (16 * (r + 1)))) 0 t
      (Nat.zero_le t)
  have h16 : r + 1 <= 16 * (r + 1) := Nat.le_mul_of_pos_left (r + 1) (Nat.zero_lt_succ 15)
  have hB : r + 1 + 1 <= 16 * (r + 1) + 2 := Nat.le_trans (Nat.succ_le_succ h16) (Nat.le_succ _)
  show _ <= (16 * (r + 1) + 2) ^ t * (16 * (r + 1) + 2)
  refine Nat.le_trans (Nat.add_le_add hN hpos) ?_
  show (16 * (r + 1) + 2) ^ t * (r + 1 + 1) <= _
  exact Nat.mul_le_mul_left _ hB

/-- Parity is not in AC0. -/
theorem parity_not_ac0 (c d n0 : Nat) : Exists fun n => n0 <= n /\
    forall (m : Nat) (G : List Gate) (o : Ref), m + 1 <= (n + 1) ^ c ->
      AllG (fun g => g.2.length <= m) G -> AllG (fun g => AllR (VarsR n) g.2) G -> VarsR n o ->
      Not (forall a, evA a (unf (d + 1) G o) = parN a n) := by
  have ⟨R, hR⟩ := Found.Owf17.eventually_pow2 (pw (pw (pw bB (dbl d + 1 + 1 + 1)) c) (d + 1))
  refine ⟨K (R + n0) 0 1 (dbl d + 1 + 1) + (R + n0 + 1) + 0, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left n0 R) (Nat.le_succ _)) (Nat.le_add_left _ _)
  · intro m G o hm hfan hvG hvo hf
    refine circuit_parity (R + n0) 0 d 0 m G o hfan ?_ hvG hvo hf
    have h1 := le_B (R + n0) (dbl d + 1 + 1)
    have h2 : (m + 1) ^ (d + 1) <= pe (pw (pw (pw bB (dbl d + 1 + 1 + 1)) c) (d + 1)) (R + n0) := by
      rw [pe_pw, pe_pw, pe_pw]
      exact pow_le' _ _ (Nat.le_trans hm (pow_le' _ _ h1 c)) (d + 1)
    refine Nat.le_trans h2 (Nat.le_trans (hR (R + n0) (Nat.le_add_right R n0)) ?_)
    rw [Found.Owf120.pow2_pow]
    exact Found.Owf17.pow_mono_exp 2 (Nat.le_succ 1) _ _ (Nat.le_succ _)

end Found.Pnp419

#print axioms Found.Pnp419.pe_pw
#print axioms Found.Pnp419.le_B
#print axioms Found.Pnp419.parity_not_ac0
