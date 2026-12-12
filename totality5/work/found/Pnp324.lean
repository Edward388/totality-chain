/-
  T330 piece 324. found/Pnp324 -- the code of a local rule has exactly k 2^(3k) bits (route W,
  circuit side: the description length of the uniform circuits).

  The k tables of the code of a rule (Pnp319 encR) have 2^(3k) bits each, so the code has
  k 2^(3k) bits (len_encR). Every rule with k bits per cell is, on windows of 3k bits and output
  bits below k, the decoded rule of a bit string of exactly that length (rule_code); so there are
  at most 2^(k 2^(3k)) rules up to what the layered circuit sees, and with Pnp320 the circuit of a
  language decided within T0 steps on inputs of length n is described by k 2^(3k) bits for the
  machine, the depth and the input.
    * len_blocks, len_encR, rule_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp323

namespace Found.Pnp324

open Found.Pnp9 (pow2)
open Found.Pnp314 (len_app)
open Found.Pnp319 (tbl len_tbl blocks encR decR dec_rule)

theorem len_blocks (delta : List Bool -> Nat -> Bool) (m : Nat) : forall s n : Nat,
    (blocks delta m s n).length = n * pow2 m
  | _, 0 => by
    show 0 = 0 * pow2 m
    rw [Nat.zero_mul]
  | s, n + 1 => by
    show (tbl m (fun w => delta w s) ++ blocks delta m (s + 1) n).length = (n + 1) * pow2 m
    rw [len_app, len_tbl, len_blocks delta m (s + 1) n, Nat.succ_mul, Nat.add_comm]

theorem len_encR (delta : List Bool -> Nat -> Bool) (k : Nat) : (encR delta k).length = k * pow2 (k + (k + k)) :=
  len_blocks delta (k + (k + k)) 0 k

/-- Every rule is, where the circuit reads it, decoded from a string of k 2^(3k) bits. -/
theorem rule_code (delta : List Bool -> Nat -> Bool) (k : Nat) :
    Exists fun t : List Bool => t.length = k * pow2 (k + (k + k)) /\
      forall w b, w.length = k + (k + k) -> b < k -> decR t k w b = delta w b :=
  Exists.intro (encR delta k) (And.intro (len_encR delta k) (fun w b hw hb => dec_rule delta k w hw b hb))

end Found.Pnp324

#print axioms Found.Pnp324.len_blocks
#print axioms Found.Pnp324.len_encR
#print axioms Found.Pnp324.rule_code
