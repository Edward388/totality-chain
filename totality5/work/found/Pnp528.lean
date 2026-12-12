/-
  T330 piece 528. found/Pnp528 -- the work bound in closed form (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Theorem 1.1; the bits fixed at the levels add up to n minus
  the stars of the last level).

  With Li t n the stars after t + 1 levels (L iterated) and Gp t n M the product of the factors
  2 cnt(M_i, s n_i) over the levels, for L n + D n = n
      wb t n M * 2^(Li t n) = Gp t n M * 2^n * 2 Bk k (Li t n)                         (wb_eq),
  so the work is 2^n times Gp times 2 Bk k l / 2^l for the l = Li t n stars of the last level.
    * pow2_add', Li, Gp, a0, a1, wb_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp527
import lib.Semi

namespace Found.Pnp528

open Found.Pnp333 (Bk)
open Found.Pnp442 (cnt)
open Found.Pnp501 (nb)
open Found.Pnp527 (wb)

theorem pow2_add' (a : Nat) : forall b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show 2 ^ (a + b) * 2 = 2 ^ a * (2 ^ b * 2)
    rw [pow2_add' a b, Found.Owf10.mul_assoc']

/-- The stars after t + 1 levels. -/
def Li (L : Nat -> Nat) : Nat -> Nat -> Nat
  | 0, n => L n
  | t + 1, n => Li L t (L n)

/-- The product of the region factors of the levels. -/
def Gp (k : Nat) (L s : Nat -> Nat) : Nat -> Nat -> Nat -> Nat
  | 0, n, M => 2 * cnt M (s n)
  | t + 1, n, M => 2 * cnt M (s n) * Gp k L s t (L n) (nb M (L n) k)

theorem a0 (c P B Q : Nat) : c * P * B * Q = c * (Q * P) * B := by lib_nat
theorem a1 (c P G Q B : Nat) : c * P * (G * Q * B) = c * G * (Q * P) * B := by lib_nat

theorem wb_eq (k : Nat) (L D s : Nat -> Nat) (hLD : forall n, L n + D n = n) :
    forall (t n M : Nat), wb k L D s t n M * 2 ^ (Li L t n) =
      Gp k L s t n M * 2 ^ n * (Bk k (Li L t n) + Bk k (Li L t n))
  | 0, n, M => by
    have e := pow2_add' (L n) (D n)
    rw [hLD n] at e
    show 2 * cnt M (s n) * 2 ^ (D n) * (Bk k (L n) + Bk k (L n)) * 2 ^ (L n) =
      2 * cnt M (s n) * 2 ^ n * (Bk k (L n) + Bk k (L n))
    rw [e]
    exact a0 _ _ _ _
  | t + 1, n, M => by
    have e := pow2_add' (L n) (D n)
    rw [hLD n] at e
    show 2 * cnt M (s n) * 2 ^ (D n) * wb k L D s t (L n) (nb M (L n) k) * 2 ^ (Li L t (L n)) =
      2 * cnt M (s n) * Gp k L s t (L n) (nb M (L n) k) * 2 ^ n *
        (Bk k (Li L t (L n)) + Bk k (Li L t (L n)))
    rw [Found.Owf10.mul_assoc' (2 * cnt M (s n) * 2 ^ (D n)), wb_eq k L D s hLD t (L n) (nb M (L n) k), e]
    exact a1 _ _ _ _ _

end Found.Pnp528

#print axioms Found.Pnp528.pow2_add'
#print axioms Found.Pnp528.a0
#print axioms Found.Pnp528.a1
#print axioms Found.Pnp528.wb_eq
