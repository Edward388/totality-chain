/-
  T330 piece 534. found/Pnp534 -- the counting algorithm beats exhaustive search by any constant
  factor, with the parameter conditions only along the calls (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Theorem 1.1 in counting form).

  Along the calls the fixed bits add up to n minus the l = Li t n stars of the last level, so
      wbP t n * 2^l = 2^(t+1) * 2^n * 2 Bk k l                                       (wbP_eq).
  With Pnp529.bk_beats: if l = r + q (k+2) and q >= 2 C 2^(t+1) d (1 + d = 2^(k+2)), then
      C * workT <= 2^n                                                              (savingsP).
    * b0, b1, wbP_eq, savingsP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp533

namespace Found.Pnp534

open Found.Pnp9 (pow2)
open Found.Pnp333 (Bk)
open Found.Pnp334 (pow2_pos)
open Found.Pnp383 (LC)
open Found.Pnp501 (nb)
open Found.Pnp504 (Inv1)
open Found.Pnp527 (selS sel0 workT)
open Found.Pnp528 (pow2_add' Li)
open Found.Pnp529 (pow2_eq' bk_beats s0)
open Found.Pnp533 (Gd gd_cnd wbP work_leP)

theorem b0 (P B Q : Nat) : 2 * P * B * Q = 2 * (Q * P) * B := by lib_nat
theorem b1 (P G Q B : Nat) : 2 * P * (G * Q * B) = G * 2 * (Q * P) * B := by lib_nat

theorem wbP_eq (k : Nat) (L D : Nat -> Nat) : forall (t n M : Nat), Gd k L D t n M ->
    wbP k L D t n * 2 ^ (Li L t n) = 2 ^ (t + 1) * 2 ^ n * (Bk k (Li L t n) + Bk k (Li L t n))
  | 0, n, M, hg => by
    have e := pow2_add' (L n) (D n)
    rw [(gd_cnd k L D 0 n M hg).1] at e
    show 2 * 2 ^ (D n) * (Bk k (L n) + Bk k (L n)) * 2 ^ (L n) = 2 * 2 ^ n * (Bk k (L n) + Bk k (L n))
    rw [e]
    exact b0 _ _ _
  | t + 1, n, M, hg => by
    have e := pow2_add' (L n) (D n)
    rw [hg.1.1] at e
    show 2 * 2 ^ (D n) * wbP k L D t (L n) * 2 ^ (Li L t (L n)) =
      2 ^ (t + 1) * 2 * 2 ^ n * (Bk k (Li L t (L n)) + Bk k (Li L t (L n)))
    rw [Found.Owf10.mul_assoc' (2 * 2 ^ (D n)), wbP_eq k L D t (L n) (nb M (L n) k) hg.2, e]
    exact b1 _ _ _ _

/-- With the conditions along the calls, the algorithm visits at most 2^n / C leaves. -/
theorem savingsP (k : Nat) (hk : 1 <= k) (L D : Nat -> Nat) (t : Nat) (b : Bool) (f : LC) (n M : Nat)
    (hI : Inv1 k t b f n M) (hg : Gd k L D t n M) (C q r d : Nat) (hd : 1 + d = pow2 (k + 2))
    (hl : Li L t n = r + q * (k + 2)) (hq : 2 * C * 2 ^ (t + 1) * d <= q) :
    C * workT k D (selS k L D) (sel0 k L D) t b f n <= 2 ^ n := by
  have hw := work_leP k hk L D t b f n M hI hg
  have he := wbP_eq k L D t n M hg
  have hb := bk_beats k q r d (2 * C * 2 ^ (t + 1)) hd hq
  rw [<- hl] at hb
  have h1 : C * workT k D (selS k L D) (sel0 k L D) t b f n * 2 ^ (Li L t n) <=
      2 ^ n * 2 ^ (Li L t n) := by
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl C) hw) (Nat.le_refl _)) ?_
    rw [Found.Owf10.mul_assoc', he, s0]
    exact Nat.mul_le_mul (Nat.le_refl _) hb
  have hpos : 1 <= 2 ^ (Li L t n) := by rw [<- pow2_eq']; exact pow2_pos _
  exact Found.Pnp101.cancel_r hpos h1

end Found.Pnp534

#print axioms Found.Pnp534.b0
#print axioms Found.Pnp534.b1
#print axioms Found.Pnp534.wbP_eq
#print axioms Found.Pnp534.savingsP
