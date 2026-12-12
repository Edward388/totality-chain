/-
  T330 piece 529. found/Pnp529 -- the counting algorithm beats exhaustive search by any constant
  factor (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Theorem 1.1 in counting
  form: #SAT of layered circuits with fewer than C^-1 2^n leaves of the branching search).

  The branching search on l = r + q (k+2) variables with clauses of width at most k + 1 has at most
  d^q 2^r leaves (1 + d = 2^(k+2), Pnp334.B_iter, B_base), and C' d^q <= (d+1)^q once q >= C' d
  (Pnp334.beats_d), so C' Bk k l <= 2^l (bk_beats). With the closed form Pnp528.wb_eq and
  Pnp527.work_le: if the last level has l = Li t n = r + q (k+2) stars with
  q >= 2 C G d, G = Gp t n M the product of the region factors of the levels, then
      C * workT <= 2^n                                                             (savings).
    * pow2_eq', pow_mul2, bk_beats, s0, savings.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp528
import lib.Semi

namespace Found.Pnp529

open Found.Pnp9 (pow2)
open Found.Pnp333 (Bk)
open Found.Pnp334 (B_iter B_base beats_d pow2_pos)
open Found.Pnp383 (LC)
open Found.Pnp504 (Inv1)
open Found.Pnp527 (selS sel0 workT wb work_le)
open Found.Pnp528 (pow2_add' Li Gp wb_eq)

theorem pow2_eq' : forall n : Nat, pow2 n = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show pow2 n + pow2 n = 2 ^ n * 2
    rw [pow2_eq' n, Nat.mul_two]

theorem pow_mul2 (a : Nat) : forall q : Nat, (2 ^ a) ^ q = 2 ^ (q * a)
  | 0 => by rw [Nat.zero_mul]; rfl
  | q + 1 => by
    show (2 ^ a) ^ q * 2 ^ a = 2 ^ ((q + 1) * a)
    rw [pow_mul2 a q, Found.Owf3.add_mul' q 1 a, Nat.one_mul, pow2_add']

/-- C' times the leaf bound is at most 2^l. -/
theorem bk_beats (k q r d C : Nat) (hd : 1 + d = pow2 (k + 2)) (hq : C * d <= q) :
    C * Bk k (r + q * (k + 2)) <= 2 ^ (r + q * (k + 2)) := by
  have hd1 : 1 <= d := by
    have t2 : 1 + 1 <= 1 + d := by
      rw [hd]
      exact Nat.add_le_add (pow2_pos (k + 1)) (pow2_pos (k + 1))
    exact Found.Owf3.add_cancel_le 1 1 d t2
  have a := Nat.mul_le_mul (Nat.le_refl C)
    (Nat.le_trans (B_iter k r d hd q) (Nat.mul_le_mul (Nat.le_refl (d ^ q)) (B_base k r)))
  rw [<- Found.Owf10.mul_assoc'] at a
  have b := beats_d C d q hd1 hq
  rw [Nat.add_comm d 1, hd] at b
  refine Nat.le_trans a (Nat.le_trans (Nat.mul_le_mul b (Nat.le_refl _)) (Nat.le_of_eq ?_))
  rw [pow2_eq', pow2_eq', pow_mul2, pow2_add' r, Nat.mul_comm (2 ^ (q * (k + 2))) (2 ^ r)]

theorem s0 (C G N B : Nat) : C * (G * N * (B + B)) = N * ((2 * C * G) * B) := by lib_nat

/-- The counting algorithm visits fewer than 2^n / C leaves. -/
theorem savings (k : Nat) (hk : 1 <= k) (L D s : Nat -> Nat) (hLD : forall n, L n + D n = n)
    (hlt : forall n, L n < (k + 1) * (s n + 1)) (hA : forall n, 1 <= 16 * k * L n)
    (h2 : forall n, 2 * (16 * k * L n) <= D n) (t : Nat) (b : Bool) (f : LC) (n M : Nat)
    (hI : Inv1 k t b f n M) (C q r d : Nat) (hd : 1 + d = pow2 (k + 2))
    (hl : Li L t n = r + q * (k + 2)) (hq : 2 * C * Gp k L s t n M * d <= q) :
    C * workT k D (selS k L D) (sel0 k L D) t b f n <= 2 ^ n := by
  have hw := work_le k hk L D s hLD hlt hA h2 t b f n M hI
  have he := wb_eq k L D s hLD t n M
  have hb := bk_beats k q r d (2 * C * Gp k L s t n M) hd hq
  rw [<- hl] at hb
  have h1 : C * workT k D (selS k L D) (sel0 k L D) t b f n * 2 ^ (Li L t n) <=
      2 ^ n * 2 ^ (Li L t n) := by
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl C) hw) (Nat.le_refl _)) ?_
    rw [Found.Owf10.mul_assoc', he, s0]
    exact Nat.mul_le_mul (Nat.le_refl _) hb
  have hpos : 1 <= 2 ^ (Li L t n) := by rw [<- pow2_eq']; exact pow2_pos _
  exact Found.Pnp101.cancel_r hpos h1

end Found.Pnp529

#print axioms Found.Pnp529.pow2_eq'
#print axioms Found.Pnp529.pow_mul2
#print axioms Found.Pnp529.bk_beats
#print axioms Found.Pnp529.s0
#print axioms Found.Pnp529.savings
