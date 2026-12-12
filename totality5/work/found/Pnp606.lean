/-
  T330 piece 606. found/Pnp606 -- the savings of the IMP-style counting algorithm grow
  exponentially in n (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3).

  With 1 + d = 2^(k+2) the branching bound satisfies Bk k (r + q' (k+2)) <= d^q' 2^r
  (Pnp334.B_iter, B_base). With the closed form Pnp605.wq_eq, if Li L t n = r + q' (k+2) then
      WQ k c (t+1) n * (d+1)^q' <= 2^(t+2) * 2^n * d^q'                       (wq_exp),
  so under the conditions of Pnp605.imp_count the work of the counting algorithm satisfies
      workQS * (d+1)^q' <= 2^(t+2) * 2^n * d^q'                               (imp_exp),
  with q' = floor(Li L t n / (k+2)) >= m whenever c^(t+1) (k+2) m <= n: the work is below 2^n by
  the factor (1 + 1/d)^m / 2^(t+2), exponential in n / (c^(t+1) (k+2)).
    * e5, e6, wq_exp, imp_exp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp605
import lib.Semi

namespace Found.Pnp606

open Found.Pnp9 (pow2)
open Found.Pnp333 (Bk)
open Found.Pnp334 (pow2_pos B_iter B_base)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp469 (Ok)
open Found.Pnp528 (pow2_add' Li)
open Found.Pnp529 (pow2_eq' pow_mul2)
open Found.Pnp535 (dv dm_spec dv_ge)
open Found.Pnp536 (Dc ld_sum)
open Found.Pnp537 (li_ge)
open Found.Pnp538 (a9)
open Found.Pnp603 (workQS work_leQ)
open Found.Pnp604 (WQ WQ_mono WQ_step hdQ)
open Found.Pnp605 (wq_eq)

theorem e5 (T N Dq R : Nat) : T * N * (2 * (Dq * R)) = T * 2 * N * Dq * R := by lib_nat

theorem e6 (W A B : Nat) : W * A * B = W * (B * A) := by lib_nat

/-- The closed form with the branching bound: the savings factor (1 + 1/d)^q'. -/
theorem wq_exp (k c : Nat) (hc : 1 <= c) (t n q' r d : Nat) (hd : 1 + d = pow2 (k + 2))
    (hl : Li (dv c) t n = r + q' * (k + 2)) :
    WQ k c (t + 1) n * (d + 1) ^ q' <= 2 ^ (t + 1) * 2 * 2 ^ n * d ^ q' := by
  have he := wq_eq k c hc t n
  have hli : 2 ^ (Li (dv c) t n) = 2 ^ r * (d + 1) ^ q' := by
    rw [hl, Nat.add_comm d 1, hd, pow2_eq', pow_mul2, pow2_add']
  have hB : Bk k (Li (dv c) t n) <= d ^ q' * 2 ^ r := by
    rw [hl]
    refine Nat.le_trans (B_iter k r d hd q') (Nat.mul_le_mul_left _ ?_)
    rw [← pow2_eq']
    exact B_base k r
  have hpos : 1 <= 2 ^ r := by rw [<- pow2_eq']; exact pow2_pos _
  refine Found.Pnp101.cancel_r hpos ?_
  have h1 : WQ k c (t + 1) n * (d + 1) ^ q' * 2 ^ r = WQ k c (t + 1) n * 2 ^ (Li (dv c) t n) := by
    rw [hli]
    exact e6 _ _ _
  rw [h1]
  show Found.Pnp533.wbP k (dv c) (Dc c) t n * 2 ^ (Li (dv c) t n) <= _
  rw [he]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add hB hB)) (Nat.le_of_eq ?_)
  have e4 : d ^ q' * 2 ^ r + d ^ q' * 2 ^ r = 2 * (d ^ q' * 2 ^ r) := (Nat.two_mul _).symm
  rw [e4]
  exact e5 _ _ _ _

/-- The work of the IMP-style counting algorithm is below 2^n by an exponential factor. -/
theorem imp_exp (k : Nat) (t : Nat) (b : Bool) (f : LC) (n M q m d : Nat) (hl : Lay (t + 1) b f)
    (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M) (hq1 : 1 <= q) (hq : M + 1 <= q ^ (k + 1))
    (hd : 1 + d = pow2 (k + 2)) (hn : (64 * q * (k + 1) + 1) ^ (t + 1) * ((k + 2) * m) <= n) :
    Exists fun q' => m <= q' /\
      workQS k n (dv (64 * q * (k + 1) + 1)) (Dc (64 * q * (k + 1) + 1)) (t + 1) b f n * (d + 1) ^ q' <=
        2 ^ (t + 1) * 2 * 2 ^ n * d ^ q' := by
  have hc1 : 1 <= 64 * q * (k + 1) + 1 := Nat.le_add_left 1 _
  have hk2 : 1 <= k + 2 := Nat.le_add_left 1 (k + 1)
  have hw := work_leQ k n n M q _ _ (WQ k (64 * q * (k + 1) + 1)) (ld_sum _ hc1) (Nat.le_refl n) hq1 hq
    (hdQ q k _ (Nat.le_refl _)) (fun m => Nat.le_refl _) (WQ_mono k _ hc1) (WQ_step k _)
    (t + 1) b f n (Nat.le_refl n) hl hO hM
  have hli := li_ge (64 * q * (k + 1) + 1) hc1 t n _ hn
  have hs := dm_spec (k + 2) hk2 (Li (dv (64 * q * (k + 1) + 1)) t n)
  refine ⟨dv (k + 2) (Li (dv (64 * q * (k + 1) + 1)) t n), dv_ge (k + 2) hk2 _ _ hli, ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ hw)
    (wq_exp k _ hc1 t n _ _ d hd (hs.1.trans (a9 (k + 2) _ _)))

end Found.Pnp606

#print axioms Found.Pnp606.e5
#print axioms Found.Pnp606.e6
#print axioms Found.Pnp606.wq_exp
#print axioms Found.Pnp606.imp_exp
