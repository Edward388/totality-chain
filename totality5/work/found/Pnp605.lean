/-
  T330 piece 605. found/Pnp605 -- #SAT for layered circuits of any constant depth on the
  IMP-style trees, exact and faster than exhaustive search by any constant factor (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3, with the star sets of
  Pnp596 and the leaf bound of Pnp594 that does not depend on the restriction).

  With L = floor(n / c), D = n - L (Pnp535, Pnp536) the work bound has the closed form
      WQ k c (t+1) n * 2^(Li L t n) = 2^(t+1) * 2^n * 2 Bk k (Li L t n)          (wq_eq),
  and if Li L t n = r + q' (k+2) with 2 C 2^(t+1) d <= q' then C * WQ k c (t+1) n <= 2^n
  (wq_beats, Pnp529.bk_beats). For f layered of depth t + 1 with leaf terms Ok n k, at most M leaf
  DNFs, M + 1 <= q^(k+1), c = 64 q (k+1) + 1 and c^(t+1) (k+2) (2 C 2^(t+1) d) <= n, the algorithm
  Pnp600.cntQS returns the number of satisfying assignments and C times its work (Pnp603.workQS)
  is at most 2^n (imp_count).
    * wq_eq, wq_beats, imp_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp604
import found.Pnp543

namespace Found.Pnp605

open Found.Pnp9 (pow2)
open Found.Pnp333 (Bk)
open Found.Pnp334 (pow2_pos)
open Found.Pnp335 (cmp)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp439 (BL)
open Found.Pnp469 (Ok)
open Found.Pnp478 (cntB)
open Found.Pnp481 (toF)
open Found.Pnp503 (ok_inS)
open Found.Pnp506 (resp_evC)
open Found.Pnp528 (pow2_add' Li)
open Found.Pnp529 (pow2_eq' bk_beats s0)
open Found.Pnp533 (wbP)
open Found.Pnp534 (b0 b1)
open Found.Pnp535 (dv dm_spec dv_ge)
open Found.Pnp536 (Dc ld_sum one_le_pow')
open Found.Pnp537 (li_ge)
open Found.Pnp538 (a9)
open Found.Pnp599 (cmp_empty)
open Found.Pnp600 (cntQS cntQS_count)
open Found.Pnp603 (workQS work_leQ)
open Found.Pnp604 (WQ WQ_mono WQ_step hdQ)

theorem wq_eq (k c : Nat) (hc : 1 <= c) : forall (t n : Nat),
    wbP k (dv c) (Dc c) t n * 2 ^ (Li (dv c) t n) =
      2 ^ (t + 1) * 2 ^ n * (Bk k (Li (dv c) t n) + Bk k (Li (dv c) t n))
  | 0, n => by
    have e := pow2_add' (dv c n) (Dc c n)
    rw [ld_sum c hc n] at e
    show 2 * 2 ^ (Dc c n) * (Bk k (dv c n) + Bk k (dv c n)) * 2 ^ (dv c n) =
      2 * 2 ^ n * (Bk k (dv c n) + Bk k (dv c n))
    rw [e]
    exact b0 _ _ _
  | t + 1, n => by
    have e := pow2_add' (dv c n) (Dc c n)
    rw [ld_sum c hc n] at e
    show 2 * 2 ^ (Dc c n) * wbP k (dv c) (Dc c) t (dv c n) * 2 ^ (Li (dv c) t (dv c n)) =
      2 ^ (t + 1) * 2 * 2 ^ n * (Bk k (Li (dv c) t (dv c n)) + Bk k (Li (dv c) t (dv c n)))
    rw [Found.Owf10.mul_assoc' (2 * 2 ^ (Dc c n)), wq_eq k c hc t (dv c n), e]
    exact b1 _ _ _ _

theorem wq_beats (k c : Nat) (hc : 1 <= c) (t n C q' r d : Nat) (hd : 1 + d = pow2 (k + 2))
    (hl : Li (dv c) t n = r + q' * (k + 2)) (hq : 2 * C * 2 ^ (t + 1) * d <= q') :
    C * WQ k c (t + 1) n <= 2 ^ n := by
  have he := wq_eq k c hc t n
  have hb := bk_beats k q' r d (2 * C * 2 ^ (t + 1)) hd hq
  rw [<- hl] at hb
  have h1 : C * WQ k c (t + 1) n * 2 ^ (Li (dv c) t n) <= 2 ^ n * 2 ^ (Li (dv c) t n) := by
    show C * wbP k (dv c) (Dc c) t n * 2 ^ (Li (dv c) t n) <= 2 ^ n * 2 ^ (Li (dv c) t n)
    rw [Found.Owf10.mul_assoc', he, s0]
    exact Nat.mul_le_mul (Nat.le_refl _) hb
  have hpos : 1 <= 2 ^ (Li (dv c) t n) := by rw [<- pow2_eq']; exact pow2_pos _
  exact Found.Pnp101.cancel_r hpos h1

/-- Any constant depth on the IMP-style trees: exact, and faster than 2^n by the factor C. -/
theorem imp_count (k : Nat) (t : Nat) (b : Bool) (f : LC) (n M q : Nat) (hl : Lay (t + 1) b f)
    (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M) (hq1 : 1 <= q) (hq : M + 1 <= q ^ (k + 1))
    (C d : Nat) (hd : 1 + d = pow2 (k + 2))
    (hn : (64 * q * (k + 1) + 1) ^ (t + 1) * ((k + 2) * (2 * C * 2 ^ (t + 1) * d)) <= n) :
    cntQS k n (dv (64 * q * (k + 1) + 1)) (Dc (64 * q * (k + 1) + 1)) (t + 1) b f n =
      cntB (fun a => evC a f) ((BL n).map toF) /\
    C * workQS k n (dv (64 * q * (k + 1) + 1)) (Dc (64 * q * (k + 1) + 1)) (t + 1) b f n <= 2 ^ n := by
  have hc1 : 1 <= 64 * q * (k + 1) + 1 := Nat.le_add_left 1 _
  have hk2 : 1 <= k + 2 := Nat.le_add_left 1 (k + 1)
  refine ⟨?_, ?_⟩
  · refine (cntQS_count k n n _ _ (ld_sum _ hc1) (Nat.le_refl n) (t + 1) b f n (Nat.le_refl n) hl
      (ok_inS _ _ f hO)).trans ?_
    exact (cmp_empty (fun a => evC a f) (resp_evC f) n).trans
      (Found.Pnp480.cnt_map (fun a => evC a f) toF (BL n)).symm
  · have hw := work_leQ k n n M q _ _ (WQ k (64 * q * (k + 1) + 1)) (ld_sum _ hc1) (Nat.le_refl n) hq1 hq
      (hdQ q k _ (Nat.le_refl _)) (fun m => Nat.le_refl _) (WQ_mono k _ hc1) (WQ_step k _)
      (t + 1) b f n (Nat.le_refl n) hl hO hM
    have hd1 : 1 <= d := by
      have t2 : 1 + 1 <= 1 + d := by
        rw [hd]
        exact Nat.add_le_add (pow2_pos (k + 1)) (pow2_pos (k + 1))
      exact Found.Owf3.add_cancel_le 1 1 d t2
    have hli := li_ge (64 * q * (k + 1) + 1) hc1 t n _ hn
    have hs := dm_spec (k + 2) hk2 (Li (dv (64 * q * (k + 1) + 1)) t n)
    have hq' : 2 * C * 2 ^ (t + 1) * d <= dv (k + 2) (Li (dv (64 * q * (k + 1) + 1)) t n) :=
      dv_ge (k + 2) hk2 _ _ hli
    exact Nat.le_trans (Nat.mul_le_mul_left C hw)
      (wq_beats k _ hc1 t n C _ _ d hd (hs.1.trans (a9 (k + 2) _ _)) hq')

end Found.Pnp605

#print axioms Found.Pnp605.wq_eq
#print axioms Found.Pnp605.wq_beats
#print axioms Found.Pnp605.imp_count
