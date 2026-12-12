/-
  T330 piece 543. found/Pnp543 -- #SAT for layered circuits of any constant depth faster than
  exhaustive search by any constant factor (route W, algorithmic side: Impagliazzo, Matthews and
  Paturi 2012, Section 3, in the form: for every depth and every constant C, from some n on).

  Let f be layered of depth t + 1 (Pnp384.Lay; leaves width-k CNFs or DNFs) with consistent leaf
  terms of width at most k on the variables below n and at most M leaf DNFs. Take c = 32 (M+1) k + 1,
  L n = floor(n / c) and D n = n - L n (Pnp536). For every C >= 1, with 1 + d = 2^(k+2), once
      c^(t+1) (k+2) (2 C 2^(t+1) d) <= n
  the algorithm Pnp541.cntR returns the number of satisfying assignments of f and visits at most
  2^n / C leaves of the branching search (depth_count). The leaf bound does not grow along the
  calls (Pnp542), so the conditions hold at all calls (gdR_of).
    * wbR_eq, savingsR, gdR_of, and_true', depth_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp542

namespace Found.Pnp543

open Found.RootComp (CNF evalCNF)
open Found.Pnp9 (pow2)
open Found.Pnp333 (Bk)
open Found.Pnp334 (pow2_pos)
open Found.Pnp383 (LC evC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp439 (BL)
open Found.Pnp469 (Ok)
open Found.Pnp478 (cntB)
open Found.Pnp481 (toF)
open Found.Pnp503 (ok_inS)
open Found.Pnp525 (selG_mem)
open Found.Pnp527 (selS sel0)
open Found.Pnp528 (pow2_add' Li)
open Found.Pnp529 (pow2_eq' bk_beats s0)
open Found.Pnp533 (Cnd wbP)
open Found.Pnp534 (b0 b1)
open Found.Pnp535 (dv dm_spec dv_ge)
open Found.Pnp536 (Dc ld_sum cnd_of pow_step c_le_pow one_le_pow')
open Found.Pnp537 (li_ge)
open Found.Pnp538 (a9)
open Found.Pnp541 (cntR cntR_count)
open Found.Pnp542 (InvR GdR workR work_leR)

theorem wbR_eq (k : Nat) (L D : Nat -> Nat) : forall (t n M : Nat), GdR k L D t n M ->
    wbP k L D t n * 2 ^ (Li L t n) = 2 ^ (t + 1) * 2 ^ n * (Bk k (Li L t n) + Bk k (Li L t n))
  | 0, n, M, hg => by
    have hc : Cnd k L D n M := hg
    have e := pow2_add' (L n) (D n)
    rw [hc.1] at e
    show 2 * 2 ^ (D n) * (Bk k (L n) + Bk k (L n)) * 2 ^ (L n) = 2 * 2 ^ n * (Bk k (L n) + Bk k (L n))
    rw [e]
    exact b0 _ _ _
  | t + 1, n, M, hg => by
    have hc : Cnd k L D n M /\ GdR k L D t (L n) M := hg
    have e := pow2_add' (L n) (D n)
    rw [hc.1.1] at e
    show 2 * 2 ^ (D n) * wbP k L D t (L n) * 2 ^ (Li L t (L n)) =
      2 ^ (t + 1) * 2 * 2 ^ n * (Bk k (Li L t (L n)) + Bk k (Li L t (L n)))
    rw [Found.Owf10.mul_assoc' (2 * 2 ^ (D n)), wbR_eq k L D t (L n) M hc.2, e]
    exact b1 _ _ _ _

theorem savingsR (k : Nat) (hk : 1 <= k) (L D : Nat -> Nat) (t : Nat) (b : Bool) (f : LC) (R : CNF)
    (n M : Nat) (hI : InvR k t b f R n M) (hg : GdR k L D t n M) (C q r d : Nat) (hd : 1 + d = pow2 (k + 2))
    (hl : Li L t n = r + q * (k + 2)) (hq : 2 * C * 2 ^ (t + 1) * d <= q) :
    C * workR k D (selS k L D) (sel0 k L D) t b f R n <= 2 ^ n := by
  have hw := work_leR k hk L D t b f R n M hI hg
  have he := wbR_eq k L D t n M hg
  have hb := bk_beats k q r d (2 * C * 2 ^ (t + 1)) hd hq
  rw [<- hl] at hb
  have h1 : C * workR k D (selS k L D) (sel0 k L D) t b f R n * 2 ^ (Li L t n) <=
      2 ^ n * 2 ^ (Li L t n) := by
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl C) hw) (Nat.le_refl _)) ?_
    rw [Found.Owf10.mul_assoc', he, s0]
    exact Nat.mul_le_mul (Nat.le_refl _) hb
  have hpos : 1 <= 2 ^ (Li L t n) := by rw [<- pow2_eq']; exact pow2_pos _
  exact Found.Pnp101.cancel_r hpos h1

/-- The conditions hold at all calls. -/
theorem gdR_of (c k M : Nat) (hk : 1 <= k) (hc : 32 * (M + 1) * k + 1 <= c) :
    forall (t n : Nat), c ^ (t + 1) <= n -> GdR k (dv c) (Dc c) t n M
  | 0, n, hn => cnd_of c k M M n hk hc (Nat.le_refl M)
      (Nat.le_trans (c_le_pow c (Nat.le_trans (Nat.le_add_left 1 _) hc) 0) hn)
  | t + 1, n, hn => by
    have hc1 : 1 <= c := Nat.le_trans (Nat.le_add_left 1 _) hc
    exact ⟨cnd_of c k M M n hk hc (Nat.le_refl M) (Nat.le_trans (c_le_pow c hc1 (t + 1)) hn),
      gdR_of c k M hk hc t (dv c n) (pow_step c (t + 1) n hc1 hn)⟩

theorem and_true' : forall x : Bool, (x && true) = x
  | true => rfl
  | false => rfl

/-- Any constant depth: exact, and faster than 2^n by the factor C. -/
theorem depth_count (k : Nat) (hk : 1 <= k) (t : Nat) (b : Bool) (f : LC) (n M : Nat) (hl : Lay (t + 1) b f)
    (hO : AllT (Ok n k) f) (hM : (lvD f).length <= M) (C d : Nat) (hC : 1 <= C) (hd : 1 + d = pow2 (k + 2))
    (hn : (32 * (M + 1) * k + 1) ^ (t + 1) * ((k + 2) * (2 * C * 2 ^ (t + 1) * d)) <= n) :
    cntR k (Dc (32 * (M + 1) * k + 1)) (selS k (dv (32 * (M + 1) * k + 1)) (Dc (32 * (M + 1) * k + 1)))
        (sel0 k (dv (32 * (M + 1) * k + 1)) (Dc (32 * (M + 1) * k + 1))) t b f [] n =
      cntB (fun a => evC a f) ((BL n).map toF) /\
    C * workR k (Dc (32 * (M + 1) * k + 1)) (selS k (dv (32 * (M + 1) * k + 1)) (Dc (32 * (M + 1) * k + 1)))
        (sel0 k (dv (32 * (M + 1) * k + 1)) (Dc (32 * (M + 1) * k + 1))) t b f [] n <= 2 ^ n := by
  have hc1 : 1 <= 32 * (M + 1) * k + 1 := Nat.le_add_left 1 _
  have hk2 : 1 <= k + 2 := Nat.le_add_left 1 (k + 1)
  have hR : forall c, c ∈ ([] : CNF) -> Found.Pnp328.VB n c := fun _ h => nomatch h
  refine ⟨(cntR_count k _ _ _ _ (ld_sum _ hc1)
      (fun t' b' n' f' => selG_mem k _ _ (t' + 2) b' n' f') (fun b' n' f' => selG_mem k _ _ 1 b' n' f')
      t b f [] n hl (ok_inS _ _ f hO) hR).trans
      (Found.Pnp480.cnt_congr _ _ _ (fun a _ => and_true' (evC a f))), ?_⟩
  have hd1 : 1 <= d := by
    have t2 : 1 + 1 <= 1 + d := by
      rw [hd]
      exact Nat.add_le_add (pow2_pos (k + 1)) (pow2_pos (k + 1))
    exact Found.Owf3.add_cancel_le 1 1 d t2
  have hm1 : 1 <= (k + 2) * (2 * C * 2 ^ (t + 1) * d) :=
    Nat.mul_le_mul hk2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ 1) hC)
      (one_le_pow' 2 (Nat.le_succ 1) (t + 1))) hd1)
  have hcn : (32 * (M + 1) * k + 1) ^ (t + 1) <= n :=
    Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hm1)) hn
  have hg := gdR_of (32 * (M + 1) * k + 1) k M hk (Nat.le_refl _) t n hcn
  have hli := li_ge (32 * (M + 1) * k + 1) hc1 t n _ hn
  have hs := dm_spec (k + 2) hk2 (Li (dv (32 * (M + 1) * k + 1)) t n)
  have hq : 2 * C * 2 ^ (t + 1) * d <= dv (k + 2) (Li (dv (32 * (M + 1) * k + 1)) t n) :=
    dv_ge (k + 2) hk2 _ _ hli
  exact savingsR k hk _ _ t b f [] n M ⟨hl, hO, hM, hR, fun _ h => nomatch h⟩ hg C _ _ d hd
    (hs.1.trans (a9 (k + 2) _ _)) hq

end Found.Pnp543

#print axioms Found.Pnp543.wbR_eq
#print axioms Found.Pnp543.savingsR
#print axioms Found.Pnp543.gdR_of
#print axioms Found.Pnp543.and_true'
#print axioms Found.Pnp543.depth_count
