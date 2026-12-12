/-
  T330 piece 527. found/Pnp527 -- the total work of the counting algorithm with the branching base
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3 and Theorem 1.1:
  every level has at most 2 cnt(M, s) 2^d regions per call with the least loaded star set, and the
  last level counts each region with at most 2 Bk k l leaves of the branching search).

  workT is the number of branching search leaves that Pnp524.cntT visits. With the least loaded
  star sets (Pnp525.selG at depth t + 2 and at depth 1), on a call at depth t + 1 with n variables,
  the invariant Pnp504.Inv1 and leaf bound M,
      workT <= wb t n M,
      wb 0 n M = (2 cnt(M, s n) 2^(D n)) (2 Bk k (L n)),
      wb (t+1) n M = (2 cnt(M, s n) 2^(D n)) wb t (L n) (nb M (L n) k)               (work_le),
  by Pnp525.selG_grp, Pnp526.cost0_le and Pnp503.nx_step.
    * selS, sel0, workT, wb, work_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp526

namespace Found.Pnp527

open Found.Pnp333 (Bk)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp442 (cnt)
open Found.Pnp461 (pre)
open Found.Pnp469 (Ok)
open Found.Pnp472 (grp)
open Found.Pnp478 (sumL)
open Found.Pnp491 (NX)
open Found.Pnp501 (nb)
open Found.Pnp503 (choice_stars nx_step ok_inS)
open Found.Pnp504 (Inv1)
open Found.Pnp510 (sum_le_len)
open Found.Pnp525 (selG selG_mem selG_grp)
open Found.Pnp526 (cost0 cost0_le)

/-- The least loaded star sets of the levels and of the last level. -/
def selS (k : Nat) (L D : Nat -> Nat) (t : Nat) (b : Bool) (n : Nat) (f : LC) : List Bool := selG k L D (t + 2) b n f
def sel0 (k : Nat) (L D : Nat -> Nat) (b : Bool) (n : Nat) (f : LC) : List Bool := selG k L D 1 b n f

/-- The branching search leaves visited by cntT. -/
def workT (k : Nat) (D : Nat -> Nat) (S : Nat -> Bool -> Nat -> LC -> List Bool)
    (S0 : Bool -> Nat -> LC -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, b, f, n => cost0 k (D n) (S0 b n f) b f
  | t + 1, b, f, n => sumL (fun x => workT k D S S0 t b (NX k t b f x) (stars x.1.1))
      (grp k (lvD (pre (t + 2) b f)) (D n) (S t b n f))

/-- The bound on the work. -/
def wb (k : Nat) (L D s : Nat -> Nat) : Nat -> Nat -> Nat -> Nat
  | 0, n, M => (2 * cnt M (s n) * 2 ^ (D n)) * (Bk k (L n) + Bk k (L n))
  | t + 1, n, M => (2 * cnt M (s n) * 2 ^ (D n)) * wb k L D s t (L n) (nb M (L n) k)

theorem work_le (k : Nat) (hk : 1 <= k) (L D s : Nat -> Nat) (hLD : forall n, L n + D n = n)
    (hlt : forall n, L n < (k + 1) * (s n + 1)) (hA : forall n, 1 <= 16 * k * L n)
    (h2 : forall n, 2 * (16 * k * L n) <= D n) :
    forall (t : Nat) (b : Bool) (f : LC) (n M : Nat), Inv1 k t b f n M ->
      workT k D (selS k L D) (sel0 k L D) t b f n <= wb k L D s t n M
  | 0, b, f, n, M, h => by
    have hO' : AllT (Ok (L n + D n) k) f := by rw [hLD n]; exact h.2.1
    have hg := selG_grp k L D 1 b n f M (s n) (hLD n) h.2.1 h.2.2 (hlt n) (hA n) (h2 n)
    exact Nat.le_trans
      (cost0_le k hk b f (L n) (D n) h.1 (ok_inS _ _ f hO') _ (selG_mem k L D 1 b n f))
      (Found.Pnp500.mul_mono _ _ hg _)
  | t + 1, b, f, n, M, h => by
    have hO' : AllT (Ok (L n + D n) k) f := by rw [hLD n]; exact h.2.1
    have hu := selG_mem k L D (t + 2) b n f
    have hg := selG_grp k L D (t + 2) b n f M (s n) (hLD n) h.2.1 h.2.2 (hlt n) (hA n) (h2 n)
    show sumL (fun x => workT k D (selS k L D) (sel0 k L D) t b (NX k t b f x) (stars x.1.1))
        (grp k (lvD (pre (t + 2) b f)) (D n) (selG k L D (t + 2) b n f)) <=
      (2 * cnt M (s n) * 2 ^ (D n)) * wb k L D s t (L n) (nb M (L n) k)
    refine Nat.le_trans (sum_le_len _ (wb k L D s t (L n) (nb M (L n) k)) _ (fun x hx => ?_))
      (Found.Pnp500.mul_mono _ _ hg _)
    have hs := nx_step k t hk b f (L n) (D n) M h.1 hO' h.2.2 _ hu x hx
    rw [choice_stars k _ (L n) (D n) _ hu x hx]
    exact work_le k hk L D s hLD hlt hA h2 t b (NX k t b f x) (L n) (nb M (L n) k) hs

end Found.Pnp527

#print axioms Found.Pnp527.work_le
