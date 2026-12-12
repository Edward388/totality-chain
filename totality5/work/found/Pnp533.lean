/-
  T330 piece 533. found/Pnp533 -- the work of the counting algorithm with hypotheses only along the
  calls, and without the subsequence factor (route W, algorithmic side: Impagliazzo, Matthews and
  Paturi 2012, Section 3).

  Gd t n M states the parameter conditions at the call on n variables with leaf bound M and at all
  its recursive calls (on L n variables with leaf bound nb M (L n) k, Pnp501.nb), so they need not
  hold for every n. With Pnp532.selG_grpP every call has at most 2 2^(D n) choices, and
      workT <= wbP t n,  wbP 0 n = 2 2^(D n) * 2 Bk k (L n),  wbP (t+1) n = 2 2^(D n) * wbP t (L n)
  (work_leP), by Pnp526.cost0_le and Pnp503.nx_step.
    * Cnd, Gd, wbP, gd_cnd, work_leP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp532

namespace Found.Pnp533

open Found.Pnp333 (Bk)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp461 (pre)
open Found.Pnp469 (Ok)
open Found.Pnp472 (grp)
open Found.Pnp478 (sumL)
open Found.Pnp491 (NX)
open Found.Pnp501 (nb)
open Found.Pnp503 (choice_stars nx_step ok_inS)
open Found.Pnp504 (Inv1)
open Found.Pnp510 (sum_le_len)
open Found.Pnp525 (selG selG_mem)
open Found.Pnp526 (cost0 cost0_le)
open Found.Pnp527 (selS sel0 workT)
open Found.Pnp532 (selG_grpP)

/-- The parameter conditions at one call. -/
def Cnd (k : Nat) (L D : Nat -> Nat) (n M : Nat) : Prop :=
  L n + D n = n /\ 1 <= 16 * k * L n /\ 2 * (16 * (M + 1) * k * L n) <= D n

/-- The conditions at the call and at all its recursive calls. -/
def Gd (k : Nat) (L D : Nat -> Nat) : Nat -> Nat -> Nat -> Prop
  | 0, n, M => Cnd k L D n M
  | t + 1, n, M => Cnd k L D n M /\ Gd k L D t (L n) (nb M (L n) k)

/-- The bound on the work. -/
def wbP (k : Nat) (L D : Nat -> Nat) : Nat -> Nat -> Nat
  | 0, n => (2 * 2 ^ (D n)) * (Bk k (L n) + Bk k (L n))
  | t + 1, n => (2 * 2 ^ (D n)) * wbP k L D t (L n)

theorem gd_cnd (k : Nat) (L D : Nat -> Nat) : forall (t n M : Nat), Gd k L D t n M -> Cnd k L D n M
  | 0, _, _, h => h
  | _ + 1, _, _, h => h.1

theorem work_leP (k : Nat) (hk : 1 <= k) (L D : Nat -> Nat) :
    forall (t : Nat) (b : Bool) (f : LC) (n M : Nat), Inv1 k t b f n M -> Gd k L D t n M ->
      workT k D (selS k L D) (sel0 k L D) t b f n <= wbP k L D t n
  | 0, b, f, n, M, h, hg => by
    obtain ⟨hLD, hA, h2⟩ := gd_cnd k L D 0 n M hg
    have hO' : AllT (Ok (L n + D n) k) f := by rw [hLD]; exact h.2.1
    have hg2 := selG_grpP k L D 1 b n f M hLD h.2.1 h.2.2 hA h2
    exact Nat.le_trans
      (cost0_le k hk b f (L n) (D n) h.1 (ok_inS _ _ f hO') _ (selG_mem k L D 1 b n f))
      (Found.Pnp500.mul_mono _ _ hg2 _)
  | t + 1, b, f, n, M, h, hg => by
    obtain ⟨hLD, hA, h2⟩ := hg.1
    have hO' : AllT (Ok (L n + D n) k) f := by rw [hLD]; exact h.2.1
    have hu := selG_mem k L D (t + 2) b n f
    have hg2 := selG_grpP k L D (t + 2) b n f M hLD h.2.1 h.2.2 hA h2
    show sumL (fun x => workT k D (selS k L D) (sel0 k L D) t b (NX k t b f x) (stars x.1.1))
        (grp k (lvD (pre (t + 2) b f)) (D n) (selG k L D (t + 2) b n f)) <=
      (2 * 2 ^ (D n)) * wbP k L D t (L n)
    refine Nat.le_trans (sum_le_len _ (wbP k L D t (L n)) _ (fun x hx => ?_))
      (Found.Pnp500.mul_mono _ _ hg2 _)
    have hs := nx_step k t hk b f (L n) (D n) M h.1 hO' h.2.2 _ hu x hx
    rw [choice_stars k _ (L n) (D n) _ hu x hx]
    exact work_leP k hk L D t b (NX k t b f x) (L n) (nb M (L n) k) hs hg.2

end Found.Pnp533

#print axioms Found.Pnp533.gd_cnd
#print axioms Found.Pnp533.work_leP
