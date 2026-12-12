/-
  T330 piece 515. found/Pnp515 -- the number of base calls with the least loaded star sets (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Lemma 3.3 and Section 3: the recursion
  has at most 2 cnt(M, s) 2^d children per node, where M is the leaf bound at that level).

  callsS counts the base calls of Pnp511.cntS. With the selector Pnp512.selA, a call at depth t + 1
  on n variables with the invariant Pnp504.Inv1 and leaf bound M has at most
      cb t n M,   cb 0 n M = 1,   cb (t+1) n M = 2 cnt(M, s n) 2^(D n) * cb t (L n) (nb M (L n) k)
  base calls (callsA_le): each call has at most 2 cnt(M, s n) 2^(D n) choices (Pnp514.selA_grp),
  every choice has L n stars (Pnp503.choice_stars) and keeps the invariant with leaf bound
  nb M (L n) k (Pnp503.nx_step).
    * callsS, cb, callsA_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp514
import found.Pnp504
import found.Pnp510

namespace Found.Pnp515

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
open Found.Pnp503 (choice_stars nx_step)
open Found.Pnp504 (Inv1)
open Found.Pnp510 (sum_le_len)
open Found.Pnp512 (selA selA_mem)
open Found.Pnp514 (selA_grp)

/-- The base calls of cntS. -/
def callsS (k : Nat) (D : Nat -> Nat) (S : Nat -> Bool -> Nat -> LC -> List Bool) : Nat -> Bool -> LC -> Nat -> Nat
  | 0, _, _, _ => 1
  | t + 1, b, f, n => sumL (fun x => callsS k D S t b (NX k t b f x) (stars x.1.1))
      (grp k (lvD (pre (t + 2) b f)) (D n) (S t b n f))

/-- The bound on the base calls. -/
def cb (k : Nat) (L D s : Nat -> Nat) : Nat -> Nat -> Nat -> Nat
  | 0, _, _ => 1
  | t + 1, n, M => (2 * cnt M (s n) * 2 ^ (D n)) * cb k L D s t (L n) (nb M (L n) k)

theorem callsA_le (k : Nat) (hk : 1 <= k) (L D s : Nat -> Nat) (hLD : forall n, L n + D n = n)
    (hlt : forall n, L n < (k + 1) * (s n + 1)) (hA : forall n, 1 <= 16 * k * L n)
    (h2 : forall n, 2 * (16 * k * L n) <= D n) :
    forall (t : Nat) (b : Bool) (f : LC) (n M : Nat), Inv1 k t b f n M ->
      callsS k D (selA k L D) t b f n <= cb k L D s t n M
  | 0, _, _, _, _, _ => Nat.le_refl 1
  | t + 1, b, f, n, M, h => by
    have hO' : AllT (Ok (L n + D n) k) f := by rw [hLD n]; exact h.2.1
    have hu := selA_mem k L D t b n f
    have hg := selA_grp k L D t b n f M (s n) (hLD n) h.2.1 h.2.2 (hlt n) (hA n) (h2 n)
    show sumL (fun x => callsS k D (selA k L D) t b (NX k t b f x) (stars x.1.1))
        (grp k (lvD (pre (t + 2) b f)) (D n) (selA k L D t b n f)) <=
      (2 * cnt M (s n) * 2 ^ (D n)) * cb k L D s t (L n) (nb M (L n) k)
    refine Nat.le_trans (sum_le_len _ (cb k L D s t (L n) (nb M (L n) k)) _ (fun x hx => ?_))
      (Found.Pnp500.mul_mono _ _ hg _)
    have hs := nx_step k t hk b f (L n) (D n) M h.1 hO' h.2.2 _ hu x hx
    rw [choice_stars k _ (L n) (D n) _ hu x hx]
    exact callsA_le k hk L D s hLD hlt hA h2 t b (NX k t b f x) (L n) (nb M (L n) k) hs

end Found.Pnp515

#print axioms Found.Pnp515.callsA_le
