/-
  T330 piece 549. found/Pnp549 -- the work bound with the number of leaves only in the factor
  ((1 + E) / E)^(M (t+1)), E = 2^(k+1) (route W, algorithmic side: Impagliazzo, Matthews and Paturi
  2012, Section 3).

  CndE n: L n + D n = n, 1 <= 16 k (L n) and 4 * 16 k (L n) <= D n (no M). GdE: CndE at every call.
  Under the invariant Pnp542.InvR with leaf bound M,
      workR * E^(M (t+1)) <= wbP t n * (1 + E)^(M (t+1))                              (work_leE),
  by Pnp548.selG_grpM at every level and Pnp542.cost0R_le at the last.
    * CndE, GdE, gdE_cnd, c1, c2, c3, c4, c5, ex, work_leE.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp548
import lib.Semi

namespace Found.Pnp549

open Found.RootComp (CNF)
open Found.Pnp328 (VB)
open Found.Pnp333 (Bk)
open Found.Pnp366 (stars)
open Found.Pnp383 (LC)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp461 (pre)
open Found.Pnp466 (GR)
open Found.Pnp469 (Ok)
open Found.Pnp472 (grp)
open Found.Pnp478 (sumL)
open Found.Pnp491 (RCr)
open Found.Pnp503 (choice_stars ok_inS)
open Found.Pnp510 (sum_le_len)
open Found.Pnp525 (selG selG_mem)
open Found.Pnp527 (selS sel0)
open Found.Pnp533 (wbP)
open Found.Pnp539 (rsC)
open Found.Pnp542 (InvR workR cost0R_le grR_step)
open Found.Pnp544 (pow_addM)
open Found.Pnp547 (sumL_mulr)
open Found.Pnp548 (selG_grpM)

/-- The parameter conditions at one call, without the leaf bound. -/
def CndE (k : Nat) (L D : Nat -> Nat) (n : Nat) : Prop :=
  L n + D n = n /\ 1 <= 16 * k * L n /\ 2 * (2 * (16 * k * L n)) <= D n

def GdE (k : Nat) (L D : Nat -> Nat) : Nat -> Nat -> Prop
  | 0, n => CndE k L D n
  | t + 1, n => CndE k L D n /\ GdE k L D t (L n)

theorem gdE_cnd (k : Nat) (L D : Nat -> Nat) : forall (t n : Nat), GdE k L D t n -> CndE k L D n
  | 0, _, h => h
  | _ + 1, _, h => h.1

theorem c1 (X B Y : Nat) : X * (B + B) * Y = X * Y * (B + B) := by lib_nat
theorem c2 (P Q B : Nat) : 2 * P * Q * (B + B) = 2 * P * (B + B) * Q := by lib_nat
theorem c3 (S A B : Nat) : S * (A * B) = S * A * B := by lib_nat
theorem c4 (G W E : Nat) : G * W * E = G * E * W := by lib_nat
theorem c5 (P Q V R : Nat) : 2 * P * Q * (V * R) = 2 * P * V * (R * Q) := by lib_nat
theorem ex (M t : Nat) : M * (t + 1 + 1) = M * (t + 1) + M := by lib_nat

theorem work_leE (k : Nat) (hk : 1 <= k) (L D : Nat -> Nat) :
    forall (t : Nat) (b : Bool) (f : LC) (R : CNF) (n M : Nat), InvR k t b f R n M -> GdE k L D t n ->
      workR k D (selS k L D) (sel0 k L D) t b f R n * (2 ^ (k + 1)) ^ (M * (t + 1)) <=
        wbP k L D t n * (1 + 2 ^ (k + 1)) ^ (M * (t + 1))
  | 0, b, f, R, n, M, h, hg => by
    obtain ⟨hLD, hA, h4⟩ := (hg : CndE k L D n)
    have hO' : AllT (Ok (L n + D n) k) f := by rw [hLD]; exact h.2.1
    have hRv' : forall c, c ∈ R -> VB (L n + D n) c := by rw [hLD]; exact h.2.2.2.1
    have hg2 := selG_grpM k L D 1 b n f M hLD h.2.1 h.2.2.1 hA h4
    have hw := cost0R_le k hk b f R (L n) (D n) h.1 (ok_inS _ _ f hO') hRv' h.2.2.2.2 _ (selG_mem k L D 1 b n f)
    rw [Nat.zero_add, Nat.mul_one]
    show workR k D (selS k L D) (sel0 k L D) 0 b f R n * (2 ^ (k + 1)) ^ M <=
      2 * 2 ^ (D n) * (Bk k (L n) + Bk k (L n)) * (1 + 2 ^ (k + 1)) ^ M
    refine Nat.le_trans (Nat.mul_le_mul_right _ hw) ?_
    rw [c1 _ (Bk k (L n)) ((2 ^ (k + 1)) ^ M), <- c2 (2 ^ (D n)) ((1 + 2 ^ (k + 1)) ^ M) (Bk k (L n))]
    exact Nat.mul_le_mul_right _ hg2
  | t + 1, b, f, R, n, M, h, hg => by
    obtain ⟨hLD, hA, h4⟩ := hg.1
    have hO' : AllT (Ok (L n + D n) k) f := by rw [hLD]; exact h.2.1
    have hRv' : forall c, c ∈ R -> VB (L n + D n) c := by rw [hLD]; exact h.2.2.2.1
    have hu := selG_mem k L D (t + 2) b n f
    have hg2 := selG_grpM k L D (t + 2) b n f M hLD h.2.1 h.2.2.1 hA h4
    rw [ex, pow_addM (2 ^ (k + 1)) (M * (t + 1)) M, pow_addM (1 + 2 ^ (k + 1)) (M * (t + 1)) M]
    show sumL (fun x => workR k D (selS k L D) (sel0 k L D) t b (GR k (t + 1) b f x.1.1 (x.1.2, x.2))
        (RCr k (lvD (pre (t + 2) b f)) x ++ rsC x.1.1 R) (stars x.1.1))
        (grp k (lvD (pre (t + 2) b f)) (D n) (selG k L D (t + 2) b n f)) *
        ((2 ^ (k + 1)) ^ (M * (t + 1)) * (2 ^ (k + 1)) ^ M) <=
      2 * 2 ^ (D n) * wbP k L D t (L n) * ((1 + 2 ^ (k + 1)) ^ (M * (t + 1)) * (1 + 2 ^ (k + 1)) ^ M)
    have h1 : sumL (fun x => workR k D (selS k L D) (sel0 k L D) t b (GR k (t + 1) b f x.1.1 (x.1.2, x.2))
        (RCr k (lvD (pre (t + 2) b f)) x ++ rsC x.1.1 R) (stars x.1.1))
        (grp k (lvD (pre (t + 2) b f)) (D n) (selG k L D (t + 2) b n f)) * (2 ^ (k + 1)) ^ (M * (t + 1)) <=
        (grp k (lvD (pre (t + 2) b f)) (D n) (selG k L D (t + 2) b n f)).length *
          (wbP k L D t (L n) * (1 + 2 ^ (k + 1)) ^ (M * (t + 1))) := by
      rw [<- sumL_mulr]
      refine sum_le_len _ _ _ (fun x hx => ?_)
      have hs := grR_step k t hk b f R (L n) (D n) M h.1 hO' h.2.2.1 hRv' h.2.2.2.2 _ hu x hx
      show workR k D (selS k L D) (sel0 k L D) t b (GR k (t + 1) b f x.1.1 (x.1.2, x.2))
          (RCr k (lvD (pre (t + 2) b f)) x ++ rsC x.1.1 R) (stars x.1.1) * (2 ^ (k + 1)) ^ (M * (t + 1)) <= _
      rw [choice_stars k _ (L n) (D n) _ hu x hx]
      exact work_leE k hk L D t b _ _ (L n) M hs hg.2
    rw [c3 _ ((2 ^ (k + 1)) ^ (M * (t + 1))) ((2 ^ (k + 1)) ^ M)]
    refine Nat.le_trans (Nat.mul_le_mul_right _ h1) ?_
    rw [c4 _ (wbP k L D t (L n) * (1 + 2 ^ (k + 1)) ^ (M * (t + 1))) ((2 ^ (k + 1)) ^ M)]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hg2) (Nat.le_of_eq (c5 _ _ _ _))

end Found.Pnp549

#print axioms Found.Pnp549.gdE_cnd
#print axioms Found.Pnp549.c1
#print axioms Found.Pnp549.c2
#print axioms Found.Pnp549.c3
#print axioms Found.Pnp549.c4
#print axioms Found.Pnp549.c5
#print axioms Found.Pnp549.ex
#print axioms Found.Pnp549.work_leE
