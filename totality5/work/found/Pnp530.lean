/-
  T330 piece 530. found/Pnp530 -- #SAT for layered circuits with fewer leaves than exhaustive
  search by any constant factor (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012,
  Theorem 1.1 in counting form, with the parameters as hypotheses).

  For a layered circuit f of depth t + 1 on n variables with width k leaf terms and at most M leaf
  DNFs (Pnp504.Inv1), the counting algorithm Pnp524.cntT with the least loaded star sets
  (Pnp527.selS, sel0) returns the number of satisfying assignments (Pnp524.cntT_count), and visits
  at most 2^n / C leaves of the branching search when the last level has l = r + q (k+2) stars with
  q >= 2 C G d (Pnp529.savings):
      cntT ... f n = #{as in BL n : f (toF as)}  and  C * workT ... f n <= 2^n          (ac0_count).
    * ac0_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp529

namespace Found.Pnp530

open Found.Pnp9 (pow2)
open Found.Pnp383 (LC evC)
open Found.Pnp439 (BL)
open Found.Pnp478 (cntB)
open Found.Pnp481 (toF)
open Found.Pnp503 (ok_inS)
open Found.Pnp504 (Inv1)
open Found.Pnp524 (cntT cntT_count)
open Found.Pnp525 (selG_mem)
open Found.Pnp527 (selS sel0 workT)
open Found.Pnp528 (Li Gp)
open Found.Pnp529 (savings)

/-- The counting algorithm is exact and beats exhaustive search by the factor C. -/
theorem ac0_count (k : Nat) (hk : 1 <= k) (L D s : Nat -> Nat) (hLD : forall n, L n + D n = n)
    (hlt : forall n, L n < (k + 1) * (s n + 1)) (hA : forall n, 1 <= 16 * k * L n)
    (h2 : forall n, 2 * (16 * k * L n) <= D n) (t : Nat) (b : Bool) (f : LC) (n M : Nat)
    (hI : Inv1 k t b f n M) (C q r d : Nat) (hd : 1 + d = pow2 (k + 2))
    (hl : Li L t n = r + q * (k + 2)) (hq : 2 * C * Gp k L s t n M * d <= q) :
    cntT k D (selS k L D) (sel0 k L D) t b f n = cntB (fun a => evC a f) ((BL n).map toF) /\
      C * workT k D (selS k L D) (sel0 k L D) t b f n <= 2 ^ n :=
  And.intro
    (cntT_count k L D (selS k L D) (sel0 k L D) hLD
      (fun t' b' n' f' => selG_mem k L D (t' + 2) b' n' f') (fun b' n' f' => selG_mem k L D 1 b' n' f')
      t b f n hI.1 (ok_inS _ _ f hI.2.1))
    (savings k hk L D s hLD hlt hA h2 t b f n M hI C q r d hd hl hq)

end Found.Pnp530

#print axioms Found.Pnp530.ac0_count
