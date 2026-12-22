/-
  lib/acc/AccMagReqFix.lean — T46 shared library, P vs NP cell 5' (S5, GoodW, item (k) of work/PNP_MAG.md): how the
  size of the local reduction R fixes the lower bound that GoodW demands of the oracle Q (queries of length l).
    fixed_req   if |R|·(P+1) + lv R + |R|·P ≤ S, an ordinary lower bound S for Ld forces every ordinary formula f of Q
                to have size + leaves > P: one fixed bound P, set by S and R (not "every polynomial")
    tight       conversely one formula f of Q with |R|·(|f|+1) + lv R + |R|·lv f ≤ S refutes the lower bound S:
                the demanded bound and the magnification upper bound are the same inequality
    req_mono    a smaller R (size and leaves) gives a stronger necessary condition: the bound demanded through R'
                implies the one through R, so shrinking R can only raise the demanded bound, never lower it
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagWeakOrc

namespace LibAccMagReqFix
open Found.Pnp815 LibAccMagLocal LibAccMagDnf2 LibAccMagFix LibAccMagCor51 LibAccMagPlugSz LibAccMagWeakOrc

/-- **A fixed lower bound for the oracle.** -/
theorem fixed_req (Ld : (Nat → Bool) → Bool) (Q : List Bool → Bool) (S l P : Nat) (hLB : LBloc' Ld S 0 0)
    (R : OV) (hl : LenV l R) (hR : ∀ x, evV Q x R = Ld x)
    (hS : szV R * (P + 1) + (lvV R + szV R * P) ≤ S) (f : AF)
    (hf : ∀ (is : List Nat) (x : Nat → Bool), is.length = l → evA (fun j => x (getN is j)) f = Q (is.map x)) :
    P < szA f + LibAccCompose.lvA f :=
  lt_of_not_le' P _ (fun hP =>
    have h1 : szA f ≤ P := Nat.le_trans (Nat.le_add_right _ _) hP
    have h2 : LibAccCompose.lvA f ≤ P := Nat.le_trans (Nat.le_add_left _ _) hP
    have hb : szV R * (szA f + 1) + (lvV R + szV R * LibAccCompose.lvA f) ≤ S :=
      Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ h1))
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)) hS
    Nat.lt_irrefl S (Nat.lt_of_lt_of_le (must_contain Ld Q S l hLB R hl hR f hf) hb))

/-- **The same inequality refutes the lower bound.** -/
theorem tight (Ld : (Nat → Bool) → Bool) (Q : List Bool → Bool) (S l : Nat)
    (R : OV) (hl : LenV l R) (hR : ∀ x, evV Q x R = Ld x) (f : AF)
    (hf : ∀ (is : List Nat) (x : Nat → Bool), is.length = l → evA (fun j => x (getN is j)) f = Q (is.map x))
    (hb : szV R * (szA f + 1) + (lvV R + szV R * LibAccCompose.lvA f) ≤ S) : ¬ LBloc' Ld S 0 0 := fun hLB =>
  Nat.lt_irrefl S (Nat.lt_of_lt_of_le (must_contain Ld Q S l hLB R hl hR f hf) hb)

/-- **Shrinking R strengthens the demand.** -/
theorem req_mono (S a b r r' v v' : Nat) (hr : r' ≤ r) (hv : v' ≤ v) (h : S < r' * (a + 1) + (v' + r' * b)) :
    S < r * (a + 1) + (v + r * b) :=
  Nat.lt_of_lt_of_le h (Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.add_le_add hv (Nat.mul_le_mul_right _ hr)))

end LibAccMagReqFix

#print axioms LibAccMagReqFix.fixed_req
#print axioms LibAccMagReqFix.tight
#print axioms LibAccMagReqFix.req_mono
