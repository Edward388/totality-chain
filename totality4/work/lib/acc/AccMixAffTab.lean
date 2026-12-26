/-
  lib/acc/AccMixAffTab.lean — T46 shared library, P vs NP cell 5' (round 806). **The zero-mod-3 affine identity as a
  finite table.** For every mask h in Wtab (the 15 nonzero elements of W), every v < 6 and all (nb, ob), (nc, oc) < 6
  with ob + 2 nb = 0 and oc + 2 nc = 0 mod 3 (blocks whose weighted sum is 0 mod 3):
  (D1^(nb+nc) h)(v + ob + oc) = (D1^nb h)(v + ob) xor (D1^nc h)(v + oc) xor h(v) (aff_all, checked by rfl). This is the
  identity (U_b - 1)(U_c - 1) = 0 on W behind the cluster pair property. Lean 4 core only, no axioms.
-/
import lib.acc.AccAffineBlocks
namespace LibAccMixAffTab
set_option autoImplicit false
open LibAccMixWin (allB bit Dk Wtab allL)

def z3 (n o : Nat) : Bool := Nat.beq ((o + 2 * n) % 3) 0

def affOK (h : Nat) : Bool :=
  allB 6 fun nb => allB 6 fun ob => allB 6 fun nc => allB 6 fun oc =>
    !(z3 nb ob && z3 nc oc) || (allB 6 fun v =>
      Bool.beq (bit (Dk h (nb + nc)) ((v + ob + oc) % 6))
        (xor (xor (bit (Dk h nb) ((v + ob) % 6)) (bit (Dk h nc) ((v + oc) % 6))) (bit h v)))

def affAll : Bool := allL Wtab affOK

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem aff_all : affAll = true := rfl

end LibAccMixAffTab

#print axioms LibAccMixAffTab.z3
#print axioms LibAccMixAffTab.affOK
#print axioms LibAccMixAffTab.affAll
#print axioms LibAccMixAffTab.aff_all
