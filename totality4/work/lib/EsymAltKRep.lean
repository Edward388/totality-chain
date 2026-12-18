/-
  lib/EsymAltKRep.lean — T46 shared library: further exterior-power identities.
    rp, esym_rep     n equal roots x:  e_k = C(n, k) · x^k   (the trivial representation twisted by x)
    tr_altk_rep      tr Lambda^k of n equal roots = C(n, k) · x^k
    esym2_tensor     e_2(A ⊗ B) = tr Sym^2 A · e_2(B) + e_2(A) · tr Sym^2 B
    pf_altk_sym_fe   local-factor functional equation of Lambda^k Sym^n:
                     ((al be)^tri(n))^t pf_t(Lambda^k Sym^n) = (((al be)^n)^k)^t pf_t(Lambda^(n+1−k) Sym^n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKPf
import lib.EsymAltKSym
import lib.EsymSq2TensorTr
import lib.Binom

namespace LibEsymAltKRep
open DetChain LibRing LibNewton LibEsymProdL LibEsymSym2Alt2 LibEsymAltK LibEsymSymDet LibBinom LibEsymSymPowH
  LibTlatSymEsym LibEsymLocalFac

section
variable {V : Type} (K : CRing V)

def rp (x : V) : Nat → List V
  | 0 => []
  | n + 1 => x :: rp x n

/-- **n equal roots: e_k = C(n, k) x^k.** -/
theorem esym_rep (x : V) : ∀ (n k : Nat), esym K (rp x n) k = K.mul (castN K (C n k)) (LibTlatUpPow.pw K x k)
  | 0, 0 => by show K.one = K.mul (K.add K.one K.zero) K.one; lib_ring
  | 0, k + 1 => by show K.zero = K.mul K.zero (LibTlatUpPow.pw K x (k + 1)); lib_ring
  | n + 1, 0 => by
    rw [LibEsymRevL.esym_nil_zero]
    show K.one = K.mul (K.add K.one K.zero) K.one; lib_ring
  | n + 1, k + 1 => by
    show K.add (esym K (rp x n) (k + 1)) (K.mul x (esym K (rp x n) k))
      = K.mul (castN K (C n k + C n (k + 1))) (K.mul (LibTlatUpPow.pw K x k) x)
    rw [esym_rep x n (k + 1), esym_rep x n k, castN_add]
    show K.add (K.mul (castN K (C n (k + 1))) (K.mul (LibTlatUpPow.pw K x k) x)) _ = _
    lib_ring

theorem tr_altk_rep (x : V) (n k : Nat) :
    tr K (altk K (rp x n) k) = K.mul (castN K (C n k)) (LibTlatUpPow.pw K x k) := by
  rw [tr_altk, esym_rep]

theorem esym2_tensor (A B : List V) :
    esym K (prodList K A B) 2
      = K.add (K.mul (tr K (sym2L K A)) (esym K B 2)) (K.mul (esym K A 2) (tr K (sym2L K B))) := by
  have hA : tr K (alt2L K A) = esym K A 2 := by
    rw [← tr_altk, LibEsymSymPowTr.tr_perm K (altk_two K A)]
  have hB : tr K (alt2L K B) = esym K B 2 := by
    rw [← tr_altk, LibEsymSymPowTr.tr_perm K (altk_two K B)]
  rw [← tr_altk, LibEsymSymPowTr.tr_perm K (altk_two K _), LibEsymSq2TensorTr.tr_alt2_tensor, hA, hB]

variable (al be : V)

/-- **Local-factor functional equation of Lambda^k Sym^n.** -/
theorem pf_altk_sym_fe (n k j t : Nat) (hn : n + 1 = j + k) :
    K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (tri n)) t) (pf K (altk K (rts K al be n 0) k) t)
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (n + 0)) k) t)
          (pf K (altk K (rts K al be n 0) j) t) := by
  have h := LibEsymAltKPf.pf_altk_dual K _ (rts K al be n 0) (rts K be al n 0) k j t
    ((ln_rts K al be n 0).trans hn) (LibTlatSymFE.paired_rts K al be n 0)
  rw [prd_rts, LibEsymLocalFacSq.pf_perm K
    (LibEsymAltKPerm.altk_perm K (LibEsymAltKSym.rts_swap_perm K al be n) k) t] at h
  exact h
end

end LibEsymAltKRep

#print axioms LibEsymAltKRep.esym_rep
#print axioms LibEsymAltKRep.tr_altk_rep
#print axioms LibEsymAltKRep.esym2_tensor
#print axioms LibEsymAltKRep.pf_altk_sym_fe
