/-
  lib/EsymAltKQBin2.lean — T46 shared library: consequences of the trace identity of lib/EsymAltKQBin.
    altk_symk_herm   tr Lambda^(k+1) Sym^(n+k) = det^tri(k) · tr Sym^n Sym^(k+1)        (with Hermite reciprocity)
    alt2_consistent  ab · tr(pl n) = ab · h_2(Sym^n)   (the k = 1 case agrees with lib/EsymAlt2Perm2)
    altk_sym_big     Lambda^(N+1+j+1) Sym^N = []  and  e_(N+1+j+1)(Sym^N) = 0
    E_swap, E_rec2   E is symmetric in a, b;  E (N+1) (k+1) = a^(k+1) E N (k+1) + b^(N+1) a^k E N k
    pf_sym_qbin      pf_(k+1)(Sym^(n+k)) = (−1)^(k+1) (ab)^tri(k) h_(k+1)(Sym^n)   (local-factor coefficient)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKQBin
import lib.EsymAltKSym
import lib.EsymLocalFac

namespace LibEsymAltKQBin2
open DetChain LibRing LibNewton LibHDual LibTlatSymEsym LibEsymSymPow LibEsymSymPowH LibEsymHermite LibEsymSymDet
  LibEsymAltK LibEsymAltKQBin

section
variable {V : Type} (K : CRing V) (a b : V)

theorem altk_symk_herm (n k : Nat) :
    tr K (altk K (rts K a b (n + k) 0) (k + 1))
      = K.mul (LibTlatUpPow.pw K (K.mul a b) (tri k)) (tr K (symk K (symk K [a, b] (k + 1)) n)) := by
  rw [altk_symk_tr, hermite]

theorem alt2_consistent (n : Nat) :
    K.mul (K.mul a b) (tr K (LibEsymPlethClosed.pl K a b n))
      = K.mul (K.mul a b) (hh K (rts K a b n 0) 2) := by
  rw [← tr_map K, ← LibEsymSymPowTr.tr_perm K (LibEsymAltKSym.altk_alt2_sym K a b n), tr_altk]
  have h := EH K a b 1 n
  show E K a b (n + 1) 2 = _
  rw [h]
  show K.mul (K.mul K.one (K.mul a b)) (H K a b n 2) = _
  show _ = K.mul (K.mul a b) (H K a b n 2)
  lib_ring

theorem altk_sym_big (N j : Nat) : altk K (rts K a b N 0) (N + 1 + j + 1) = [] := by
  have h := altk_big K (rts K a b N 0) j
  rw [ln_rts] at h
  exact h

theorem esym_sym_big (N j : Nat) : esym K (rts K a b N 0) (N + 1 + j + 1) = K.zero := by
  rw [← tr_altk, altk_sym_big]; rfl

theorem E_swap (N k : Nat) : E K b a N k = E K a b N k :=
  LibSymPerm.esym_perm K (LibEsymAltKSym.rts_swap_perm K a b N) k

theorem E_rec2 (N k : Nat) :
    E K a b (N + 1) (k + 1) = K.add (K.mul (LibTlatUpPow.pw K a (k + 1)) (E K a b N (k + 1)))
      (K.mul (K.mul (LibTlatUpPow.pw K b (N + 1)) (LibTlatUpPow.pw K a 0)) (K.mul (LibTlatUpPow.pw K a k) (E K a b N k))) := by
  rw [← E_swap K a b (N + 1), ← E_swap K a b N, ← E_swap K a b N k]
  exact E_rec K b a N k

/-- **The local-factor coefficient of Sym^(n+k) at degree k+1.** -/
theorem pf_sym_qbin (n k : Nat) :
    LibEsymLocalFac.pf K (rts K a b (n + k) 0) (k + 1)
      = K.mul (LibTlatUpPow.pw K (K.neg K.one) (k + 1))
          (K.mul (LibTlatUpPow.pw K (K.mul a b) (tri k)) (H K a b n (k + 1))) := by
  rw [LibEsymLocalFac.pf_val]
  show K.mul _ (E K a b (n + k) (k + 1)) = _
  rw [EH]
end

end LibEsymAltKQBin2

#print axioms LibEsymAltKQBin2.altk_symk_herm
#print axioms LibEsymAltKQBin2.alt2_consistent
#print axioms LibEsymAltKQBin2.altk_sym_big
#print axioms LibEsymAltKQBin2.esym_sym_big
#print axioms LibEsymAltKQBin2.E_swap
#print axioms LibEsymAltKQBin2.E_rec2
#print axioms LibEsymAltKQBin2.pf_sym_qbin
