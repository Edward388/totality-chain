/-
  lib/EsymAltKQBinEe2.lean — T46 shared library: character (all e_t) forms over a ring where 1, 2, 3, ... are units.
    ee_alt2_sym    Lambda^2 Sym^(n+1) ≅ det · Sym^2 Sym^n
    ee_alt3_sym    Lambda^3 Sym^(n+2) ≅ det^3 · Sym^3 Sym^n
    hermite_ee     Sym^k Sym^n ≅ Sym^n Sym^k            (Hermite reciprocity on characters)
    ee_qbin_herm   Lambda^(k+1) Sym^(n+k) ≅ det^tri(k) · Sym^n Sym^(k+1)
    pf_qbin        the local factors agree: pf (Lambda^(k+1) Sym^(n+k)) = pf (det^tri(k) · Sym^(k+1) Sym^n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKQBinEe
import lib.EsymLocalFac

namespace LibEsymAltKQBinEe2
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymSymPow LibEsymSymPowH LibEsymAltK LibEsymSymDet
  LibEsymAltKQBinEe

section
variable {V : Type} (K : CRing V) (hinv : ∀ k : Nat, ∃ u : V, K.mul (castN K (k + 1)) u = K.one) (a b : V)

include hinv in
theorem ee_alt2_sym (n : Nat) : ∀ t, esym K (altk K (rts K a b (n + 1) 0) 2) t
    = esym K ((symk K (rts K a b n 0) 2).map (K.mul (LibTlatUpPow.pw K (K.mul a b) 1))) t :=
  ee_qbin K hinv a b n 1

include hinv in
theorem ee_alt3_sym (n : Nat) : ∀ t, esym K (altk K (rts K a b (n + 2) 0) 3) t
    = esym K ((symk K (rts K a b n 0) 3).map (K.mul (LibTlatUpPow.pw K (K.mul a b) 3))) t :=
  ee_qbin K hinv a b n 2

include hinv in
/-- **Hermite reciprocity on characters.** -/
theorem hermite_ee (n k : Nat) : ∀ t, esym K (symk K (rts K a b n 0) k) t = esym K (symk K (rts K a b k 0) n) t := by
  refine LibEsymPsumEe.esym_of_psum K _ _ hinv (fun j => ?_)
  have hm : ∀ x y : V, LibTlatUpPow.pw K (K.mul x y) j = K.mul (LibTlatUpPow.pw K x j) (LibTlatUpPow.pw K y j) :=
    fun x y => pw_mul K x y j
  rw [psum_tr, psum_tr, ← LibEsymAltKPow.symk_hom K _ hm (LibEsymAltKPow.pw_one K j),
    ← LibEsymAltKPow.symk_hom K _ hm (LibEsymAltKPow.pw_one K j), LibEsymAltKPow.rts_pow, LibEsymAltKPow.rts_pow,
    tr_symk, tr_symk]
  exact LibEsymHermite.H_symm K _ _ n k

include hinv in
theorem ee_qbin_herm (n k : Nat) : ∀ t, esym K (altk K (rts K a b (n + k) 0) (k + 1)) t
    = esym K ((symk K (rts K a b (k + 1) 0) n).map (K.mul (LibTlatUpPow.pw K (K.mul a b) (tri k)))) t := by
  intro t
  rw [ee_qbin K hinv a b n k t, LibTlatSymScale.esym_map_scale, LibTlatSymScale.esym_map_scale,
    hermite_ee K hinv a b n (k + 1) t]

include hinv in
theorem pf_qbin (n k : Nat) (t : Nat) :
    LibEsymLocalFac.pf K (altk K (rts K a b (n + k) 0) (k + 1)) t
      = LibEsymLocalFac.pf K ((symk K (rts K a b n 0) (k + 1)).map (K.mul (LibTlatUpPow.pw K (K.mul a b) (tri k)))) t := by
  rw [LibEsymLocalFac.pf_val, LibEsymLocalFac.pf_val, ee_qbin K hinv a b n k t]
end

end LibEsymAltKQBinEe2

#print axioms LibEsymAltKQBinEe2.ee_alt2_sym
#print axioms LibEsymAltKQBinEe2.ee_alt3_sym
#print axioms LibEsymAltKQBinEe2.hermite_ee
#print axioms LibEsymAltKQBinEe2.ee_qbin_herm
#print axioms LibEsymAltKQBinEe2.pf_qbin
