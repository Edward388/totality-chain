/-
  lib/EsymAltKFusion.lean — T46 shared library: SU(2) fusion for exterior squares and the top-but-one consistency.
    alt2_fusion   Lambda^2 V_(n+3) ~ det · V_(2n+4) ⊕ det^2 · Lambda^2 V_(n+1)
                  (V_m = Sym^m [a, b]; unrolled: Lambda^2 V_(m+1) = det V_(2m) ⊕ det^3 V_(2m-4) ⊕ ...)
    altk_top_tr   e_(k+1)(Sym^(k+1)) = (ab)^tri(k) · e_1(Sym^(k+1))      (Lambda^(k+1) V_(k+1) = det^tri(k) V_(k+1)
                  in trace form, from lib/EsymAltKQBin.EH and Hermite symmetry)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKQBin
import lib.EsymAltKSym

namespace LibEsymAltKFusion
open DetChain LibRing LibNewton LibHDual LibTlatSymEsym LibEsymHermite LibEsymSymDet LibEsymAltK LibEsymAltKQBin

section
variable {V : Type} (K : CRing V) (a b : V)

/-- **Fusion rule for exterior squares of SU(2) representations.** -/
theorem alt2_fusion (n : Nat) :
    List.Perm (altk K (rts K a b (n + 3) 0) 2)
      ((rts K a b (n + n + 4) 0).map (K.mul (K.mul a b))
        ++ ((altk K (rts K a b (n + 1) 0) 2).map (K.mul (K.mul a b))).map (K.mul (K.mul a b))) := by
  refine List.Perm.trans (LibEsymAltKSym.altk_alt2_sym K a b (n + 2)) ?_
  show List.Perm ((rts K a b (n + n + 4) 0
      ++ ((LibEsymPlethClosed.pl K a b n).map (K.mul (K.mul a b))).map (K.mul (K.mul a b))).map (K.mul (K.mul a b))) _
  rw [LibEsymProdAlg.map_app']
  refine LibEsymPermCG.perm_app_left' _ ?_
  exact List.Perm.symm (LibEsymPermCG.perm_map' (K.mul (K.mul a b))
    (LibEsymPermCG.perm_map' (K.mul (K.mul a b)) (LibEsymAltKSym.altk_alt2_sym K a b n)))

/-- **e_(k+1)(Sym^(k+1)) = (ab)^tri(k) e_1(Sym^(k+1)).** -/
theorem altk_top_tr (k : Nat) :
    esym K (rts K a b (k + 1) 0) (k + 1) = K.mul (LibTlatUpPow.pw K (K.mul a b) (tri k)) (esym K (rts K a b (k + 1) 0) 1) := by
  have h := EH K a b k 1
  rw [show 1 + k = k + 1 from by lib_nat] at h
  show E K a b (k + 1) (k + 1) = _
  rw [h, H_symm, LibEsymAltKQBin.e1_h1]
  rfl
end

end LibEsymAltKFusion

#print axioms LibEsymAltKFusion.alt2_fusion
#print axioms LibEsymAltKFusion.altk_top_tr
