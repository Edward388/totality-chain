/-
  lib/EsymAlt2Perm.lean — T46 shared library: the exterior square respects permutations of the root list, and
  the Lambda^2(Sym^n) local factor in window 1's Satake form.
    alt2L_perm      L ~ L'  ⇒  alt2L L ~ alt2L L'
    cf_alt2_symL    GLnLocal.cf (Lambda^2 of symL (n+1)) = pf (det · pl n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymLPerm
import lib.EsymAlt2Closed

namespace LibEsymAlt2Perm
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymSym2Alt2 LibEsymProdAlg LibEsymPermCG LibEsymPlethClosed
  LibEsymPieri LibEsymLocalFac

section
variable {V : Type} (K : CRing V)

theorem alt2L_perm {L L' : List V} (h : List.Perm L L') : List.Perm (alt2L K L) (alt2L K L') := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x hp ih => exact List.Perm.trans (perm_app_right' _ (perm_map' _ hp)) (perm_app_left' _ ih)
  | swap x y l =>
    show List.Perm (K.mul y x :: (l.map (K.mul y) ++ (l.map (K.mul x) ++ alt2L K l)))
      (K.mul x y :: (l.map (K.mul x) ++ (l.map (K.mul y) ++ alt2L K l)))
    rw [show K.mul y x = K.mul x y from by lib_ring]
    refine List.Perm.cons _ ?_
    rw [← app_assoc', ← app_assoc']
    exact perm_app_right' _ (perm_app_comm' _ _)
  | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2

variable (al be : V)

/-- **Lambda^2 of window 1's Sym^(n+1) list: Satake coefficients = pf (det · pl n).** -/
theorem cf_alt2_symL (n k : Nat) :
    GLnLocal.cf K (alt2L K (SymNLocal.symL K al be (n + 1))) k
      = pf K ((pl K al be n).map (K.mul (K.mul al be))) k := by
  rw [LibEsymSymLBridge.cf_pf K]
  exact pf_ee K (ee_trans K (LibSymPerm.esym_perm K (alt2L_perm K (LibEsymSymLPerm.symL_perm K al be (n + 1))))
    (LibEsymAlt2Closed.alt2_closed K al be n)) k
end

end LibEsymAlt2Perm

#print axioms LibEsymAlt2Perm.alt2L_perm
#print axioms LibEsymAlt2Perm.cf_alt2_symL
