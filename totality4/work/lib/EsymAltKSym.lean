/-
  lib/EsymAltKSym.lean — T46 shared library: exterior powers of Sym^n of a GL2 Satake parameter [al, be].
    rv_perm          rv L ~ L
    rts_swap_perm    Sym^n [be, al] ~ Sym^n [al, be]
    altk_alt2_sym    Lambda^2 (Sym^(n+1)) ~ al be · pl n             (altk form of EsymAlt2Perm2)
    altk_alt2_sym3   Lambda^2 (Sym^3) ~ al be · (Sym^4 ⊕ (al be)^2)  (the case n = 2)
    altk_sym_contra  (al be)^tri(n) · Sym^n ~ (al be)^n · Lambda^n (Sym^n)
                     (Lambda^n Sym^n is Sym^n twisted by det^(n(n-1)/2))
    altk_sym_fe      e_i(Lambda^k Sym^n) · det(Lambda^k Sym^n) = ((al be)^n)^k)^i · e_r(Lambda^k Sym^n)
                     for C(n+1, k) = i + r   (functional equation of Lambda^k Sym^n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKLoc
import lib.EsymAltKFE
import lib.EsymAlt2Perm2
import lib.TlatSymRev
import lib.TlatSymFE

namespace LibEsymAltKSym
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymSym2Alt2 LibEsymAltK LibEsymSymDet LibBinom LibEsymRevL

section
variable {V : Type} (K : CRing V)

theorem rv_perm : ∀ L : List V, List.Perm (rv L) L
  | [] => List.Perm.nil
  | x :: L => by
    show List.Perm (rv L ++ [x]) (x :: L)
    refine List.Perm.trans (LibEsymPermCG.perm_app_right' [x] (rv_perm L)) ?_
    have h := LibEsymPermCG.perm_middle' x [] L
    rw [LibEsymProdAlg.app_nil'] at h
    exact List.Perm.symm h

variable (al be : V)

theorem rts_swap_perm (n : Nat) : List.Perm (rts K be al n 0) (rts K al be n 0) := by
  rw [← LibTlatSymRev.rv_rts K al be n]
  exact rv_perm _

theorem altk_alt2_sym (n : Nat) :
    List.Perm (altk K (rts K al be (n + 1) 0) 2) ((LibEsymPlethClosed.pl K al be n).map (K.mul (K.mul al be))) :=
  List.Perm.trans (altk_two K _) (LibEsymAlt2Perm2.alt2_perm K al be n)

theorem altk_alt2_sym3 : List.Perm (altk K (rts K al be 3 0) 2)
    ((rts K al be 4 0 ++ ((rts K al be 0 0).map (K.mul (K.mul al be))).map (K.mul (K.mul al be))).map
      (K.mul (K.mul al be))) :=
  altk_alt2_sym K al be 2

/-- **Lambda^n of Sym^n is Sym^n twisted by det^(n(n-1)/2).** -/
theorem altk_sym_contra (n : Nat) :
    List.Perm ((rts K al be n 0).map (K.mul (LibTlatUpPow.pw K (K.mul al be) (tri n))))
      ((altk K (rts K al be n 0) n).map (K.mul (LibTlatUpPow.pw K (K.mul al be) n))) := by
  have hp := LibTlatSymFE.paired_rts K al be n 0
  have h := LibEsymAltKLoc.pf_contra K _ (rts K al be n 0) (rts K be al n 0) n (ln_rts K al be n 0) hp
  rw [prd_rts] at h
  exact List.Perm.trans (LibEsymPermCG.perm_map' _ (List.Perm.symm (rts_swap_perm K al be n))) h

/-- **Functional equation of Lambda^k Sym^n.** -/
theorem altk_sym_fe (n k i r : Nat) (h : C (n + 1) k = i + r) :
    K.mul (esym K (altk K (rts K al be n 0) k) i) (LibNewtonLast.pr K (altk K (rts K al be n 0) k))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (n + 0)) k) i)
          (esym K (altk K (rts K al be n 0) k) r) := by
  have hc : C (ln (rts K al be n 0)) k = i + r := by rw [ln_rts]; exact h
  rw [← LibSymPerm.esym_perm K (LibEsymAltKPerm.altk_perm K (rts_swap_perm K al be n) k) i]
  exact LibEsymAltKFE.altk_fe K _ _ _ k i r hc (LibTlatSymFE.paired_rts K al be n 0)
end

end LibEsymAltKSym

#print axioms LibEsymAltKSym.rv_perm
#print axioms LibEsymAltKSym.rts_swap_perm
#print axioms LibEsymAltKSym.altk_alt2_sym
#print axioms LibEsymAltKSym.altk_alt2_sym3
#print axioms LibEsymAltKSym.altk_sym_contra
#print axioms LibEsymAltKSym.altk_sym_fe
