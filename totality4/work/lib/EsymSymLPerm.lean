/-
  lib/EsymSymLPerm.lean — T46 shared library: window 1's Sym^n Satake list is a permutation of the root list,
  the symmetric square respects permutations, and the Sym^2(Sym^n) / Sym^n(Sym^2) local factors in window 1's
  Satake form are the closed form pl n.
    symL_perm      SymNLocal.symL α β n ~ rts α β n 0
    sym2L_perm     L ~ L'  ⇒  sym2L L ~ sym2L L'
    cf_sym2_symL   GLnLocal.cf (Sym^2 of symL n) = pf (pl n)
    cf_symk_sym2   GLnLocal.cf (Sym^n of Sym^2 [α, β]) = pf (pl n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymHermite2P

namespace LibEsymSymLPerm
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymSym2Alt2 LibEsymSymPow LibEsymProdAlg LibEsymPermCG
  LibEsymCGAll LibEsymPlethClosed LibEsymPieri LibEsymLocalFac

section
variable {V : Type} (K : CRing V)

theorem sym2L_perm {L L' : List V} (h : List.Perm L L') : List.Perm (sym2L K L) (sym2L K L') := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x hp ih => exact List.Perm.cons _ (List.Perm.trans (perm_app_right' _ (perm_map' _ hp)) (perm_app_left' _ ih))
  | swap x y l =>
    show List.Perm (K.mul y y :: K.mul y x :: (l.map (K.mul y) ++ K.mul x x :: (l.map (K.mul x) ++ sym2L K l)))
      (K.mul x x :: K.mul x y :: (l.map (K.mul x) ++ K.mul y y :: (l.map (K.mul y) ++ sym2L K l)))
    refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _
      (List.Perm.symm (perm_middle' (K.mul x x) (l.map (K.mul x) ++ sym2L K l) (l.map (K.mul y)))))) ?_
    refine List.Perm.trans ?_ (List.Perm.cons _ (List.Perm.cons _
      (perm_middle' (K.mul y y) (l.map (K.mul y) ++ sym2L K l) (l.map (K.mul x)))))
    rw [show K.mul x y = K.mul y x from by lib_ring]
    refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
    refine List.Perm.trans (List.Perm.swap _ _ _) ?_
    refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
    refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))
    rw [← app_assoc', ← app_assoc']
    exact perm_app_right' _ (perm_app_comm' _ _)
  | trans _ _ ih1 ih2 => exact List.Perm.trans ih1 ih2

variable (al be : V)

/-- **window 1's Sym^n Satake list is a permutation of the Sym^n root list.** -/
theorem symL_perm : ∀ n : Nat, List.Perm (SymNLocal.symL K al be n) (rts K al be n 0)
  | 0 => perm_refl' _
  | 1 => by
    show List.Perm [al, be] (rts K al be 1 0)
    rw [LibEsymSym2Std.rts1_val K al be]
  | n + 2 => by
    show List.Perm ([Frobenius.pw K al (n + 2), Frobenius.pw K be (n + 2)]
      ++ (SymNLocal.symL K al be n).map (K.mul (K.mul al be))) (rts K al be (n + 2) 0)
    rw [LibEsymSymLBridge.pw_eq K al, LibEsymSymLBridge.pw_eq K be]
    exact List.Perm.trans (perm_app_left' _ (perm_map' _ (symL_perm n)))
      (List.Perm.symm (LibEsymSymLBridge.rts_two K al be n))

/-- **Sym^2 of window 1's Sym^n list: Satake coefficients = pf (pl n).** -/
theorem cf_sym2_symL (n k : Nat) :
    GLnLocal.cf K (sym2L K (SymNLocal.symL K al be n)) k = pf K (pl K al be n) k := by
  rw [LibEsymSymLBridge.cf_pf K]
  exact pf_ee K (ee_trans K (LibSymPerm.esym_perm K (sym2L_perm K (symL_perm K al be n))) (sym2_closed K al be n)) k

/-- **Sym^n of Sym^2 [α, β]: Satake coefficients = pf (pl n).** -/
theorem cf_symk_sym2 (n k : Nat) :
    GLnLocal.cf K (symk K (sym2L K [al, be]) n) k = pf K (pl K al be n) k := by
  rw [LibEsymSymLBridge.cf_pf K]
  exact pf_ee K (LibSymPerm.esym_perm K (LibEsymHermite2P.symk_sym2 K al be n)) k
end

end LibEsymSymLPerm

#print axioms LibEsymSymLPerm.sym2L_perm
#print axioms LibEsymSymLPerm.symL_perm
#print axioms LibEsymSymLPerm.cf_sym2_symL
#print axioms LibEsymSymLPerm.cf_symk_sym2
