/-
  lib/EsymAltKMisc.lean — T46 shared library: further facts on exterior powers of root lists.
    altk_snoc       Lambda^(k+1) (L ⊕ [y]) ~ Lambda^(k+1) L ⊕ y · Lambda^k L     (adding one root)
    duality_list    sum over i of (−1)^i tr(Lambda^i L) tr(Sym^(k−i) L) = [k = 0]   (e–h duality on the
                    exterior and symmetric power lists, from lib/HDual.duality)
    prd_altk_ln     det(Lambda^(k+1) L) = (det L)^C(m, k) whenever ln L = m + 1
    ln_altk_sym     Lambda^k (Sym^n [al, be]) has C(n+1, k) roots
    det_altk_sym    det(Lambda^(k+1) Sym^n) = ((al be)^tri(n))^C(n, k)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAltKSym
import lib.EsymAltKDet
import lib.HDual

namespace LibEsymAltKMisc
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymAltK LibEsymSymDet LibBinom LibEsymSymPowH LibHDual

section
variable {V : Type} (K : CRing V)

/-- **Adding one root to the list.** -/
theorem altk_snoc (y : V) (L : List V) (k : Nat) :
    List.Perm (altk K (L ++ [y]) (k + 1)) (altk K L (k + 1) ++ (altk K L k).map (K.mul y)) := by
  have hp : List.Perm (L ++ [y]) (y :: L) := by
    have h := LibEsymPermCG.perm_middle' y [] L
    rw [LibEsymProdAlg.app_nil'] at h
    exact List.Perm.symm h
  exact List.Perm.trans (LibEsymAltKPerm.altk_perm K hp (k + 1)) (LibEsymPermCG.perm_app_comm' _ _)

/-- **e–h duality on the exterior and symmetric power lists.** -/
theorem duality_list (L : List V) (k : Nat) :
    cv K (fun i => K.mul (sg K i) (tr K (altk K L i))) (fun j => tr K (LibEsymSymPow.symk K L j)) k = delta0 K k := by
  rw [← duality K L k]
  exact cv_ext K k _ _ _ _ (fun i => by show _ = K.mul (sg K i) (esym K L i); rw [tr_altk])
    (fun j => tr_symk K L j)

theorem prd_altk_ln (m k : Nat) : ∀ L : List V, ln L = m + 1 →
    prd K (altk K L (k + 1)) = LibTlatUpPow.pw K (prd K L) (C m k)
  | [], h => absurd h (fun e => Nat.noConfusion e)
  | x :: L, h => by
    have h' : ln L = m := Nat.succ.inj h
    rw [LibEsymAltKDet.prd_altk, h']

variable (al be : V)

theorem ln_altk_sym (n k : Nat) : ln (altk K (rts K al be n 0) k) = C (n + 1) k := by
  rw [LibEsymAltKLen.ln_altk, ln_rts]

/-- **det(Lambda^(k+1) Sym^n) = ((al be)^tri(n))^C(n, k).** -/
theorem det_altk_sym (n k : Nat) :
    prd K (altk K (rts K al be n 0) (k + 1)) = LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul al be) (tri n)) (C n k) := by
  rw [prd_altk_ln K n k _ (ln_rts K al be n 0), prd_rts]
end

end LibEsymAltKMisc

#print axioms LibEsymAltKMisc.altk_snoc
#print axioms LibEsymAltKMisc.duality_list
#print axioms LibEsymAltKMisc.prd_altk_ln
#print axioms LibEsymAltKMisc.ln_altk_sym
#print axioms LibEsymAltKMisc.det_altk_sym
