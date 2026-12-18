/-
  lib/EsymAlt2FE.lean — T46 shared library: functional equations of Lambda^2(Sym^(n+1)) and of Sym^n(Sym^2) on
  root lists.
    dpl_paired   det·pl a b n and det·pl b a n are paired with constant (ab)^(n+n+2)
    alt2_fe      e_k(Lambda^2 Sym^(n+1) [b,a]) Π(det·pl a b n) = ((ab)^(2n+2))^k e_r(Lambda^2 Sym^(n+1) [a,b]),
                 k + r = tri (n+1)
    symk_sym2_fe e_k(Sym^n(Sym^2 [b,a])) Π(pl a b n) = ((ab)^(2n))^k e_r(Sym^n(Sym^2 [a,b])),  k + r = tri (n+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSym2FE
import lib.EsymAlt2Closed
import lib.EsymHermite2P

namespace LibEsymAlt2FE
open DetChain LibRing LibNewton LibEsymDual LibTlatSymEsym LibEsymSym2Alt2 LibEsymPlethClosed LibEsymSymDet
  LibEsymSym2FE LibEsymSymPow

section
variable {V : Type} (K : CRing V) (a b : V)

theorem dpl_paired (n : Nat) :
    paired K (LibTlatUpPow.pw K (K.mul a b) (n + n + 2))
      ((pl K a b n).map (K.mul (K.mul a b))) ((pl K b a n).map (K.mul (K.mul b a))) := by
  have h := LibEsymProdFE.paired_map K (K.mul (K.mul a b) (K.mul b a)) _ (K.mul a b) (K.mul b a) rfl
    _ _ (pl_paired K a b n)
  rw [LibEsymCGFE.pw_two K a b] at h
  exact h

/-- **Functional equation of Lambda^2(Sym^(n+1)).** -/
theorem alt2_fe (n k r : Nat) (h : tri (n + 1) = k + r) :
    K.mul (esym K (alt2L K (rts K b a (n + 1) 0)) k) (LibNewtonLast.pr K ((pl K a b n).map (K.mul (K.mul a b))))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul a b) (n + n + 2)) k)
          (esym K (alt2L K (rts K a b (n + 1) 0)) r) := by
  rw [LibEsymAlt2Closed.alt2_closed K b a n k, LibEsymAlt2Closed.alt2_closed K a b n r]
  refine esym_dual K _ k r _ _ (dpl_paired K a b n) ?_
  rw [← ln_eq_len, ln_map, ln_pl]; exact h

/-- **Functional equation of Sym^n(Sym^2) (through Hermite reciprocity).** -/
theorem symk_sym2_fe (n k r : Nat) (h : tri (n + 1) = k + r) :
    K.mul (esym K (symk K (sym2L K [b, a]) n) k) (LibNewtonLast.pr K (pl K a b n))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul a b) (n + n)) k) (esym K (symk K (sym2L K [a, b]) n) r) := by
  rw [LibSymPerm.esym_perm K (LibEsymHermite2P.symk_sym2 K b a n) k,
    LibSymPerm.esym_perm K (LibEsymHermite2P.symk_sym2 K a b n) r]
  exact pl_fe K a b n k r h
end

end LibEsymAlt2FE

#print axioms LibEsymAlt2FE.dpl_paired
#print axioms LibEsymAlt2FE.alt2_fe
#print axioms LibEsymAlt2FE.symk_sym2_fe
