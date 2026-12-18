/-
  lib/EsymAlt2Closed.lean — T46 shared library: closed forms of Lambda^2(Sym^n) and of the traces of the
  symmetric and exterior squares of Sym^n on root lists.
    alt2_closed      e_k(Lambda^2(Sym^(n+1))) = e_k(det · pl n)  (det Sym^(2n) + det^3 Sym^(2n-4) + ...)
    alt2_zero        Lambda^2(Sym^0) is empty
    sym2_trace_rts   e_1(Sym^2(Sym^n)) = e_1(pl n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymPlethClosed

namespace LibEsymAlt2Closed
open DetChain LibRing LibNewton LibTlatSymEsym LibEsymPieri LibEsymSym2Alt2 LibEsymPlethClosed

section
variable {V : Type} (K : CRing V)
variable (al be : V)

/-- **Lambda^2(Sym^(n+1)) = det Sym^(2n) + det^3 Sym^(2n-4) + ... on the roots, every coefficient.** -/
theorem alt2_closed (n : Nat) :
    ee K (alt2L K (rts K al be (n + 1) 0)) ((pl K al be n).map (K.mul (K.mul al be))) :=
  ee_trans K (LibSymPerm.esym_perm K (LibEsymPleth.alt2_rts K al be n)) (ee_map K _ (sym2_closed K al be n))

theorem alt2_zero : alt2L K (rts K al be 0 0) = [] := rfl

theorem sym2_trace_rts (n : Nat) : esym K (sym2L K (rts K al be n 0)) 1 = esym K (pl K al be n) 1 :=
  sym2_closed K al be n 1
end

end LibEsymAlt2Closed

#print axioms LibEsymAlt2Closed.alt2_closed
#print axioms LibEsymAlt2Closed.alt2_zero
#print axioms LibEsymAlt2Closed.sym2_trace_rts
