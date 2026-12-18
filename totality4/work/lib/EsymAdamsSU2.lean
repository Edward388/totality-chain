/-
  lib/EsymAdamsSU2.lean — T46 shared library: Adams operations on symmetric powers of a GL2 parameter [a, b].
    psi_rts      psi^j (Sym^N [a, b]) = Sym^N [a^j, b^j]
    pj_rts_rec   p_j(Sym^(N+2)) = (a^j)^(N+2) + (b^j)^(N+2) + (ab)^j p_j(Sym^N)
    pj_rts_zero, pj_rts_one   p_j(Sym^0) = 1,  p_j(Sym^1) = a^j + b^j
    pj_top       p_j(Lambda^(ln L) L) = det(L)^j
    pj_top_rts   p_j(Lambda^(N+1) Sym^N [a, b]) = ((ab)^(tri N))^j
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAdams3
import lib.EsymHermite2

namespace LibEsymAdamsSU2
open DetChain LibRing LibNewton LibEsymProdL LibEsymSymPowH LibEsymAltKChar LibTlatSymEsym LibEsymAltK LibEsymSymDet
  LibEsymAdams

section
variable {V : Type} (K : CRing V) (a b : V)

theorem psi_rts (j N : Nat) :
    psi K j (rts K a b N 0) = rts K (LibTlatUpPow.pw K a j) (LibTlatUpPow.pw K b j) N 0 :=
  LibEsymAltKPow.rts_pow K a b j N 0

theorem pj_rts_rec (j N : Nat) :
    pj K (rts K a b (N + 2) 0) j
      = K.add (K.add (LibTlatUpPow.pw K (LibTlatUpPow.pw K a j) (N + 2)) (LibTlatUpPow.pw K (LibTlatUpPow.pw K b j) (N + 2)))
          (K.mul (LibTlatUpPow.pw K (K.mul a b) j) (pj K (rts K a b N 0) j)) := by
  rw [LibEsymAdams3.pj_rts, LibEsymAdams3.pj_rts, LibEsymHermite2.S_rec, pw_hom]

theorem pj_rts_zero (j : Nat) : pj K (rts K a b 0 0) j = K.one := by
  rw [LibEsymAdams3.pj_rts]
  show K.add (LibTlatUpPow.pw K (LibTlatUpPow.pw K b j) 0) K.zero = K.one
  show K.add K.one K.zero = K.one
  lib_ring

theorem pj_rts_one (j : Nat) :
    pj K (rts K a b 1 0) j = K.add (LibTlatUpPow.pw K a j) (LibTlatUpPow.pw K b j) := by
  rw [LibEsymAdams3.pj_rts]
  show K.add (K.mul (K.mul K.one (LibTlatUpPow.pw K a j)) K.one)
      (K.add (K.mul K.one (LibTlatUpPow.pw K b j)) K.zero) = _
  lib_ring

theorem pj_top (L : List V) (j : Nat) : pj K (altk K L (ln L)) j = LibTlatUpPow.pw K (prd K L) j := by
  rw [altk_top]
  show K.add (LibTlatUpPow.pw K (prd K L) j) K.zero = _
  lib_ring

theorem pj_top_rts (N j : Nat) :
    pj K (altk K (rts K a b N 0) (N + 1)) j = LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul a b) (tri N)) j := by
  rw [show N + 1 = ln (rts K a b N 0) from (LibEsymSymDet.ln_rts K a b N 0).symm, pj_top, prd_rts]
end

end LibEsymAdamsSU2

#print axioms LibEsymAdamsSU2.psi_rts
#print axioms LibEsymAdamsSU2.pj_rts_rec
#print axioms LibEsymAdamsSU2.pj_rts_zero
#print axioms LibEsymAdamsSU2.pj_rts_one
#print axioms LibEsymAdamsSU2.pj_top
#print axioms LibEsymAdamsSU2.pj_top_rts
