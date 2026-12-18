/-
  lib/EsymChiAdams.lean — T46 shared library: the second Adams operation on SU(2) characters.
    pj_sym2_split  p_j(Sym^2 L) = p_(2j)(L) + p_j(Lambda^2 L)       (no division)
    pj_one         p_1(M) = tr M
    p2_chi         p_2(Sym^(N+1) [a, b]) = T_(N+1) − d T_N            (T = lib/EsymChiBridge2.Tq, d = ab)
    p2j_chi        p_(2j)(Sym^(N+1) [a, b]) = T_(N+1)(a^j, b^j) − (ab)^j T_N(a^j, b^j)
    p2_std         p_2([a, b]) = chi_2 − d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymChiBridge2
import lib.EsymAdamsGL2
import lib.EsymAdamsSU2

namespace LibEsymChiAdams
open DetChain LibRing LibNewton LibEsymAltKChar LibTlatSymEsym LibSU2Char LibEsymSymPowH LibEsymChiBridge
  LibEsymChiBridge2 LibEsymSymPow LibEsymAltK

section
variable {V : Type} (K : CRing V)

theorem pj_sym2_split (L : List V) (j : Nat) :
    pj K (symk K L 2) j = K.add (pj K L (j + j)) (pj K (altk K L 2) j) := by
  show tr K ((symk K L 2).map (fun x => LibTlatUpPow.pw K x j)) = _
  rw [← LibEsymAltKPow.symk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j),
    LibEsymSymPowTr.tr_perm K (symk_two K _), ← e1_tr, LibEsymSqTrace.sym2_trace, sq_pow,
    ← LibSymPerm.esym_perm K (altk_two K _) 1,
    LibEsymAltKPow.altk_hom K _ (pw_hom K j) (LibEsymAltKPow.pw_one K j), e1_tr, e1_tr]
  rfl

theorem pj_one (M : List V) : pj K M 1 = tr K M := by
  show tr K (M.map (K.mul K.one)) = _
  rw [tr_map]; lib_ring

variable (a b : V)

theorem p2_chi (N : Nat) :
    pj K (rts K a b (N + 1) 0) (1 + 1)
      = K.add (Tq K a b (N + 1)) (K.neg (K.mul (K.mul a b) (Tq K a b N))) := by
  have h := pj_sym2_split K (rts K a b (N + 1) 0) 1
  rw [pj_one, pj_one, LibEsymSymPowTr.tr_perm K (symk_two K _), LibEsymSymPowTr.tr_perm K (altk_two K _),
    sym2_chi, alt2_chi] at h
  rw [h]; lib_ring

theorem p2j_chi (N j : Nat) :
    pj K (rts K a b (N + 1) 0) (j * (1 + 1))
      = K.add (Tq K (LibTlatUpPow.pw K a j) (LibTlatUpPow.pw K b j) (N + 1))
          (K.neg (K.mul (K.mul (LibTlatUpPow.pw K a j) (LibTlatUpPow.pw K b j))
            (Tq K (LibTlatUpPow.pw K a j) (LibTlatUpPow.pw K b j) N))) := by
  rw [← LibEsymAdamsGL2.pj_psi, LibEsymAdamsSU2.psi_rts, p2_chi]

theorem p2_std :
    pj K [a, b] (1 + 1) = K.add (X K a b 2) (K.neg (K.mul (K.mul a b) (X K a b 0))) := by
  rw [LibEsymAdamsGL2.pj_two, ← pow_chi]
end

end LibEsymChiAdams

#print axioms LibEsymChiAdams.pj_sym2_split
#print axioms LibEsymChiAdams.pj_one
#print axioms LibEsymChiAdams.p2_chi
#print axioms LibEsymChiAdams.p2j_chi
#print axioms LibEsymChiAdams.p2_std
