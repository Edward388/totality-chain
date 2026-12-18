/-
  lib/EsymSym2FE.lean — T46 shared library: functional equation of Sym^2(Sym^n) on root lists. The closed form
  pl a b n of lib/EsymPlethClosed is paired with pl b a n with constant det^(2n), block by block.
    pl_paired     paired ((ab)^(n+n)) (pl a b n) (pl b a n)
    ln_eq_len     own length ln = List.length
    ln_pl         ln (pl a b n) = tri (n+1)      ((n+1)(n+2)/2 roots)
    pl_fe         e_k(pl b a n) · Π(pl a b n) = ((ab)^(2n))^k e_r(pl a b n),   k + r = tri (n+1)
    sym2_fe       the same with e_k(Sym^2(Sym^n)) on both sides
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymPlethClosed
import lib.EsymCGFE
import lib.EsymSymDet

namespace LibEsymSym2FE
open DetChain LibRing LibNewton LibEsymDual LibTlatSymEsym LibEsymSym2Alt2 LibEsymPlethClosed LibEsymSymDet

section
variable {V : Type} (K : CRing V) (a b : V)

/-- **pl a b n and pl b a n are paired with constant (ab)^(2n).** -/
theorem pl_paired : ∀ n : Nat,
    paired K (LibTlatUpPow.pw K (K.mul a b) (n + n)) (pl K a b n) (pl K b a n)
  | 0 => LibTlatSymFE.paired_rts K a b 0 0
  | 1 => LibTlatSymFE.paired_rts K a b 2 0
  | n + 2 => by
    have hA := LibTlatSymFE.paired_rts K a b (n + n + 4) 0
    have hB1 := LibEsymProdFE.paired_map K (K.mul (K.mul a b) (K.mul b a)) _ (K.mul a b) (K.mul b a) rfl
      (pl K a b n) (pl K b a n) (pl_paired n)
    rw [LibEsymCGFE.pw_two K a b] at hB1
    have hB := LibEsymProdFE.paired_map K (K.mul (K.mul a b) (K.mul b a)) _ (K.mul a b) (K.mul b a) rfl
      _ _ hB1
    rw [LibEsymCGFE.pw_two K a b, show n + n + 2 + 2 = n + n + 4 + 0 from by lib_nat] at hB
    rw [show n + 2 + (n + 2) = n + n + 4 + 0 from by lib_nat]
    exact LibEsymProdFE.paired_append K _ _ _ _ _ hA hB

theorem ln_eq_len : ∀ L : List V, ln L = L.length
  | [] => rfl
  | _ :: L => by show ln L + 1 = L.length + 1; rw [ln_eq_len L]

theorem ln_pl : ∀ n : Nat, ln (pl K a b n) = tri (n + 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show ln (rts K a b (n + n + 4) 0 ++ ((pl K a b n).map (K.mul (K.mul a b))).map (K.mul (K.mul a b))) = tri (n + 2 + 1)
    rw [ln_app, ln_map, ln_map, ln_rts, ln_pl n]
    show _ = tri n + n + 1 + (n + 1) + 1 + (n + 2) + 1
    show n + n + 4 + 1 + (tri n + n + 1) = _
    lib_nat

/-- **Functional equation of the closed form of Sym^2(Sym^n).** -/
theorem pl_fe (n k r : Nat) (h : tri (n + 1) = k + r) :
    K.mul (esym K (pl K b a n) k) (LibNewtonLast.pr K (pl K a b n))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul a b) (n + n)) k) (esym K (pl K a b n) r) :=
  esym_dual K _ k r _ _ (pl_paired K a b n) (((ln_eq_len _).symm.trans (ln_pl K a b n)).trans h)

/-- **Functional equation of Sym^2(Sym^n), every n.** -/
theorem sym2_fe (n k r : Nat) (h : tri (n + 1) = k + r) :
    K.mul (esym K (sym2L K (rts K b a n 0)) k) (LibNewtonLast.pr K (pl K a b n))
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K (K.mul a b) (n + n)) k) (esym K (sym2L K (rts K a b n 0)) r) := by
  rw [sym2_closed K b a n k, sym2_closed K a b n r]
  exact pl_fe K a b n k r h
end

end LibEsymSym2FE

#print axioms LibEsymSym2FE.pl_paired
#print axioms LibEsymSym2FE.ln_eq_len
#print axioms LibEsymSym2FE.ln_pl
#print axioms LibEsymSym2FE.pl_fe
#print axioms LibEsymSym2FE.sym2_fe
