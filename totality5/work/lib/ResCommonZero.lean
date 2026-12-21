/-
  lib/ResCommonZero.lean — T46 shared library: a common monic factor kills the resultant (any commutative ring).
  For h monic of degree p + 1, a monic of degree q + 1 and b of degree s with s + p + 1 ≤ n:
    Res_n(h a, h b) = 0.
  Route: lib/ResMulFirstAll splits Res(h a, h b) = Res(h, h b) Res(a, h b); lib/ResTop.res_mod reduces
  Res_n(h, h b) to ± Res_0(h, 0), the determinant of a zero matrix (lib/DetRow.det_row_zero).
    res_self_mul     Res_n(h, h b) = 0
    res_common_zero  the theorem
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DiscMulGen
import lib.DetRow

namespace LibResCommonZero
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResTop LibCfMul LibResMulFirstAll

variable {R : Type} (K : CRing R)

theorem res_zero_g (p : Nat) (h : List R) : det K (0 + (p + 1)) (sylv K 0 h []) = K.zero :=
  LibDetRow.det_row_zero K (0 + (p + 1)) _ 0 (Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (Nat.le_of_eq (by lib_nat)))
    (fun j => by
      show cf K (cond (Nat.blt 0 0) (zeros K 0 ++ h) (zeros K (0 - 0) ++ [])) j = K.zero
      show cf K [] j = K.zero
      rfl)

/-- **Res_n(h, h b) = 0** for h monic of degree p + 1 and |b| = s + 1, s + p + 1 ≤ n. -/
theorem res_self_mul (n p s : Nat) (h b : List R) (hh : h.length = p + 2) (hm : cf K h (p + 1) = K.one)
    (hb : b.length = s + 1) (hn : s + p + 1 ≤ n) :
    det K (n + (p + 1)) (sylv K n h (mulP K h b)) = K.zero := by
  have e := res_mod K 0 n (p + 1) (s + 1) h [] (mulP K h b) (cf K b) hh hm (fun _ _ => rfl)
    (Nat.le_trans (Nat.le_of_eq (show s + 1 + (p + 1) = s + p + 1 + 1 by lib_nat))
      (Nat.le_trans (Nat.add_le_add_right hn 1) (Nat.le_of_eq (show n + 1 = 0 + n + 1 by lib_nat))))
    (fun j => by
      rw [cf_mulP_comm, cf_mulP_zs, hb]
      show _ = K.add K.zero _
      lib_ring)
  rw [res_zero_g K p h, show ∀ x : R, K.mul x K.zero = K.zero from fun x => by lib_ring] at e
  rw [show n = 0 + n by lib_nat]
  exact e

/-- **A common monic factor gives Res = 0:** Res_n(h a, h b) = 0. -/
theorem res_common_zero (n p q s : Nat) (h a b : List R) (hh : h.length = p + 2) (hm : cf K h (p + 1) = K.one)
    (ha : a.length = q + 2) (ham : cf K a (q + 1) = K.one) (hb : b.length = s + 1) (hn : s + p + 1 ≤ n) :
    det K (n + (p + q + 1 + 1)) (sylv K n (mulP K h a) (mulP K h b)) = K.zero := by
  rw [res_mul_first_all K n p q h a (mulP K h b) hh ha hm ham
    (Nat.le_trans (LibDiscMulGen.len_mul_le K (p + 1) s h b hh hb) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_right hn 1))),
    res_self_mul K n p s h b hh hm hb hn]
  lib_ring

theorem demo_rcz : det LibInt.intR (2 + 3) (sylv LibInt.intR 2 (mulP LibInt.intR [1, 1] [-2, 0, 1]) (mulP LibInt.intR [1, 1] [5, 1])) = 0 := by
  rfl

end LibResCommonZero

#print axioms LibResCommonZero.res_zero_g
#print axioms LibResCommonZero.res_self_mul
#print axioms LibResCommonZero.res_common_zero
#print axioms LibResCommonZero.demo_rcz
