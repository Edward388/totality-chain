/-
  lib/ResShiftConst.lean — T46 shared library: resultants against f plus a constant, and against x^k g.
    res_add_const   Res_m(f, f + c) = ((−1)^m)^m · c^m           (f monic of degree m; lib/ResTop.res_mod with the
                    base g = c, then lib/SylvScal.res_const)
    res_xpow_mul    Res(f, x^k g) = f(0)^k · Res(f, g)            (f monic; lib/ResMulGen + lib/ResXPow)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResMulGen
import lib.ResXPow
import lib.DiscBinom

namespace LibResShiftConst
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibSylvScal LibResTop LibCfMul LibResSwap

variable {R : Type} (K : CRing R)

/-- **Res_m(f, f + c) = ((−1)^m)^m c^m** for f monic of degree m. -/
theorem res_add_const (m : Nat) (f : List R) (hf : f.length = m + 1) (hm : cf K f m = K.one) (c : R) :
    det K (m + m) (sylv K m f (addP K [c] f)) = K.mul (pw K (sg K m) m) (pw K c m) := by
  have e := res_mod K 0 m m 1 f [c] (addP K [c] f) (fun _ => K.one) hf hm
    (fun j hj => by
      cases j with
      | zero => exact absurd hj (Nat.not_succ_le_zero 0)
      | succ j => rfl)
    (Nat.le_of_eq (by lib_nat))
    (fun j => by
      rw [cf_addP, LibBinom.sum_rng_one]
      show _ = K.add _ (K.mul K.one (cf K f j))
      lib_ring)
  rw [res_const] at e
  rw [show m + m = (0 + m) + m by lib_nat, show sylv K m = sylv K (0 + m) by rw [show 0 + m = m by lib_nat]]
  exact e

theorem demo_rac : det LibInt.intR (2 + 2) (sylv LibInt.intR 2 [1, 0, 1] (addP LibInt.intR [3] [1, 0, 1])) = 9 := by rfl

/-- **Res(f, x^k g) = f(0)^k Res(f, g)** for f monic of degree m' + 1, |g| = n + 1. -/
theorem res_xpow_mul (m' k n : Nat) (f g : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length = n + 1) :
    det K ((k + n) + (m' + 1)) (sylv K (k + n) f (mulP K (LibResRoots.prodLin K (LibResXPow.zl K k)) g))
      = K.mul (pw K (cf K f 0) k) (det K (n + (m' + 1)) (sylv K n f g)) := by
  rw [LibResMulGen.res_mul_gen K k n m' f _ g hf hm
    ((LibResRoots.len_prodLin K _).trans (congrArg (· + 1) (LibResXPow.len_zl K k))) hg,
    LibResXPow.res_xpow K (m' + 1) f hf k]

theorem demo_rxm : det LibInt.intR ((2 + 1) + 2) (sylv LibInt.intR (2 + 1) [-3, 0, 1]
    (mulP LibInt.intR (LibResRoots.prodLin LibInt.intR (LibResXPow.zl LibInt.intR 2)) [1, 1])) = 9 * (-2) := by rfl

end LibResShiftConst

#print axioms LibResShiftConst.res_add_const
#print axioms LibResShiftConst.demo_rac
#print axioms LibResShiftConst.res_xpow_mul
#print axioms LibResShiftConst.demo_rxm
