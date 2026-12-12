/-
  lib/ResEuStep.lean — T46 shared library: one Euclid step for the Sylvester resultant.
  For g monic of degree n and f = r + h g (coefficient form) with deg r ≤ d, deg f = d + e:
    Res(f, g) = (−1)^((d+e) n) · ((−1)^n)^e · Res_d(g, r).
    res_euclid      the step (lib/ResSwap.res_swap' then lib/ResTop.res_mod)
    demo_euclid     Res(x³ + 1, x² − 2) = Res_1(x² − 2, 2x + 1) = −7  (Int, by decide)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResTop

namespace LibResEuStep
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes LibResSwap LibResTop

variable {R : Type} (K : CRing R)

/-- **Euclid step**: Res(r + h g, g) = (−1)^((d+e) n) ((−1)^n)^e Res_d(g, r) for g monic of degree n. -/
theorem res_euclid (n m' d e K' : Nat) (f g r : List R) (h : Nat → R) (hde : d + e = m' + 1)
    (hg : g.length = n + 1) (hm : cf K g n = K.one) (hz : ∀ j, d + 1 ≤ j → cf K r j = K.zero)
    (hK : K' + n ≤ (d + e) + 1)
    (hf : ∀ j, cf K f j = K.add (cf K r j) (sum (toSemi K) (fun k => K.mul (h k) (cf K (zeros K k ++ g) j)) (rng K'))) :
    det K (n + (d + e)) (sylv K n f g)
      = K.mul (sg K ((d + e) * n)) (K.mul (pw K (sg K n) e) (det K (d + n) (sylv K d g r))) := by
  have hs := res_swap' K n m' f g
  rw [← hde] at hs
  rw [hs, res_mod K d e n K' g r f h hg hm hz hK hf]

theorem demo_lhs : det LibInt.intR (2 + 3) (sylv LibInt.intR 2 [1, 0, 0, 1] [-2, 0, 1]) = -7 := by decide

theorem demo_rhs : det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [-2, 0, 1] [1, 2]) = -7 := by decide

end LibResEuStep

#print axioms LibResEuStep.res_euclid
#print axioms LibResEuStep.demo_lhs
#print axioms LibResEuStep.demo_rhs
