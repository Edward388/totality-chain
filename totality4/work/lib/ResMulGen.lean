/-
  lib/ResMulGen.lean — T46 shared library: multiplicativity of the resultant in the second argument for every
  monic f (not assumed split), Res(f, g h) = Res(f, g) · Res(f, h)  (any commutative ring), from
  lib/NormResGen.norm_res_gen and the multiplicativity of the norm (lib/NormMul.norm_mul).
    sgn_sq3            the three signs multiply to 1
    res_mul_gen        Res_(n1+n2)(f, g h) = Res_n1(f, g) · Res_n2(f, h)
    demo_rmg           f = x² − 2, g = x + 1, h = x² + x + 1 over Int, by rfl
    res_mul_first_gen  Res(f1 f2, g) = Res(f1, g) · Res(f2, g) for g monic (swap, res_mul_gen, swap back)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormResGen
import lib.ResMulG

namespace LibResMulGen
open DetChain LibRing LibDet LibPoly LibSylvRes LibDetCompanion LibDetEigOps LibNormMul LibResSwap LibNormResGen

variable {R : Type} (K : CRing R)

theorem sgn_sq3 (n1 n2 m' : Nat) :
    K.mul (K.mul (pw K (sg K (n1 + n2 + m')) (n1 + n2)) (pw K (sg K (n1 + m')) n1)) (pw K (sg K (n2 + m')) n2) = K.one := by
  rw [sg_pw, sg_pw, sg_pw, ← sg_add, ← sg_add,
    show (n1 + n2 + m') * (n1 + n2) + (n1 + m') * n1 + (n2 + m') * n2
      = 2 * (n1 * n1 + n2 * n2 + n1 * n2 + m' * n1 + m' * n2) by lib_nat, sg_two_mul]

/-- **Res(f, g h) = Res(f, g) · Res(f, h)** for f monic of degree m' + 1, deg g = n1, deg h = n2. -/
theorem res_mul_gen (n1 n2 m' : Nat) (f g h : List R) (hf : f.length = m' + 2) (hm : cf K f (m' + 1) = K.one)
    (hg : g.length = n1 + 1) (hh : h.length = n2 + 1) :
    det K ((n1 + n2) + (m' + 1)) (sylv K (n1 + n2) f (mulP K g h))
      = K.mul (det K (n1 + (m' + 1)) (sylv K n1 f g)) (det K (n2 + (m' + 1)) (sylv K n2 f h)) := by
  have hgh : (mulP K g h).length ≤ n1 + n2 + 1 := by
    cases g with
    | nil => exact absurd hg (Nat.noConfusion)
    | cons c g' =>
      rw [LibResMulG.len_mulP K n2 h hh c g', show g'.length = n1 from Nat.succ.inj hg]
      exact Nat.le_of_eq (by lib_nat)
  have e := norm_mul K (m' + 1) (comp K (m' + 1) (cf K f)) g h
  rw [norm_res_gen K (n1 + n2) m' f (mulP K g h) hf hm hgh, norm_res_gen K n1 m' f g hf hm (Nat.le_of_eq hg),
    norm_res_gen K n2 m' f h hf hm (Nat.le_of_eq hh)] at e
  have hs := sgn_sq3 K n1 n2 m'
  have hs12 : K.mul (pw K (sg K (n1 + n2 + m')) (n1 + n2)) (pw K (sg K (n1 + n2 + m')) (n1 + n2)) = K.one := by
    rw [sg_pw, ← sg_add, show (n1 + n2 + m') * (n1 + n2) + (n1 + n2 + m') * (n1 + n2) = 2 * ((n1 + n2 + m') * (n1 + n2)) by lib_nat,
      sg_two_mul]
  calc det K ((n1 + n2) + (m' + 1)) (sylv K (n1 + n2) f (mulP K g h))
      = K.mul (K.mul (pw K (sg K (n1 + n2 + m')) (n1 + n2)) (pw K (sg K (n1 + n2 + m')) (n1 + n2)))
          (det K ((n1 + n2) + (m' + 1)) (sylv K (n1 + n2) f (mulP K g h))) := by rw [hs12]; lib_ring
    _ = K.mul (pw K (sg K (n1 + n2 + m')) (n1 + n2))
          (K.mul (pw K (sg K (n1 + n2 + m')) (n1 + n2)) (det K ((n1 + n2) + (m' + 1)) (sylv K (n1 + n2) f (mulP K g h)))) := by
        lib_ring
    _ = K.mul (pw K (sg K (n1 + n2 + m')) (n1 + n2))
          (K.mul (K.mul (pw K (sg K (n1 + m')) n1) (det K (n1 + (m' + 1)) (sylv K n1 f g)))
            (K.mul (pw K (sg K (n2 + m')) n2) (det K (n2 + (m' + 1)) (sylv K n2 f h)))) := by rw [e]
    _ = K.mul (K.mul (K.mul (pw K (sg K (n1 + n2 + m')) (n1 + n2)) (pw K (sg K (n1 + m')) n1)) (pw K (sg K (n2 + m')) n2))
          (K.mul (det K (n1 + (m' + 1)) (sylv K n1 f g)) (det K (n2 + (m' + 1)) (sylv K n2 f h))) := by lib_ring
    _ = _ := by rw [hs]; lib_ring

theorem demo_rmg : det LibInt.intR ((1 + 2) + 2) (sylv LibInt.intR (1 + 2) [-2, 0, 1] (mulP LibInt.intR [1, 1] [1, 1, 1]))
    = det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [-2, 0, 1] [1, 1]) * det LibInt.intR (2 + 2) (sylv LibInt.intR 2 [-2, 0, 1] [1, 1, 1]) := by
  rfl

/-- **Res(f1 f2, g) = Res(f1, g) · Res(f2, g)** for g monic of degree k' + 1 and deg f_i = p_i + 1. -/
theorem res_mul_first_gen (p1 p2 k' : Nat) (f1 f2 g : List R) (hf1 : f1.length = p1 + 2) (hf2 : f2.length = p2 + 2)
    (hg : g.length = k' + 2) (hm : cf K g (k' + 1) = K.one) :
    det K ((k' + 1) + (p1 + p2 + 1 + 1)) (sylv K (k' + 1) (mulP K f1 f2) g)
      = K.mul (det K ((k' + 1) + (p1 + 1)) (sylv K (k' + 1) f1 g)) (det K ((k' + 1) + (p2 + 1)) (sylv K (k' + 1) f2 g)) := by
  have hmul := res_mul_gen K (p1 + 1) (p2 + 1) k' g f1 f2 hg hm hf1 hf2
  rw [show p1 + 1 + (p2 + 1) = p1 + p2 + 1 + 1 by lib_nat] at hmul
  rw [res_swap' K (k' + 1) (p1 + p2 + 1) (mulP K f1 f2) g, hmul, res_swap K (k' + 1) p1 f1 g, res_swap K (k' + 1) p2 f2 g,
    show (p1 + p2 + 1 + 1) * (k' + 1) = (p1 + 1) * (k' + 1) + (p2 + 1) * (k' + 1) by lib_nat, sg_add]
  have h1 := sg_sq K ((p1 + 1) * (k' + 1))
  have h2 := sg_sq K ((p2 + 1) * (k' + 1))
  calc _ = K.mul (K.mul (K.mul (sg K ((p1 + 1) * (k' + 1))) (sg K ((p1 + 1) * (k' + 1))))
              (K.mul (sg K ((p2 + 1) * (k' + 1))) (sg K ((p2 + 1) * (k' + 1)))))
            (K.mul (det K ((k' + 1) + (p1 + 1)) (sylv K (k' + 1) f1 g)) (det K ((k' + 1) + (p2 + 1)) (sylv K (k' + 1) f2 g))) := by
          lib_ring
    _ = _ := by rw [h1, h2]; lib_ring

end LibResMulGen

#print axioms LibResMulGen.sgn_sq3
#print axioms LibResMulGen.res_mul_gen
#print axioms LibResMulGen.demo_rmg
#print axioms LibResMulGen.res_mul_first_gen
